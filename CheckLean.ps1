param([Parameter(Mandatory=$true)][string]$Source, [string]$Output)
$ErrorActionPreference = 'Stop'
# Lean emits UTF-8; decode native output before recording proof diagnostics.
$projectUtf8 = [System.Text.UTF8Encoding]::new($false)
[Console]::OutputEncoding = $projectUtf8
$OutputEncoding = $projectUtf8
$projectDir = $PSScriptRoot
$toolchainLean = Join-Path $env:USERPROFILE '.elan\toolchains\leanprover--lean4---v4.32.1\bin\lean.exe'
if (-not (Test-Path -LiteralPath $toolchainLean)) {
  throw 'Lean 4.32.1 was not found; install the toolchain named in lean-toolchain.'
}
$libraryPaths = @((Join-Path $projectDir '.lake\build\lib\lean'))
$libraryPaths += Get-ChildItem -LiteralPath (Join-Path $projectDir '.lake\packages') -Directory |
  ForEach-Object { Join-Path $_.FullName '.lake\build\lib\lean' }
$env:LEAN_PATH = $libraryPaths -join ';'
$sourcePath = if ([System.IO.Path]::IsPathRooted($Source)) { $Source } else { Join-Path $projectDir $Source }
$outputPath = if (-not $Output) { $null } elseif ([System.IO.Path]::IsPathRooted($Output)) { $Output } else { Join-Path $projectDir $Output }
$projectPrefix = [System.IO.Path]::GetFullPath($projectDir).TrimEnd([char[]]@([char]92, [char]47)) +
  [System.IO.Path]::DirectorySeparatorChar
$sourcePath = [System.IO.Path]::GetFullPath($sourcePath)
if (-not $sourcePath.StartsWith($projectPrefix, [System.StringComparison]::OrdinalIgnoreCase) -or
    -not (Test-Path -LiteralPath $sourcePath -PathType Leaf)) {
  throw ('The Lean source must be an existing file inside this project: ' + $Source)
}
if ($outputPath) {
  $outputPath = [System.IO.Path]::GetFullPath($outputPath)
  $buildOutputPrefix = [System.IO.Path]::GetFullPath(
    (Join-Path $projectDir '.lake\build\lib\lean')).TrimEnd([char[]]@([char]92, [char]47)) +
    [System.IO.Path]::DirectorySeparatorChar
  if (-not $outputPath.StartsWith($buildOutputPrefix, [System.StringComparison]::OrdinalIgnoreCase) -or
      -not [System.IO.Path]::GetExtension($outputPath).Equals('.olean', [System.StringComparison]::OrdinalIgnoreCase)) {
    throw ('The Lean output must be an .olean file strictly inside this project build tree: ' + $Output)
  }
}

# File leases, rather than a named mutex, are authoritative across execution
# environments. The DAG runner separately enforces dependency and memory limits.
$compilerSlotCount = 12
$compilerSlot = $null
$fileGateStream = $null
$outputGateStream = $null
$ticketStream = $null
$checkerStatusPath = $null
$checkerStatusTempPath = $null
$compilerProcess = $null
$compilerStarted = $false
$checkExit = 1
$requestId = [Guid]::NewGuid().ToString('N')
$requestedUtc = [DateTime]::UtcNow.ToString('o')

try {
  $fileGatePath = Join-Path $projectDir '.lake\checker.lock'
  $sharedGateSetting = Join-Path $projectDir '.lake\shared-checker-lock.txt'
  if (Test-Path -LiteralPath $sharedGateSetting) {
    $configuredGate = [System.IO.File]::ReadAllText($sharedGateSetting).Trim()
    if ($configuredGate) {
      $fileGatePath = if ([System.IO.Path]::IsPathRooted($configuredGate)) {
        $configuredGate
      } else { Join-Path $projectDir $configuredGate }
    }
  }
  $fileGatePath = [System.IO.Path]::GetFullPath($fileGatePath)
  New-Item -ItemType Directory -Path ([System.IO.Path]::GetDirectoryName($fileGatePath)) -Force | Out-Null
  $slotPaths = @($fileGatePath)
  for ($slotNumber = 2; $slotNumber -le $compilerSlotCount; $slotNumber++) {
    $slotPaths += $fileGatePath + '.slot-' + $slotNumber
  }
  # Slot 1 reuses the old serial lock path. A retiring serial checker therefore
  # occupies one of the bounded leases instead of becoming an uncounted job.

  $ticketDirectory = $fileGatePath + '.queue'
  New-Item -ItemType Directory -Path $ticketDirectory -Force | Out-Null
  $ticketName = '{0:D19}-{1:D10}-{2}.ticket' -f [DateTime]::UtcNow.Ticks, $PID, $requestId
  $ticketPath = Join-Path $ticketDirectory $ticketName
  # DeleteOnClose avoids a close/delete race when a peer probes a stale ticket.
  $ticketStream = [System.IO.FileStream]::new($ticketPath,
    [System.IO.FileMode]::CreateNew, [System.IO.FileAccess]::ReadWrite,
    [System.IO.FileShare]::None, 4096, [System.IO.FileOptions]::DeleteOnClose)

  $queueWaitReported = $false
  $slotWaitReported = $false
  while ($null -eq $fileGateStream) {
    $firstTicket = Get-ChildItem -LiteralPath $ticketDirectory -File -Filter '*.ticket' |
      Sort-Object Name | Select-Object -First 1
    if ($null -eq $firstTicket) { throw 'The active checker queue ticket disappeared.' }
    if ($firstTicket.Name -ne $ticketName) {
      $staleTicket = $null
      try {
        $staleTicket = [System.IO.FileStream]::new($firstTicket.FullName,
          [System.IO.FileMode]::Open, [System.IO.FileAccess]::ReadWrite,
          [System.IO.FileShare]::None, 4096, [System.IO.FileOptions]::DeleteOnClose)
      } catch [System.IO.FileNotFoundException] { continue }
        catch [System.IO.IOException] {
          if (($_.Exception.HResult -band 0xFFFF) -notin @(32, 33)) { throw }
        }
      if ($null -ne $staleTicket) {
        $staleTicket.Dispose()
        continue
      }
      if (-not $queueWaitReported) {
        Write-Output ('Waiting in the shared checker queue: ' + $Source)
        $queueWaitReported = $true
      }
    } else {
      # Only the oldest live request attempts admission, and it may take any
      # available slot. Release its ticket immediately after acquiring a lease.
      for ($slotIndex = 0; $slotIndex -lt $slotPaths.Count; $slotIndex++) {
        try {
          $fileGateStream = [System.IO.File]::Open($slotPaths[$slotIndex],
            [System.IO.FileMode]::OpenOrCreate, [System.IO.FileAccess]::ReadWrite,
            [System.IO.FileShare]::None)
          $compilerSlot = $slotIndex + 1
          break
        } catch [System.IO.IOException] {
          if (($_.Exception.HResult -band 0xFFFF) -notin @(32, 33)) { throw }
        }
      }
      if ($null -ne $fileGateStream) {
        $ticketStream.Dispose()
        $ticketStream = $null
        break
      }
      if (-not $slotWaitReported) {
        Write-Output ('Waiting for one of twelve shared compiler slots: ' + $Source)
        $slotWaitReported = $true
      }
    }
    Start-Sleep -Milliseconds 250
  }

  # The scheduler uses disjoint outputs. This additional lease also prevents an
  # ad-hoc checker from writing the same absolute output concurrently.
  if ($outputPath) {
    New-Item -ItemType Directory -Path ([System.IO.Path]::GetDirectoryName($outputPath)) -Force | Out-Null
    $canonicalOutput = [System.IO.Path]::GetFullPath($outputPath).ToUpperInvariant()
    $outputHasher = [System.Security.Cryptography.SHA256]::Create()
    try {
      $outputHash = [System.BitConverter]::ToString(
        $outputHasher.ComputeHash($projectUtf8.GetBytes($canonicalOutput))).Replace('-', '')
    } finally { $outputHasher.Dispose() }
    $outputGateDirectory = $fileGatePath + '.outputs'
    New-Item -ItemType Directory -Path $outputGateDirectory -Force | Out-Null
    $outputGatePath = Join-Path $outputGateDirectory ($outputHash + '.lock')
    $outputWaitReported = $false
    while ($null -eq $outputGateStream) {
      try {
        $outputGateStream = [System.IO.File]::Open($outputGatePath,
          [System.IO.FileMode]::OpenOrCreate, [System.IO.FileAccess]::ReadWrite,
          [System.IO.FileShare]::None)
      } catch [System.IO.IOException] {
        if (($_.Exception.HResult -band 0xFFFF) -notin @(32, 33)) { throw }
        if (-not $outputWaitReported) {
          Write-Output ('Waiting for the shared output lease: ' + $Output)
          $outputWaitReported = $true
        }
        Start-Sleep -Milliseconds 250
      }
    }
    # Only this exact, validated target is removed, after its output lease is
    # held. A failed compilation can therefore never leave an old success.
    if (Test-Path -LiteralPath $outputPath) {
      if (-not (Test-Path -LiteralPath $outputPath -PathType Leaf)) {
        throw ('The Lean output target is not a file: ' + $outputPath)
      }
      Remove-Item -LiteralPath $outputPath
    }
  }

  $checkerStatusDirectory = $fileGatePath + '.status'
  New-Item -ItemType Directory -Path $checkerStatusDirectory -Force | Out-Null
  $statusName = '{0:D10}-{1}.json' -f $PID, $requestId
  $checkerStatusPath = Join-Path $checkerStatusDirectory $statusName
  $checkerStatusTempPath = $checkerStatusPath + '.tmp'

  $compilerProcess = [System.Diagnostics.Process]::new()
  $compilerProcess.StartInfo = [System.Diagnostics.ProcessStartInfo]::new()
  $compilerProcess.StartInfo.FileName = $toolchainLean
  $compilerProcess.StartInfo.WorkingDirectory = $projectDir
  $compilerProcess.StartInfo.UseShellExecute = $false
  $compilerProcess.StartInfo.CreateNoWindow = $true
  $compilerProcess.StartInfo.RedirectStandardOutput = $true
  $compilerProcess.StartInfo.RedirectStandardError = $true
  $compilerProcess.StartInfo.StandardOutputEncoding = $projectUtf8
  $compilerProcess.StartInfo.StandardErrorEncoding = $projectUtf8
  foreach ($argument in @('-j', '2', '-R', $projectDir)) {
    $compilerProcess.StartInfo.ArgumentList.Add($argument)
  }
  if ($outputPath) {
    $compilerProcess.StartInfo.ArgumentList.Add('-o')
    $compilerProcess.StartInfo.ArgumentList.Add($outputPath)
  }
  $compilerProcess.StartInfo.ArgumentList.Add($sourcePath)

  Write-Output ('Checker slot: {0}/{1}; checker PID: {2}' -f $compilerSlot, $compilerSlotCount, $PID)
  Write-Output ('Checking Lean source: ' + $Source)
  if (-not $compilerProcess.Start()) { throw 'The pinned Lean process did not start.' }
  $compilerStarted = $true
  # Drain both UTF-8 streams concurrently so a full stderr pipe cannot deadlock.
  $compilerOutput = $compilerProcess.StandardOutput.ReadToEndAsync()
  $compilerError = $compilerProcess.StandardError.ReadToEndAsync()
  [ordered]@{
    source = $sourcePath
    output = $outputPath
    projectDirectory = $projectDir
    shellProcessId = $PID
    compilerProcessId = $compilerProcess.Id
    requestId = $requestId
    slot = $compilerSlot
    slotLimit = $compilerSlotCount
    slotLockPath = $slotPaths[$compilerSlot - 1]
    requestedUtc = $requestedUtc
    startedUtc = [DateTime]::UtcNow.ToString('o')
    advisoryOnly = $true
  } | ConvertTo-Json | ForEach-Object {
    [System.IO.File]::WriteAllText($checkerStatusTempPath, $_, $projectUtf8)
  }
  # Unique per-request files are published atomically and never overwrite or
  # delete another worker's status.
  [System.IO.File]::Move($checkerStatusTempPath, $checkerStatusPath)

  while (-not $compilerProcess.WaitForExit(100)) { }
  $stdout = $compilerOutput.GetAwaiter().GetResult()
  $stderr = $compilerError.GetAwaiter().GetResult()
  if ($stdout) { Write-Output ($stdout.TrimEnd([char[]]@([char]13, [char]10))) }
  if ($stderr) { Write-Output ($stderr.TrimEnd([char[]]@([char]13, [char]10))) }
  $checkExit = $compilerProcess.ExitCode
  if ($checkExit -eq 0 -and $outputPath -and
      -not (Test-Path -LiteralPath $outputPath -PathType Leaf)) {
    $checkExit = 1
    throw ('Lean returned success without creating the fresh requested output: ' + $outputPath)
  }
} finally {
  # On an interrupted pipeline, stop and wait for this owned compiler before
  # releasing either lease. No unrelated compiler process is ever targeted.
  try {
    if ($compilerStarted) {
      try {
        if (-not $compilerProcess.HasExited) { $compilerProcess.Kill($true) }
      } finally {
        # Even if termination races with natural exit or is denied, do not
        # release a lease before the owned process has actually exited.
        $compilerProcess.WaitForExit()
      }
    }
  } finally {
    try {
      if ($null -ne $compilerProcess) { $compilerProcess.Dispose() }
      foreach ($ownedStatusPath in @($checkerStatusPath, $checkerStatusTempPath)) {
        if ($ownedStatusPath -and (Test-Path -LiteralPath $ownedStatusPath)) {
          Remove-Item -LiteralPath $ownedStatusPath -ErrorAction SilentlyContinue
        }
      }
    } finally {
      try {
        if ($null -ne $outputGateStream) { $outputGateStream.Dispose() }
      } finally {
        try {
          if ($null -ne $fileGateStream) { $fileGateStream.Dispose() }
        } finally {
          if ($null -ne $ticketStream) { $ticketStream.Dispose() }
        }
      }
    }
  }
}
exit $checkExit
