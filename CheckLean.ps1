param([Parameter(Mandatory=$true)][string]$Source, [string]$Output)
$ErrorActionPreference = 'Stop'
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
$checkerMutex = [System.Threading.Mutex]::new($false, 'Local\GinibreProductsLean4321')
$checkerAcquired = $false
$fileGateStream = $null
$ticketStream = $null
$ticketPath = $null
$checkerStatusPath = Join-Path $projectDir 'verification\checker-status.json'
try {
  # A filesystem gate also coordinates execution environments whose named
  # Windows object namespaces differ. The optional local setting can point
  # separate copies of the project at the same gate; it is not portable source.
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
  New-Item -ItemType Directory -Path ([System.IO.Path]::GetDirectoryName($fileGatePath)) -Force | Out-Null
  # Keep new requests in arrival order. A locked ticket stays live while its
  # owner waits or checks; an unlocked ticket can only be a completed/crashed
  # request and is safe to remove without guessing process visibility.
  $ticketDirectory = $fileGatePath + '.queue'
  New-Item -ItemType Directory -Path $ticketDirectory -Force | Out-Null
  $ticketName = '{0:D19}-{1:D10}-{2}.ticket' -f [DateTime]::UtcNow.Ticks, $PID, [Guid]::NewGuid().ToString('N')
  $ticketPath = Join-Path $ticketDirectory $ticketName
  # Delete the ticket atomically when its owning handle closes. A separate
  # close-then-delete would race with a peer probing unlocked stale tickets.
  $ticketStream = [System.IO.FileStream]::new($ticketPath,
    [System.IO.FileMode]::CreateNew, [System.IO.FileAccess]::ReadWrite,
    [System.IO.FileShare]::None, 4096, [System.IO.FileOptions]::DeleteOnClose)
  $queueWaitReported = $false
  while ($true) {
    $firstTicket = Get-ChildItem -LiteralPath $ticketDirectory -File -Filter '*.ticket' |
      Sort-Object Name | Select-Object -First 1
    if ($null -eq $firstTicket) { throw 'The active checker queue ticket disappeared.' }
    if ($firstTicket.Name -eq $ticketName) { break }
    $staleTicket = $null
    try {
      $staleTicket = [System.IO.FileStream]::new($firstTicket.FullName,
        [System.IO.FileMode]::Open, [System.IO.FileAccess]::ReadWrite,
        [System.IO.FileShare]::None, 4096, [System.IO.FileOptions]::DeleteOnClose)
    } catch [System.IO.IOException] { }
      catch [System.UnauthorizedAccessException] { }
    if ($null -ne $staleTicket) {
      $staleTicket.Dispose()
      continue
    }
    if (-not $queueWaitReported) {
      Write-Output ('Waiting in the shared checker queue: ' + $Source)
      $queueWaitReported = $true
    }
    Start-Sleep -Milliseconds 250
  }
  try {
    $checkerAcquired = $checkerMutex.WaitOne(0)
    if (-not $checkerAcquired) {
      Write-Output ('Waiting for the shared Ginibre Lean checker: ' + $Source)
      $checkerAcquired = $checkerMutex.WaitOne()
    }
  }
  catch [System.Threading.AbandonedMutexException] { $checkerAcquired = $true }
  $fileGateWaitReported = $false
  while ($null -eq $fileGateStream) {
    try {
      $fileGateStream = [System.IO.File]::Open($fileGatePath,
        [System.IO.FileMode]::OpenOrCreate, [System.IO.FileAccess]::ReadWrite,
        [System.IO.FileShare]::None)
    } catch [System.IO.IOException] {
      if (-not $fileGateWaitReported) {
        Write-Output ('Waiting for the shared checker file gate: ' + $Source)
        $fileGateWaitReported = $true
      }
      Start-Sleep -Milliseconds 250
    }
  }
  Write-Output ('Checking Lean source: ' + $Source)
  New-Item -ItemType Directory -Path ([System.IO.Path]::GetDirectoryName($checkerStatusPath)) -Force | Out-Null
  @{
    source = $sourcePath
    shellProcessId = $PID
    startedUtc = [DateTime]::UtcNow.ToString('o')
    advisoryOnly = $true
  } | ConvertTo-Json | Set-Content -LiteralPath $checkerStatusPath -Encoding utf8
  if ($outputPath) {
    New-Item -ItemType Directory -Path ([System.IO.Path]::GetDirectoryName($outputPath)) -Force | Out-Null
  }
  Push-Location $projectDir
  try {
    if ($outputPath) { & $toolchainLean -j 2 -R $projectDir -o $outputPath $sourcePath }
    else { & $toolchainLean -j 2 -R $projectDir $sourcePath }
    $checkExit = $LASTEXITCODE
  } finally { Pop-Location }
} finally {
  if ($null -ne $fileGateStream) { $fileGateStream.Dispose() }
  if ($checkerAcquired) {
    if (Test-Path -LiteralPath $checkerStatusPath) { Remove-Item -LiteralPath $checkerStatusPath }
    $checkerMutex.ReleaseMutex()
  }
  $checkerMutex.Dispose()
  if ($null -ne $ticketStream) { $ticketStream.Dispose() }
}
exit $checkExit
