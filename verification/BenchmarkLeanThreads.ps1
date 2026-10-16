param(
  [string[]]$Sources = @('GinibreProducts/Probability/GaussianPolynomial.lean', 'GinibreProducts/Tails/MatchingRow.lean'),
  [ValidateSet(1,2,4,8)][int[]]$Threads = @(2,4)
)
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$project = Split-Path -Parent $PSScriptRoot
if (@(Get-Process -Name lean -ErrorAction SilentlyContinue).Count) {
  throw 'Run this serial measurement only after all other Lean processes finish.'
}
$utf8 = [Text.UTF8Encoding]::new($false)
[Console]::OutputEncoding = $utf8
$lean = Join-Path $env:USERPROFILE '.elan/toolchains/leanprover--lean4---v4.32.1/bin/lean.exe'
$libraries = @((Join-Path $project '.lake/build/lib/lean'))
$libraries += Get-ChildItem -LiteralPath (Join-Path $project '.lake/packages') -Directory |
  ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' }
$env:LEAN_PATH = $libraries -join ';'
$scratch = Join-Path $project '.lake/build/lib/lean/_thread_benchmark'
$logs = Join-Path $PSScriptRoot 'thread-benchmark'
[void](New-Item -ItemType Directory -Path $scratch,$logs -Force)
$before = @{}
foreach ($folder in @('GinibreProducts','Audit')) {
  foreach ($file in Get-ChildItem -LiteralPath (Join-Path $project $folder) -Recurse -Filter '*.lean' -File) {
    $before[$file.FullName] = (Get-FileHash -LiteralPath $file.FullName).Hash
  }
}
$results = [Collections.Generic.List[object]]::new()
foreach ($relative in $Sources) {
  $source = [IO.Path]::GetFullPath((Join-Path $project $relative))
  if (-not $before.ContainsKey($source)) { throw ('Source is outside the frozen project: ' + $relative) }
  $label = $relative.Replace('/','.').Replace('\','.')
  foreach ($threadCount in $Threads) {
    $output = Join-Path $scratch ($label + '.j' + $threadCount + '.olean')
    if (Test-Path -LiteralPath $output) { Remove-Item -LiteralPath $output }
    $log = Join-Path $logs ($label + '.j' + $threadCount + '.log')
    $process = [Diagnostics.Process]::new()
    $process.StartInfo = [Diagnostics.ProcessStartInfo]::new()
    $process.StartInfo.FileName = $lean
    $process.StartInfo.WorkingDirectory = $project
    $process.StartInfo.UseShellExecute = $false
    $process.StartInfo.CreateNoWindow = $true
    $process.StartInfo.RedirectStandardOutput = $true
    $process.StartInfo.RedirectStandardError = $true
    $process.StartInfo.StandardOutputEncoding = $utf8
    $process.StartInfo.StandardErrorEncoding = $utf8
    foreach ($arg in @('-j', [string]$threadCount, '-R', $project, '-o', $output, $source)) {
      [void]$process.StartInfo.ArgumentList.Add($arg)
    }
    Write-Output ('Measuring {0}, {1} threads' -f $relative,$threadCount)
    $watch = [Diagnostics.Stopwatch]::StartNew()
    $started = $false
    $peak = 0L
    try {
      $started = $process.Start()
      if (-not $started) { throw 'The pinned compiler did not start.' }
      $stdout = $process.StandardOutput.ReadToEndAsync()
      $stderr = $process.StandardError.ReadToEndAsync()
      while (-not $process.WaitForExit(100)) {
        $process.Refresh()
        $peak = [Math]::Max($peak,$process.WorkingSet64)
      }
      $watch.Stop()
      [IO.File]::WriteAllText($log, $stdout.GetAwaiter().GetResult() + $stderr.GetAwaiter().GetResult(), $utf8)
      $code = $process.ExitCode
      if ($code -ne 0 -or -not (Test-Path -LiteralPath $output -PathType Leaf)) {
        throw ('Benchmark compilation failed; inspect ' + $log)
      }
      $row = [ordered]@{source=$relative;threads=$threadCount;wallSeconds=[Math]::Round($watch.Elapsed.TotalSeconds,3);
        cpuSeconds=[Math]::Round($process.TotalProcessorTime.TotalSeconds,3);peakWorkingSetMiB=[Math]::Round($peak/1MB,1);
        exitCode=$code;sourceSha256=$before[$source];outputSha256=(Get-FileHash -LiteralPath $output).Hash}
      $results.Add([pscustomobject]$row)
      Write-Output ($row | ConvertTo-Json -Compress)
    } finally {
      if ($started -and -not $process.HasExited) { $process.Kill($true); $process.WaitForExit() }
      $process.Dispose()
    }
  }
}
foreach ($path in $before.Keys) {
  if ((Get-FileHash -LiteralPath $path).Hash -ne $before[$path]) { throw ('Source changed during measurement: ' + $path) }
}
$receipt = [ordered]@{checkedUtc=[DateTime]::UtcNow.ToString('o');purpose='Local performance measurement, not proof certification';
  pinnedLeanSha256=(Get-FileHash -LiteralPath $lean).Hash;allSourcesUnchanged=$true;results=$results}
[IO.File]::WriteAllText((Join-Path $PSScriptRoot 'thread-benchmark.json'), ($receipt | ConvertTo-Json -Depth 7) + "`n", $utf8)
