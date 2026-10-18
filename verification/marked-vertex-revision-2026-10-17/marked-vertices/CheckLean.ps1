param(
  [string]$Module = 'GinibreProducts/Ribbon/MarkedVertexDegreeBounds.lean',
  [switch]$CheckOnly,
  [string]$LogName
)
$ErrorActionPreference = 'Stop'
$markedReviewRoot = [System.IO.Path]::GetFullPath($PSScriptRoot)
$markedSourceRoot = Join-Path $markedReviewRoot 'lean'
$markedBuildRoot = Join-Path $markedReviewRoot 'build'
$markedDependencyRoot = 'C:\Users\Guangyi Zou\Desktop\product RMT'
$markedLean = 'C:\Users\Guangyi Zou\.elan\toolchains\leanprover--lean4---v4.32.1\bin\lean.exe'
$markedSource = [System.IO.Path]::GetFullPath((Join-Path $markedSourceRoot $Module))
$markedOutput = [System.IO.Path]::ChangeExtension(
  [System.IO.Path]::GetFullPath((Join-Path $markedBuildRoot $Module)), '.olean')
if (-not $markedSource.StartsWith($markedSourceRoot + [System.IO.Path]::DirectorySeparatorChar)) {
  throw 'The module source must stay within the marked-vertex review source directory.'
}
if (-not $markedOutput.StartsWith($markedBuildRoot + [System.IO.Path]::DirectorySeparatorChar)) {
  throw 'The module output must stay within the marked-vertex review build directory.'
}
New-Item -ItemType Directory -Path ([System.IO.Path]::GetDirectoryName($markedOutput)) -Force | Out-Null
if (-not (Test-Path -LiteralPath (Join-Path $markedBuildRoot 'GinibreProducts\Ribbon\Multigraph.olean'))) {
  Get-ChildItem -LiteralPath (Join-Path $markedDependencyRoot '.lake\build\lib\lean\GinibreProducts') |
    Copy-Item -Destination (Join-Path $markedBuildRoot 'GinibreProducts') -Recurse -Force
}
$markedLibraryPaths = @($markedBuildRoot, (Join-Path $markedDependencyRoot '.lake\build\lib\lean'))
$markedLibraryPaths += Get-ChildItem -LiteralPath (Join-Path $markedDependencyRoot '.lake\packages') -Directory |
  ForEach-Object { Join-Path $_.FullName '.lake\build\lib\lean' }
$env:LEAN_PATH = $markedLibraryPaths -join ';'
[Console]::OutputEncoding = [System.Text.UTF8Encoding]::new($false)
$markedArgs = @('-j', '2', '-R', $markedSourceRoot)
if (-not $CheckOnly) {
  $markedArgs += @('-o', $markedOutput)
}
$markedArgs += $markedSource
if ($LogName) {
  if ([System.IO.Path]::GetFileName($LogName) -ne $LogName) {
    throw 'A verification log name must be a filename, without a directory.'
  }
  $markedVerification = Join-Path $markedReviewRoot 'verification'
  New-Item -ItemType Directory -Path $markedVerification -Force | Out-Null
  $markedLogPath = Join-Path $markedVerification $LogName
  @(
    'Toolchain: leanprover/lean4:v4.32.1',
    ('Mode: ' + $(if ($CheckOnly) { 'check only' } else { 'compile' })),
    ('Source: ' + $markedSource),
    ('Source SHA256: ' + (Get-FileHash -LiteralPath $markedSource -Algorithm SHA256).Hash),
    ('Checked UTC: ' + [DateTime]::UtcNow.ToString('o'))
  ) | Set-Content -LiteralPath $markedLogPath -Encoding utf8
  & $markedLean @markedArgs 2>&1 | Tee-Object -FilePath $markedLogPath -Append
  $markedCheckExit = $LASTEXITCODE
  ('Exit code: ' + $markedCheckExit) | Add-Content -LiteralPath $markedLogPath -Encoding utf8
  exit $markedCheckExit
}
& $markedLean @markedArgs
exit $LASTEXITCODE
