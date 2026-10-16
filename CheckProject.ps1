param([switch]$ListOnly, [ValidateRange(1,12)][int]$Jobs = 12,
  [switch]$Resume, [switch]$AllowWarnings)
$ErrorActionPreference = 'Stop'
$projectUtf8 = [System.Text.UTF8Encoding]::new($false)
[Console]::OutputEncoding = $projectUtf8
$OutputEncoding = $projectUtf8
$projectDir = $PSScriptRoot
$moduleSources = @{}
Get-ChildItem -LiteralPath $projectDir -File -Filter '*.lean' | ForEach-Object {
  $moduleSources[$_.BaseName] = $_.FullName
}
foreach ($sourceFolder in @('GinibreProducts', 'Audit')) {
  Get-ChildItem -LiteralPath (Join-Path $projectDir $sourceFolder) -Recurse -File -Filter '*.lean' |
    ForEach-Object {
      $moduleName = $_.FullName.Substring($projectDir.Length + 1)
      $moduleName = $moduleName.Substring(0, $moduleName.Length - 5).Replace('\', '.').Replace('/', '.')
      $moduleSources[$moduleName] = $_.FullName
    }
}
$visitState = @{}
$orderedModules = [System.Collections.Generic.List[string]]::new()
function Visit-Module([string]$moduleName) {
  if ($visitState[$moduleName] -eq 2) { return }
  if ($visitState[$moduleName] -eq 1) { throw "Import cycle at $moduleName" }
  $visitState[$moduleName] = 1
  foreach ($sourceLine in Get-Content -LiteralPath $moduleSources[$moduleName]) {
    if ($sourceLine -match '^import\s+([A-Za-z0-9_.]+)\s*$') {
      $importedModule = $Matches[1]
      if ($moduleSources.ContainsKey($importedModule)) { Visit-Module $importedModule }
    }
  }
  $visitState[$moduleName] = 2
  $orderedModules.Add($moduleName)
}
Visit-Module 'Audit'
if ($ListOnly) { $orderedModules; return }
$expectedMathlibRevision = '520045ab14e26149ee970e2e617ca04b09bde5d6'
$actualMathlibRevision = & git -C (Join-Path $projectDir '.lake\packages\mathlib') rev-parse HEAD
if ($LASTEXITCODE -ne 0 -or $actualMathlibRevision.Trim() -ne $expectedMathlibRevision) {
  throw 'The cached mathlib checkout does not match the pinned project revision.'
}
Write-Output ('Pinned mathlib: ' + $actualMathlibRevision.Trim())
$python = Get-Command python -ErrorAction Stop
$projectPowerShell = Join-Path $PSHOME 'pwsh.exe'
if (-not (Test-Path -LiteralPath $projectPowerShell)) {
  $projectPowerShell = Join-Path $PSHOME 'powershell.exe'
}
$buildArguments = @('-X', 'utf8', (Join-Path $projectDir 'verification/BuildLean.py'),
  '--project', $projectDir, '--pwsh', $projectPowerShell, '--jobs', $Jobs)
if ($Resume) { $buildArguments += '--resume' }
if ($AllowWarnings) { $buildArguments += '--allow-warnings' }
& $python.Source @buildArguments
if ($LASTEXITCODE -ne 0) { throw ('Lean closure build failed (exit ' + $LASTEXITCODE + ').') }
