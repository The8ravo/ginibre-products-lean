param([switch]$ListOnly)
$ErrorActionPreference = 'Stop'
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
foreach ($moduleName in $orderedModules) {
  $compiledPath = Join-Path $projectDir ('.lake\build\lib\lean\' + $moduleName.Replace('.', '\') + '.olean')
  New-Item -ItemType Directory -Path ([System.IO.Path]::GetDirectoryName($compiledPath)) -Force | Out-Null
  Write-Output "Checking $moduleName"
  & (Join-Path $projectDir 'CheckLean.ps1') -Source $moduleSources[$moduleName] -Output $compiledPath
  if ($LASTEXITCODE -ne 0) { throw "Lean failed for $moduleName (exit $LASTEXITCODE)." }
}
Write-Output "Verified $($orderedModules.Count) local modules, including the root audit closure."
