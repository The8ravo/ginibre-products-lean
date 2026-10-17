param([switch]$ListOnly, [ValidateRange(1,12)][int]$Jobs = 12,
  [switch]$Resume, [switch]$AllowWarnings)
$ErrorActionPreference = 'Stop'
$projectUtf8 = [System.Text.UTF8Encoding]::new($false)
[Console]::OutputEncoding = $projectUtf8
$OutputEncoding = $projectUtf8
$projectDir = $PSScriptRoot
$moduleSources = [Collections.Generic.Dictionary[string,string]]::new([StringComparer]::Ordinal)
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
# Keep this restricted policy in step with canonical_imports in BuildLean.py.
# Comments/blank lines and column-zero single-module imports are supported.
# Unsupported headers fail closed; this is intentionally not a Lean grammar.
function Get-CanonicalLeanImports([string]$SourcePath) {
  $depth = 0
  $lineNumber = 0
  foreach ($line in [IO.File]::ReadAllLines($SourcePath, [Text.Encoding]::UTF8)) {
    $lineNumber++
    # Python and .NET disagree on non-CR/LF physical line separators.
    if ($line -cmatch '[\x0B\x0C\x1C-\x1E\x85\u2028\u2029]') {
      throw "Unsupported Lean header line separator: ${SourcePath}:${lineNumber}"
    }
    $visible = [Text.StringBuilder]::new()
    $cursor = 0
    while ($cursor -lt $line.Length) {
      $pair = if ($cursor + 1 -lt $line.Length) { $line.Substring($cursor, 2) } else { '' }
      if ($depth -gt 0) {
        if ($pair -ceq '/-') { $depth++; [void]$visible.Append('  '); $cursor += 2 }
        elseif ($pair -ceq '-/') { $depth--; [void]$visible.Append('  '); $cursor += 2 }
        else { [void]$visible.Append(' '); $cursor++ }
      } elseif ($pair -ceq '/-') {
        $depth = 1; [void]$visible.Append('  '); $cursor += 2
      } elseif ($pair -ceq '--') { break }
      else { [void]$visible.Append($line[$cursor]); $cursor++ }
    }
    $code = $visible.ToString()
    if (-not $code.Trim()) { continue }
    if ($code -cmatch '^import[ \t]+([A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*)[ \t]*$') {
      $Matches[1]
      continue
    }
    if ($code.TrimStart() -cmatch '^(?:(?:namespace|section|open|set_option|universe|variable|def|abbrev|theorem|lemma|example|instance|structure|class|inductive|opaque|axiom|attribute)(?=[ \t]|$)|(?:noncomputable|private|protected)[ \t]+(?:section|def|abbrev|theorem|lemma|instance|opaque)(?=[ \t]|$)|#)') {
      return
    }
    throw "Unsupported Lean header syntax: ${SourcePath}:${lineNumber}: $line"
  }
  if ($depth -gt 0) { throw "Unterminated Lean header comment: $SourcePath" }
}

$visitState = [Collections.Generic.Dictionary[string,int]]::new([StringComparer]::Ordinal)
$orderedModules = [System.Collections.Generic.List[string]]::new()
function Visit-Module([string]$moduleName) {
  if ($visitState[$moduleName] -eq 2) { return }
  if ($visitState[$moduleName] -eq 1) { throw "Import cycle at $moduleName" }
  $visitState[$moduleName] = 1
  foreach ($importedModule in @(Get-CanonicalLeanImports $moduleSources[$moduleName])) {
    if ($importedModule -cmatch '^(GinibreProducts|Audit)(\.|$)' -and
        -not $moduleSources.ContainsKey($importedModule)) {
      throw "Missing local source for $importedModule"
    }
    if ($moduleSources.ContainsKey($importedModule)) { Visit-Module $importedModule }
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
