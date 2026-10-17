param(
  [Parameter(Mandatory=$true)][string]$AuditSource,
  [Parameter(Mandatory=$true)][string]$AuditLog,
  [Parameter(Mandatory=$true)][int]$ExpectedCount
)
$ErrorActionPreference = 'Stop'
# Lean identifiers use exact spelling; linguistic PowerShell comparisons are unsuitable.
function New-OrdinalStringSet([string[]]$Values) {
  $set = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
  foreach ($value in $Values) { [void]$set.Add($value) }
  return ,$set
}
$auditText = Get-Content -LiteralPath $AuditLog -Raw
$expectedNames = @(Get-Content -LiteralPath $AuditSource |
  Where-Object { $_ -cmatch '^#print axioms ' } |
  ForEach-Object { ($_ -creplace '^#print axioms ', '').Trim() })
$dependencyBlocks = [regex]::Matches($auditText,
  "(?s)'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
$emptyBlocks = [regex]::Matches($auditText,
  "'([^']+)' does not depend on any axioms")
$actualNames = @($dependencyBlocks | ForEach-Object { $_.Groups[1].Value }) +
  @($emptyBlocks | ForEach-Object { $_.Groups[1].Value })
$expectedSet = New-OrdinalStringSet $expectedNames
$actualSet = New-OrdinalStringSet $actualNames
$axiomSet = New-OrdinalStringSet @($dependencyBlocks | ForEach-Object {
  $_.Groups[2].Value.Split(',') | ForEach-Object { $_.Trim() } |
    Where-Object { $_ }
})
$axiomsFound = @($axiomSet | Sort-Object -CaseSensitive)
$allowedAxioms = New-OrdinalStringSet @('propext', 'Classical.choice', 'Quot.sound')
$badAxioms = @($axiomsFound | Where-Object { -not $allowedAxioms.Contains($_) })
$missingNames = @($expectedNames | Where-Object { -not $actualSet.Contains($_) })
$unexpectedNames = @($actualNames | Where-Object { -not $expectedSet.Contains($_) })
if ($expectedNames.Count -ne $ExpectedCount) {
  throw "Expected $ExpectedCount selected checks; found $($expectedNames.Count)."
}
if ($actualNames.Count -ne $ExpectedCount) {
  throw "Expected $ExpectedCount results; found $($actualNames.Count)."
}
if ($expectedSet.Count -ne $ExpectedCount) {
  throw 'Audit source repeats a selected declaration.'
}
if ($actualSet.Count -ne $ExpectedCount) {
  throw 'Audit output repeats a declaration result.'
}
if ($badAxioms.Count) { throw "Unapproved axioms: $($badAxioms -join ', ')" }
if ($missingNames.Count) { throw "Missing results: $($missingNames -join ', ')" }
if ($unexpectedNames.Count) { throw "Unexpected results: $($unexpectedNames -join ', ')" }
if ($auditText -match '(?im)(?:^|:\s*)(?:error|warning):') { throw 'Audit log contains diagnostics.' }
Write-Output "Selected declarations checked: $($actualNames.Count)"
Write-Output "Axioms found: $($axiomsFound -join ', ')"
Write-Output "Axiom-free declarations: $($emptyBlocks.Count)"
Write-Output "Result: all $ExpectedCount exact selected declarations use only the permitted standard axioms."
