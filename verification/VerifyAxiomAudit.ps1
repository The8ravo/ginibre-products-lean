param(
  [Parameter(Mandatory=$true)][string]$AuditSource,
  [Parameter(Mandatory=$true)][string]$AuditLog,
  [Parameter(Mandatory=$true)][int]$ExpectedCount
)
$ErrorActionPreference = 'Stop'
$auditText = Get-Content -LiteralPath $AuditLog -Raw
$expectedNames = @(Get-Content -LiteralPath $AuditSource |
  Where-Object { $_ -match '^#print axioms ' } |
  ForEach-Object { ($_ -replace '^#print axioms ', '').Trim() })
$dependencyBlocks = [regex]::Matches($auditText,
  "(?s)'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
$emptyBlocks = [regex]::Matches($auditText,
  "'([^']+)' does not depend on any axioms")
$actualNames = @($dependencyBlocks | ForEach-Object { $_.Groups[1].Value }) +
  @($emptyBlocks | ForEach-Object { $_.Groups[1].Value })
$axiomsFound = @($dependencyBlocks | ForEach-Object {
  $_.Groups[2].Value.Split(',') | ForEach-Object { $_.Trim() } |
    Where-Object { $_ }
} | Sort-Object -Unique)
$allowedAxioms = @('propext', 'Classical.choice', 'Quot.sound')
$badAxioms = @($axiomsFound | Where-Object { $_ -notin $allowedAxioms })
$missingNames = @($expectedNames | Where-Object { $_ -notin $actualNames })
$unexpectedNames = @($actualNames | Where-Object { $_ -notin $expectedNames })
if ($expectedNames.Count -ne $ExpectedCount) {
  throw "Expected $ExpectedCount selected checks; found $($expectedNames.Count)."
}
if ($actualNames.Count -ne $ExpectedCount) {
  throw "Expected $ExpectedCount results; found $($actualNames.Count)."
}
if (@($expectedNames | Sort-Object -Unique).Count -ne $ExpectedCount) {
  throw 'Audit source repeats a selected declaration.'
}
if (@($actualNames | Sort-Object -Unique).Count -ne $ExpectedCount) {
  throw 'Audit output repeats a declaration result.'
}
if ($badAxioms.Count) { throw "Unapproved axioms: $($badAxioms -join ', ')" }
if ($missingNames.Count) { throw "Missing results: $($missingNames -join ', ')" }
if ($unexpectedNames.Count) { throw "Unexpected results: $($unexpectedNames -join ', ')" }
if ($auditText -match ': error:|: warning:') { throw 'Audit log contains diagnostics.' }
Write-Output "Selected declarations checked: $($actualNames.Count)"
Write-Output "Axioms found: $($axiomsFound -join ', ')"
Write-Output "Axiom-free declarations: $($emptyBlocks.Count)"
Write-Output "Result: all $ExpectedCount exact selected declarations use only the permitted standard axioms."
