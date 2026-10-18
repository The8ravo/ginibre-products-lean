param([string]$ProjectRoot = 'C:\Users\Guangyi Zou\Desktop\product RMT')
$ErrorActionPreference = 'Stop'
$markedCertificatePath = Join-Path $ProjectRoot 'verification/main-completion-verified.json'
$markedCertificate = Get-Content -LiteralPath $markedCertificatePath -Raw | ConvertFrom-Json
$markedCheckpoint = Get-Content -LiteralPath (Join-Path $ProjectRoot 'verification/parallel-checkpoint.json') -Raw | ConvertFrom-Json
if ($markedCertificate.status -ne 'verified' -or $markedCertificate.modulesVerified -ne 546 -or
    -not $markedCertificate.sourceClosureFreshlyBuilt -or -not $markedCheckpoint.complete -or
    $markedCheckpoint.completed -ne 546 -or $markedCheckpoint.reused -ne 0 -or $markedCheckpoint.warningCount -ne 0) {
  throw 'The current complete 546-module fresh verification is required.'
}
$markedAuditSource = Join-Path $ProjectRoot 'Audit/MarkedVertices.lean'
$markedAuditLog = Join-Path $ProjectRoot 'verification/parallel-module-logs/Audit.MarkedVertices.log'
$markedValidationLog = Join-Path $PSScriptRoot 'marked-vertices-48-axiom-check.log'
$markedFreshLogCopy = Join-Path $PSScriptRoot 'marked-vertices-48-fresh-module.log'
$markedOutput = @(& (Join-Path $ProjectRoot 'verification/VerifyAxiomAudit.ps1') `
  -AuditSource $markedAuditSource -AuditLog $markedAuditLog -ExpectedCount 48)
$markedOutput | Set-Content -LiteralPath $markedValidationLog -Encoding utf8
Copy-Item -LiteralPath $markedAuditLog -Destination $markedFreshLogCopy
$markedReceipt = [ordered]@{
  status = 'passed'
  checkedUtc = [DateTime]::UtcNow.ToString('o')
  expectedCount = 48
  auditSource = 'Audit/MarkedVertices.lean'
  auditSourceSha256 = (Get-FileHash -LiteralPath $markedAuditSource -Algorithm SHA256).Hash
  auditLog = 'verification/parallel-module-logs/Audit.MarkedVertices.log'
  auditLogSha256 = (Get-FileHash -LiteralPath $markedAuditLog -Algorithm SHA256).Hash
  archivedAuditLog = 'marked-vertices-48-fresh-module.log'
  validationLogSha256 = (Get-FileHash -LiteralPath $markedValidationLog -Algorithm SHA256).Hash
  certificateSha256 = (Get-FileHash -LiteralPath $markedCertificatePath -Algorithm SHA256).Hash
  permittedAxioms = @('propext', 'Classical.choice', 'Quot.sound')
}
$markedReceipt | ConvertTo-Json -Depth 4 | Set-Content -LiteralPath (Join-Path $PSScriptRoot 'marked-vertices-48-axiom-check.json') -Encoding utf8
$markedOutput
