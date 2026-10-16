param()
$ErrorActionPreference = 'Stop'
$projectDir = Split-Path -Parent $PSScriptRoot
Set-Location -LiteralPath $projectDir
$modules = @(& ./CheckProject.ps1 -ListOnly)
if ('Audit.MainCompletion' -notin $modules -or 'GinibreProducts.Main.Theorem' -notin $modules) {
  throw 'The root audit must include the actual closed main theorem and its completion audit.'
}
$mathlibDir = Join-Path $projectDir '.lake/packages/mathlib'
$dependencyChanges = @(& git --no-optional-locks -C $mathlibDir status --porcelain --untracked-files=no)
if ($LASTEXITCODE -ne 0 -or $dependencyChanges.Count) {
  throw 'The pinned mathlib tracked files must be unchanged for the final fresh build.'
}
$sources = @($modules | ForEach-Object {
  $relative = $_.Replace('.', '/') + '.lean'
  [ordered]@{module=$_;source=$relative;
    sourceSha256=(Get-FileHash -LiteralPath $relative -Algorithm SHA256).Hash}
})
$toolPaths = @('CheckProject.ps1', 'CheckLean.ps1', 'lean-toolchain', 'lakefile.toml',
  'lake-manifest.json', 'verification/VerifyAxiomAudit.ps1', 'verification/CheckMainClosure.ps1')
$toolHashes = @($toolPaths | ForEach-Object {
  [ordered]@{path=$_;sha256=(Get-FileHash -LiteralPath $_ -Algorithm SHA256).Hash}
})
$buildLog = 'verification/main-closure-fresh-build.log'
& ./CheckProject.ps1 2>&1 | Tee-Object -FilePath $buildLog
if ($LASTEXITCODE -ne 0) { throw ('Fresh closure compilation failed: ' + $LASTEXITCODE) }
$lines = @(Get-Content -LiteralPath $buildLog)
$auditStart = -1
$auditEnd = $lines.Count
for ($i = 0; $i -lt $lines.Count; $i++) {
  if ($lines[$i] -match '^Checking Lean source:.*[\\/]Audit[\\/]MainCompletion\.lean$') {
    $auditStart = $i
  } elseif ($auditStart -ge 0 -and $lines[$i] -match '^Checking ') {
    $auditEnd = $i
    break
  }
}
if ($auditStart -lt 0) { throw 'The fresh main completion audit was not found in the compiler log.' }
$auditLog = 'verification/main-completion-fresh-audit.log'
$lines[$auditStart..($auditEnd - 1)] | Set-Content -LiteralPath $auditLog -Encoding utf8
& ./verification/VerifyAxiomAudit.ps1 -AuditSource 'Audit/MainCompletion.lean' `
  -AuditLog $auditLog -ExpectedCount 2 2>&1 |
  Tee-Object -FilePath 'verification/main-completion-axiom-validation.log'
if ($LASTEXITCODE -ne 0) { throw 'Strict final axiom validation failed.' }
$artifacts = @($sources | ForEach-Object {
  if ((Get-FileHash -LiteralPath $_.source -Algorithm SHA256).Hash -ne $_.sourceSha256) {
    throw ('A source changed during the fresh build: ' + $_.source)
  }
  $objectPath = '.lake/build/lib/lean/' + $_.module.Replace('.', '/') + '.olean'
  if (-not (Test-Path -LiteralPath $objectPath) -or
      (Get-Item -LiteralPath $objectPath).LastWriteTimeUtc -lt
        (Get-Item -LiteralPath $_.source).LastWriteTimeUtc) {
    throw ('A fresh object is missing: ' + $_.module)
  }
  [ordered]@{module=$_.module;source=$_.source;sourceSha256=$_.sourceSha256;
    object=$objectPath;objectSha256=(Get-FileHash -LiteralPath $objectPath -Algorithm SHA256).Hash}
})
foreach ($entry in $toolHashes) {
  if ((Get-FileHash -LiteralPath $entry.path -Algorithm SHA256).Hash -ne $entry.sha256) {
    throw ('A verification input changed during the fresh build: ' + $entry.path)
  }
}
$dependencyChanges = @(& git --no-optional-locks -C $mathlibDir status --porcelain --untracked-files=no)
if ($LASTEXITCODE -ne 0 -or $dependencyChanges.Count) {
  throw 'The mathlib tracked files changed during the final fresh build.'
}
$finalMathlibRevision = & git --no-optional-locks -C $mathlibDir rev-parse HEAD
if ($LASTEXITCODE -ne 0 -or $finalMathlibRevision.Trim() -ne '520045ab14e26149ee970e2e617ca04b09bde5d6') {
  throw 'The mathlib revision changed during the final fresh build.'
}
[ordered]@{status='verified';checkedUtc=[DateTime]::UtcNow.ToString('o');
  mainTheoremProved=$true;mainSupremumProved=$true;sourceClosureFreshlyBuilt=$true;
  compilerExitCode=0;auditedClosedTargets=2;modulesVerified=$modules.Count;
  buildLog=$buildLog;buildLogSha256=(Get-FileHash -LiteralPath $buildLog -Algorithm SHA256).Hash;
  auditLog=$auditLog;auditLogSha256=(Get-FileHash -LiteralPath $auditLog -Algorithm SHA256).Hash;
  permittedAxioms=@('propext','Classical.choice','Quot.sound');
  mathlibRevision='520045ab14e26149ee970e2e617ca04b09bde5d6';mathlibTrackedTreeClean=$true;
  artifacts=$artifacts;tools=$toolHashes} |
  ConvertTo-Json -Depth 10 | Set-Content -LiteralPath 'verification/main-completion-verified.json' -Encoding utf8
Write-Output ('Verified both closed original targets after freshly compiling ' + $modules.Count + ' modules.')
