param()
$ErrorActionPreference = 'Stop'
# Lean emits UTF-8; decode native output before recording proof diagnostics.
$projectUtf8 = [System.Text.UTF8Encoding]::new($false)
[Console]::OutputEncoding = $projectUtf8
$OutputEncoding = $projectUtf8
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
  'lake-manifest.json', 'verification/VerifyAxiomAudit.ps1', 'verification/CheckMainClosure.ps1',
  'verification/BuildLean.py')
$toolHashes = @($toolPaths | ForEach-Object {
  [ordered]@{path=$_;sha256=(Get-FileHash -LiteralPath $_ -Algorithm SHA256).Hash}
})
$buildLog = 'verification/main-closure-fresh-build.log'
$freshStartedUtc = [DateTimeOffset]::UtcNow
& ./CheckProject.ps1 2>&1 | Tee-Object -FilePath $buildLog
if ($LASTEXITCODE -ne 0) { throw ('Fresh closure compilation failed: ' + $LASTEXITCODE) }
$checkpoint = Get-Content -LiteralPath 'verification/parallel-checkpoint.json' -Raw | ConvertFrom-Json
if (-not $checkpoint.complete -or -not $checkpoint.warningsAsErrors -or
    $checkpoint.modules -ne $modules.Count -or $checkpoint.completed -ne $modules.Count -or
    $checkpoint.reused -ne 0 -or @($checkpoint.warningModules).Count -ne 0 -or
    [DateTimeOffset]$checkpoint.startedUtc -lt $freshStartedUtc) {
  throw 'The final certificate requires one complete fresh, warning-free closure with no checkpoint reuse.'
}
$accepted = @{}
foreach ($entry in $checkpoint.accepted) {
  if ($accepted.ContainsKey($entry.module)) { throw ('Duplicate scheduler module: ' + $entry.module) }
  if ($entry.warningFree -ne $true) { throw ('The final source closure contains a module with warnings: ' + $entry.module) }
  $accepted[$entry.module] = $entry
}
if ($accepted.Count -ne $modules.Count -or @($modules | Where-Object { -not $accepted.ContainsKey($_) }).Count) {
  throw 'The scheduler receipt does not contain exactly the actual audit source closure.'
}
$moduleAuditLog = 'verification/parallel-module-logs/Audit.MainCompletion.log'
if (-not (Test-Path -LiteralPath $moduleAuditLog)) { throw 'The fresh main completion audit log is missing.' }
$auditLog = 'verification/main-completion-fresh-audit.log'
Copy-Item -LiteralPath $moduleAuditLog -Destination $auditLog -Force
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
  if ($accepted[$_.module].sourceSha256 -ne $_.sourceSha256 -or
      $accepted[$_.module].objectSha256 -ne (Get-FileHash -LiteralPath $objectPath -Algorithm SHA256).Hash) {
    throw ('The fresh scheduler receipt does not match the final source and object: ' + $_.module)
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
