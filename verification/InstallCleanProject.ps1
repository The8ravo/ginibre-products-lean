[CmdletBinding(SupportsShouldProcess = $true, ConfirmImpact = 'Medium')]
param(
  [string]$StageRoot = (Split-Path -Parent $PSScriptRoot),
  [string]$DestinationRoot = 'C:\Users\Guangyi Zou\Desktop\product RMT',
  [string]$BuildPowerShell = (Join-Path $PSHOME 'pwsh.exe')
)

# This installer performs file operations only. It never invokes Lean, Python,
# Git, a shell helper, or the installed checkers. Run the fresh Desktop checker
# separately after this script finishes. -WhatIf performs all preflight reads.
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$utf8 = [System.Text.UTF8Encoding]::new($false)
$pathComparison = [StringComparison]::OrdinalIgnoreCase

function Get-FullRoot([string]$Path) {
  return [IO.Path]::GetFullPath($Path).TrimEnd([char[]]@('\', '/'))
}

function Assert-NoReparsePoint([string]$Root, [string]$Path) {
  $rootFull = Get-FullRoot $Root
  $current = [IO.Path]::GetFullPath($Path)
  while ($true) {
    if (Test-Path -LiteralPath $current) {
      $item = Get-Item -LiteralPath $current -Force
      if (($item.Attributes -band [IO.FileAttributes]::ReparsePoint) -ne 0) {
        throw ('A selected path is a reparse point: ' + $current)
      }
    }
    if ($current.Equals($rootFull, $pathComparison)) { break }
    $parent = [IO.Path]::GetDirectoryName($current)
    if (-not $parent -or -not ($parent.Equals($rootFull, $pathComparison) -or
        $parent.StartsWith($rootFull + [IO.Path]::DirectorySeparatorChar, $pathComparison))) {
      throw ('Selected path escaped its checked root: ' + $Path)
    }
    $current = $parent
  }
}

function Get-SafeChildPath([string]$Root, [string]$RelativePath) {
  if ([string]::IsNullOrWhiteSpace($RelativePath) -or [IO.Path]::IsPathRooted($RelativePath) -or
      $RelativePath -match '[:*?"<>|]' -or
      @($RelativePath -split '[/\\]' | Where-Object { $_ -eq '..' -or $_ -eq '' }).Count) {
    throw ('Unsafe relative path: ' + $RelativePath)
  }
  $rootFull = Get-FullRoot $Root
  $full = [IO.Path]::GetFullPath((Join-Path $rootFull $RelativePath))
  if (-not $full.StartsWith($rootFull + [IO.Path]::DirectorySeparatorChar, $pathComparison)) {
    throw ('Selected path escaped its checked root: ' + $RelativePath)
  }
  Assert-NoReparsePoint $rootFull $full
  return $full
}

function Get-Sha256([string]$Path) {
  if (-not (Test-Path -LiteralPath $Path -PathType Leaf)) { throw ('Missing file: ' + $Path) }
  return (Get-FileHash -LiteralPath $Path -Algorithm SHA256).Hash.ToUpperInvariant()
}

function Get-TextSha256([string]$Value) {
  $algorithm = [Security.Cryptography.SHA256]::Create()
  try { return [BitConverter]::ToString($algorithm.ComputeHash($utf8.GetBytes($Value))).Replace('-', '') }
  finally { $algorithm.Dispose() }
}

function Assert-Sha256([string]$Path, [string]$Expected) {
  if ($Expected -notmatch '^[A-Fa-f0-9]{64}$' -or (Get-Sha256 $Path) -ne $Expected) {
    throw ('File hash does not match the frozen input: ' + $Path)
  }
}

function Read-Json([string]$Path) {
  return [IO.File]::ReadAllText($Path, $utf8) | ConvertFrom-Json
}

function Get-ActiveLeanPaths([string]$Root) {
  $result = [Collections.Generic.List[string]]::new()
  foreach ($item in Get-ChildItem -LiteralPath $Root -File -Filter '*.lean') {
    [void]$result.Add($item.FullName.Substring($Root.Length + 1).Replace('\', '/'))
  }
  foreach ($folder in @('GinibreProducts', 'Audit')) {
    $path = Get-SafeChildPath $Root $folder
    if (Test-Path -LiteralPath $path -PathType Container) {
      foreach ($item in Get-ChildItem -LiteralPath $path -Recurse -File -Filter '*.lean') {
        Assert-NoReparsePoint $Root $item.FullName
        [void]$result.Add($item.FullName.Substring($Root.Length + 1).Replace('\', '/'))
      }
    }
  }
  return $result.ToArray()
}

function New-SafeParent([string]$Root, [string]$RelativePath) {
  $file = Get-SafeChildPath $Root $RelativePath
  $parent = [IO.Path]::GetDirectoryName($file)
  Assert-NoReparsePoint $Root $parent
  if (-not (Test-Path -LiteralPath $parent -PathType Container)) {
    [void](New-Item -ItemType Directory -Path $parent -Force)
  }
  Assert-NoReparsePoint $Root $parent
  return $file
}

$stage = Get-FullRoot $StageRoot
$destination = Get-FullRoot $DestinationRoot
$fixedDestination = Get-FullRoot 'C:\Users\Guangyi Zou\Desktop\product RMT'
if (-not $destination.Equals($fixedDestination, $pathComparison) -or
    $stage.Equals($destination, $pathComparison)) {
  throw 'The installer is restricted to the explicitly named Desktop project, using a separate staging project.'
}
foreach ($root in @($stage, $destination)) {
  if (-not (Test-Path -LiteralPath $root -PathType Container)) { throw ('Missing project root: ' + $root) }
  Assert-NoReparsePoint $root $root
}

$manifestPath = Get-SafeChildPath $stage 'verification/cleanup-removals.json'
$manifestHash = Get-Sha256 $manifestPath
$manifest = Read-Json $manifestPath
if ($manifest.schemaVersion -ne 1 -or $manifest.retainedCount -ne 531 -or
    $manifest.baselineCount -ne 543 -or $manifest.retiredCount -ne 12 -or
    -not (Get-FullRoot $manifest.stageRoot).Equals($stage, $pathComparison) -or
    -not (Get-FullRoot $manifest.productionRoot).Equals($destination, $pathComparison)) {
  throw 'The reviewed install manifest does not describe the expected 543 to 531 cleanup.'
}
$retained = @($manifest.retainedModules)
$retired = @($manifest.retiredModules)
if ($retained.Count -ne 531 -or $retired.Count -ne 12) { throw 'Unexpected source allowlist size.' }

$moduleSet = @{}
$baselineByPath = @{}
$imports = @{}
$sourceSnapshot = @{}
foreach ($entry in @($retained) + @($retired)) {
  if ($entry.module -notmatch '^(GinibreProducts|Audit)(\.[A-Za-z0-9_]+)*$' -or
      $entry.source -cne ($entry.module.Replace('.', '/') + '.lean') -or
      $baselineByPath.ContainsKey($entry.source)) {
    throw ('Invalid or duplicate source allowlist entry: ' + $entry.module)
  }
  $baselineByPath[$entry.source] = $entry.baselineSourceSha256
}
foreach ($entry in $retained) {
  $moduleSet[$entry.module] = $entry
  $path = Get-SafeChildPath $stage $entry.source
  $sourceSnapshot[$entry.source] = Get-Sha256 $path
}
foreach ($requiredModule in @('Audit', 'GinibreProducts', 'Audit.MainCompletion', 'GinibreProducts.Main.Theorem')) {
  if (-not $moduleSet.ContainsKey($requiredModule)) { throw ('Missing closed-target root: ' + $requiredModule) }
}
foreach ($entry in $retained) {
  $deps = [Collections.Generic.List[string]]::new()
  foreach ($line in [IO.File]::ReadAllLines((Get-SafeChildPath $stage $entry.source), $utf8)) {
    if ($line -match '^import\s+([A-Za-z0-9_.]+)\s*$') {
      $dep = $Matches[1]
      if ($dep -match '^(GinibreProducts|Audit)(\.|$)') {
        if (-not $moduleSet.ContainsKey($dep)) { throw ('Import leaves the reviewed closure: ' + $dep) }
        [void]$deps.Add($dep)
      }
    } elseif ($line.StartsWith('import ')) { throw ('Unsupported import syntax in ' + $entry.source) }
  }
  $imports[$entry.module] = $deps.ToArray()
}
$visited = @{}
$visiting = @{}
function Visit-InstallModule([string]$Module) {
  if ($visited.ContainsKey($Module)) { return }
  if ($visiting.ContainsKey($Module)) { throw ('Import cycle: ' + $Module) }
  $visiting[$Module] = $true
  foreach ($dep in $imports[$Module]) { Visit-InstallModule $dep }
  [void]$visiting.Remove($Module)
  $visited[$Module] = $true
}
Visit-InstallModule 'Audit'
if ($visited.Count -ne 531) { throw 'The actual Audit import closure differs from the reviewed 531-source allowlist.' }

$buildInputs = @('CheckProject.ps1', 'CheckLean.ps1', 'lean-toolchain', 'lakefile.toml',
  'lake-manifest.json', 'verification/VerifyAxiomAudit.ps1',
  'verification/CheckMainClosure.ps1', 'verification/BuildLean.py')
if ((@($manifest.buildInputs) -join "`n") -cne ($buildInputs -join "`n")) {
  throw 'The reviewed eight verification inputs differ from the scheduler contract.'
}
$buildRows = [Collections.Generic.List[string]]::new()
$supportSnapshot = @{}
foreach ($relative in $buildInputs) {
  $hash = Get-Sha256 (Get-SafeChildPath $stage $relative)
  $supportSnapshot[$relative] = $hash
  [void]$buildRows.Add($relative + ':' + $hash)
}
if (-not (Test-Path -LiteralPath $BuildPowerShell -PathType Leaf)) {
  throw 'Supply -BuildPowerShell with the exact PowerShell executable used by the staging scheduler.'
}
$powerShellPath = [IO.Path]::GetFullPath($BuildPowerShell)
$powerShellHash = Get-Sha256 $powerShellPath
[void]$buildRows.Add('warningsAsErrors:True')
[void]$buildRows.Add('powerShell:' + $powerShellPath)
[void]$buildRows.Add('powerShellSha256:' + $powerShellHash)
$buildInputsHash = Get-TextSha256 ($buildRows.ToArray() -join "`n")

$checkpointPath = Get-SafeChildPath $stage 'verification/parallel-checkpoint.json'
$checkpointHash = Get-Sha256 $checkpointPath
$checkpoint = Read-Json $checkpointPath
if ($checkpoint.complete -ne $true -or $checkpoint.warningsAsErrors -ne $true -or
    $checkpoint.modules -ne 531 -or $checkpoint.completed -ne 531 -or
    @($checkpoint.warningModules).Count -ne 0 -or
    $checkpoint.buildInputsSha256 -ne $buildInputsHash) {
  throw 'A complete strict 531-module staging checkpoint with the current eight inputs and PowerShell fingerprint is required. The old final certificate is not an install gate.'
}
$accepted = @{}
foreach ($entry in @($checkpoint.accepted)) {
  if (-not $moduleSet.ContainsKey($entry.module) -or $accepted.ContainsKey($entry.module)) {
    throw ('Unexpected or duplicate staging checkpoint entry: ' + $entry.module)
  }
  if ($entry.warningFree -ne $true) { throw ('Staging checkpoint contains a module with warnings: ' + $entry.module) }
  $accepted[$entry.module] = $entry
}
if ($accepted.Count -ne 531) { throw 'The strict staging checkpoint does not contain exactly 531 accepted modules.' }
foreach ($entry in $retained) {
  $proof = $accepted[$entry.module]
  if ($proof.sourceSha256 -ne $sourceSnapshot[$entry.source]) {
    throw ('Staging source changed after its accepted check: ' + $entry.source)
  }
  $objectRelative = '.lake/build/lib/lean/' + $entry.module.Replace('.', '/') + '.olean'
  Assert-Sha256 (Get-SafeChildPath $stage $objectRelative) $proof.objectSha256
  $dependencyRows = @($imports[$entry.module] | ForEach-Object {
    $_ + ':' + $accepted[$_].sourceSha256 + ':' + $accepted[$_].objectSha256
  })
  if ((Get-TextSha256 ($dependencyRows -join "`n")) -ne $proof.dependenciesSha256) {
    throw ('Accepted dependency fingerprint changed: ' + $entry.module)
  }
}

# Every supplemental file is explicit. In particular, never copy a staging
# final certificate, old build/audit logs, checkpoint, cache, or a directory.
# Add later applied batches by exact path in both this list and the manifest.
# Migration files are provenance only; the installer never invokes them.
$permittedExtras = @('.gitignore', '.gitattributes', 'README.md',
  'verification/verified-before-cleanup.json', 'verification/cleanup-summary.json',
  'verification/cleanup-edits-max.json', 'verification/cleanup-ribbon-modifications.json',
  'verification/cleanup-residual-applied-max.json', 'verification/cleanup-residual-02-applied-max.json',
  'verification/cleanup-residual-03-applied-max.json', 'verification/cleanup-residual-04-applied-max.json',
  'verification/cleanup-residual-05-applied-max.json', 'verification/cleanup-residual-06-applied-max.json',
  'verification/cleanup-residual-07-applied-max.json', 'verification/cleanup-residual-08-applied-max.json',
  'verification/cleanup-residual-09-applied-max.json', 'verification/cleanup-residual-10-applied-max.json',
  'verification/cleanup-residual-11-applied-max.json',
  'verification/cleanup-residual-12-applied-max.json',
  'verification/cleanup-ribbon-residual-08-applied-max.json',
  'verification/cleanup-ribbon-residual-09-applied-max.json', 'verification/cleanup-ribbon-residual-10-applied-max.json',
  'verification/cleanup-ribbon-residual-11-applied-max.json',
  'verification/cleanup-ribbon-residual-proposals.json', 'verification/cleanup-redundancy-review.md',
  'verification/cleanup-post-edit-review.md', 'verification/theorem-statement-fidelity-audit.md',
  'verification/statement-correspondence-review.md', 'verification/cleanup-report.md',
  'verification/cleanup-removals.json', 'verification/InstallCleanProject.ps1',
  'verification/test_build_scheduler.py', 'verification/MigrateConcurrencyCache.py',
  'verification/concurrency-upgrade-migration.json', 'verification/concurrency-migration-independent-review.json',
  'verification/MigrateMemoryAdmissionCache.py', 'verification/memory-tuning-migration.json',
  'verification/migration-independent-review.json', 'verification/BenchmarkLeanThreads.ps1',
  'verification/thread-benchmark.json', 'verification/build-performance-review.md',
  'verification/parallel-resource-samples.json', 'verification/parallel-resource-12-samples.json',
  'verification/MigrateProcessCapCache.py',
  'verification/process-cap-migration.json', 'verification/process-cap-independent-review.json',
  'verification/MigrateCheckpointWriteCache.py', 'verification/checkpoint-write-migration.json',
  'verification/checkpoint-write-independent-review.json')
$supplemental = @($manifest.supplementalFiles)
$supplementalSeen = @{}
foreach ($entry in $supplemental) {
  if ($entry.path -cnotin $permittedExtras -or $supplementalSeen.ContainsKey($entry.path)) {
    throw ('Unapproved or duplicate supplemental file: ' + $entry.path)
  }
  $supplementalSeen[$entry.path] = $true
  $supportSnapshot[$entry.path] = Get-Sha256 (Get-SafeChildPath $stage $entry.path)
}
if ($supplemental.Count -ne $permittedExtras.Count) { throw 'The reviewed supplemental allowlist is incomplete.' }
$baselinePath = Get-SafeChildPath $stage 'verification/verified-before-cleanup.json'
Assert-Sha256 $baselinePath $manifest.baselineCertificateSha256
$baseline = Read-Json $baselinePath
if ($baseline.modulesVerified -ne 543 -or @($baseline.artifacts).Count -ne 543) {
  throw 'The preserved pre-cleanup certificate does not cover exactly 543 modules.'
}
foreach ($entry in @($baseline.artifacts)) {
  if (-not $baselineByPath.ContainsKey($entry.source) -or
      $baselineByPath[$entry.source] -ne $entry.sourceSha256) {
    throw ('The reviewed baseline source differs from its preserved certificate: ' + $entry.source)
  }
}
foreach ($relative in Get-ActiveLeanPaths $destination) {
  if (-not $baselineByPath.ContainsKey($relative)) { throw ('Unexpected active Desktop Lean source: ' + $relative) }
}

$archiveRelative = 'development/retired-before-cleanup'
if ($manifest.archiveRelativeRoot -cne $archiveRelative) { throw 'Unexpected retirement archive location.' }
foreach ($entry in $retired) {
  $activePath = Get-SafeChildPath $destination $entry.source
  $archivePath = Get-SafeChildPath $destination ($archiveRelative + '/' + $entry.source)
  if (-not (Test-Path -LiteralPath $activePath) -and -not (Test-Path -LiteralPath $archivePath)) {
    throw ('Retired source is absent from both its active and preserved paths: ' + $entry.source)
  }
  foreach ($path in @($activePath, $archivePath)) {
    if (Test-Path -LiteralPath $path) { Assert-Sha256 $path $entry.baselineSourceSha256 }
  }
}
$copyPlan = [Collections.Generic.List[object]]::new()
foreach ($entry in $retained) {
  [void]$copyPlan.Add([pscustomobject]@{path=$entry.source;sha256=$sourceSnapshot[$entry.source];
    baselineSha256=$entry.baselineSourceSha256;category='verified Lean source'})
}
foreach ($relative in $buildInputs) {
  $before = @($manifest.buildInputDestinationBaselines | Where-Object { $_.path -ceq $relative })
  if ($before.Count -ne 1) { throw ('Missing reviewed tool destination baseline: ' + $relative) }
  [void]$copyPlan.Add([pscustomobject]@{path=$relative;sha256=$supportSnapshot[$relative];
    baselineSha256=$before[0].sha256;category='verification input'})
}
foreach ($entry in $supplemental) {
  [void]$copyPlan.Add([pscustomobject]@{path=$entry.path;sha256=$supportSnapshot[$entry.path];
    baselineSha256=$entry.destinationSha256BeforePlan;category='approved supplemental file'})
}
foreach ($entry in $copyPlan) {
  $path = Get-SafeChildPath $destination $entry.path
  if (Test-Path -LiteralPath $path) {
    $actual = Get-Sha256 $path
    if ($actual -ne $entry.sha256 -and $actual -ne $entry.baselineSha256) {
      throw ('Desktop file has an unreviewed change; it will not be overwritten: ' + $entry.path)
    }
  }
}

$oldEvidence = @('verification/main-completion-verified.json',
  'verification/main-closure-fresh-build.log', 'verification/main-completion-fresh-audit.log',
  'verification/main-completion-axiom-validation.log')
$archiveOldEvidence = $false
$activeCertificate = Get-SafeChildPath $destination $oldEvidence[0]
if (Test-Path -LiteralPath $activeCertificate) {
  $oldCertificate = Read-Json $activeCertificate
  if ($oldCertificate.modulesVerified -eq 543) {
    Assert-Sha256 $activeCertificate $manifest.baselineCertificateSha256
    $archiveOldEvidence = $true
  } elseif ($oldCertificate.modulesVerified -eq 531 -and $oldCertificate.status -eq 'verified') {
    $certified = @{}
    foreach ($entry in @($oldCertificate.artifacts)) { $certified[$entry.source] = $entry.sourceSha256 }
    if ($certified.Count -ne 531) { throw 'The existing Desktop certificate has unexpected source coverage.' }
    foreach ($entry in $retained) {
      if ($certified[$entry.source] -ne $sourceSnapshot[$entry.source]) {
        throw 'A different cleaned Desktop project is already certified; do not replace it with this staging project.'
      }
    }
    foreach ($entry in @($oldCertificate.tools)) {
      if (-not $supportSnapshot.ContainsKey($entry.path) -or $supportSnapshot[$entry.path] -ne $entry.sha256) {
        throw 'The existing cleaned Desktop certificate binds different verification inputs.'
      }
    }
  } else { throw 'An unrecognized active Desktop certificate requires manual review before installation.' }
}
$runStamp = [DateTime]::UtcNow.ToString('yyyyMMddTHHmmssfffZ')
$receiptRelative = 'development/cleanup-install-receipts/' + $runStamp + '.json'
$receiptPath = Get-SafeChildPath $destination $receiptRelative
if (Test-Path -LiteralPath $receiptPath) { throw 'The new install receipt path already exists.' }
$evidencePlan = [Collections.Generic.List[object]]::new()
if ($archiveOldEvidence) {
  foreach ($relative in $oldEvidence) {
    $from = Get-SafeChildPath $destination $relative
    if (Test-Path -LiteralPath $from) {
      $archive = $archiveRelative + '/pre-install-evidence/' + $runStamp + '/' + $relative
      $to = Get-SafeChildPath $destination $archive
      if (Test-Path -LiteralPath $to) { throw ('The new evidence archive path already exists: ' + $to) }
      [void]$evidencePlan.Add([pscustomobject]@{from=$relative;to=$archive;sha256=(Get-Sha256 $from)})
    }
  }
}
Write-Output ('Validated strict staging checkpoint ' + $checkpoint.runId + ': 531 source/object/dependency records.')
Write-Output ('Plan: copy exactly 531 Lean sources, 8 verification inputs, and ' + $supplemental.Count + ' approved supplemental files; archive exactly 12 retired source paths.')
if (-not $PSCmdlet.ShouldProcess($destination, 'Install reviewed cleaned sources and preserve retired sources in development/retired-before-cleanup')) {
  return
}

$receiptPath = New-SafeParent $destination $receiptRelative
$moves = [Collections.Generic.List[object]]::new()
$copies = [Collections.Generic.List[object]]::new()
$receipt = [ordered]@{status='installing';startedUtc=[DateTime]::UtcNow.ToString('o');
  stage=$stage;destination=$destination;reviewedManifestSha256=$manifestHash;
  stagingCheckpointSha256=$checkpointHash;stagingCheckpointRunId=$checkpoint.runId;
  stagingCheckpointReused=$checkpoint.reused;buildInputsSha256=$buildInputsHash;
  retiredSourceCount=12;retainedSourceCount=531;copiedCacheObjects=0;
  oldFinalStagingCertificateCopied=$false;freshDesktopVerificationRequired=$true;
  moves=$moves;copies=$copies}
try {
  # Retire the old active certificate before changing any certified source.
  foreach ($entry in $evidencePlan) {
    $from = Get-SafeChildPath $destination $entry.from
    Assert-Sha256 $from $entry.sha256
    $to = New-SafeParent $destination $entry.to
    Move-Item -LiteralPath $from -Destination $to
    Assert-Sha256 $to $entry.sha256
    [void]$moves.Add($entry)
  }
  foreach ($entry in $retired) {
    $from = Get-SafeChildPath $destination $entry.source
    $archive = $archiveRelative + '/' + $entry.source
    if (Test-Path -LiteralPath $from) {
      Assert-Sha256 $from $entry.baselineSourceSha256
      $to = New-SafeParent $destination $archive
      if (Test-Path -LiteralPath $to) { Assert-Sha256 $to $entry.baselineSourceSha256 }
      Move-Item -LiteralPath $from -Destination $to -Force
      Assert-Sha256 $to $entry.baselineSourceSha256
      [void]$moves.Add([pscustomobject]@{from=$entry.source;to=$archive;sha256=$entry.baselineSourceSha256})
    }
  }
  foreach ($entry in $copyPlan) {
    $from = Get-SafeChildPath $stage $entry.path
    Assert-Sha256 $from $entry.sha256
    $to = New-SafeParent $destination $entry.path
    if (Test-Path -LiteralPath $to) {
      $actual = Get-Sha256 $to
      if ($actual -ne $entry.sha256 -and $actual -ne $entry.baselineSha256) {
        throw ('Desktop file changed after preflight: ' + $entry.path)
      }
    }
    Copy-Item -LiteralPath $from -Destination $to -Force
    Assert-Sha256 $to $entry.sha256
    [void]$copies.Add([pscustomobject]@{path=$entry.path;sha256=$entry.sha256;category=$entry.category})
  }
  Assert-Sha256 $manifestPath $manifestHash
  Assert-Sha256 $checkpointPath $checkpointHash
  Assert-Sha256 $powerShellPath $powerShellHash
  foreach ($relative in $sourceSnapshot.Keys) {
    Assert-Sha256 (Get-SafeChildPath $stage $relative) $sourceSnapshot[$relative]
  }
  foreach ($relative in $supportSnapshot.Keys) {
    Assert-Sha256 (Get-SafeChildPath $stage $relative) $supportSnapshot[$relative]
  }
  $installed = @(Get-ActiveLeanPaths $destination)
  if ($installed.Count -ne 531 -or @($installed | Where-Object { -not $sourceSnapshot.ContainsKey($_) }).Count) {
    throw 'The installed active Lean sources are not exactly the reviewed 531-source closure.'
  }
  foreach ($entry in $copyPlan) {
    Assert-Sha256 (Get-SafeChildPath $destination $entry.path) $entry.sha256
  }
  $receipt.status = 'installed_awaiting_fresh_desktop_verification'
  $receipt.finishedUtc = [DateTime]::UtcNow.ToString('o')
  [IO.File]::WriteAllText($receiptPath, ($receipt | ConvertTo-Json -Depth 10) + "`n", $utf8)
  Write-Output ('Installed exactly 531 active Lean sources. Receipt: ' + $receiptPath)
  Write-Output 'No compiler or Git action was run. The root task must now run the fresh Desktop CheckMainClosure with no checkpoint reuse.'
} catch {
  $receipt.status = 'failed_partial_install_preserved_for_review'
  $receipt.error = $_.Exception.Message
  $receipt.finishedUtc = [DateTime]::UtcNow.ToString('o')
  [IO.File]::WriteAllText($receiptPath, ($receipt | ConvertTo-Json -Depth 10) + "`n", $utf8)
  throw
}
