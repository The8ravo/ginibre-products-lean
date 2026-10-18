param(
  [switch]$FreshBuildSucceeded,
  [string]$ProjectRoot = 'C:\Users\Guangyi Zou\Desktop\product RMT'
)

$ErrorActionPreference = 'Stop'
if (-not $FreshBuildSucceeded) {
  throw 'Run this inspector only after the full fresh project build succeeds; then pass -FreshBuildSucceeded.'
}

$markedInspectorRoot = [System.IO.Path]::GetFullPath($PSScriptRoot)
$markedReviewRoot = [System.IO.Path]::GetDirectoryName($markedInspectorRoot)
$markedProjectRoot = (Resolve-Path -LiteralPath $ProjectRoot).Path
$markedProjectLib = Join-Path $markedProjectRoot '.lake\build\lib\lean'
$markedHelperBuild = Join-Path $markedInspectorRoot 'helper-build'
$markedVerification = Join-Path $markedReviewRoot 'verification'
$markedLean = 'C:\Users\Guangyi Zou\.elan\toolchains\leanprover--lean4---v4.32.1\bin\lean.exe'
$markedLog = Join-Path $markedVerification 'marked-main-kernel-paths.log'
$markedReportPath = Join-Path $markedVerification 'marked-main-kernel-paths.json'
$markedStartedUtc = [DateTime]::UtcNow.ToString('o')

# Hash only read-only project inputs. No source or library is copied or built.
$markedProjectInputs = @(
  '.lake/build/lib/lean/GinibreProducts.olean',
  '.lake/build/lib/lean/GinibreProducts/Main/Theorem.olean',
  '.lake/build/lib/lean/GinibreProducts/Main/ActualPositiveCounts.olean',
  '.lake/build/lib/lean/GinibreProducts/Ribbon/MarkedReductionPushforward.olean',
  '.lake/build/lib/lean/GinibreProducts/Ribbon/MarkedClassProjection.olean',
  '.lake/build/lib/lean/GinibreProducts/Ribbon/TraceRetainedMarkedNaturality.olean',
  'GinibreProducts/Main/Theorem.lean',
  'GinibreProducts/Main/ActualPositiveCounts.lean',
  'GinibreProducts/Ribbon/MarkedReductionPushforward.lean',
  'GinibreProducts/Ribbon/MarkedClassProjection.lean',
  'GinibreProducts/Ribbon/MarkedSuppressionNaturality.lean',
  'GinibreProducts/Ribbon/TraceRetainedMarkedNaturality.lean'
)
$markedBeforeHashes = @{}
foreach ($markedRelative in $markedProjectInputs) {
  $markedAbsolute = Join-Path $markedProjectRoot $markedRelative
  if (-not (Test-Path -LiteralPath $markedAbsolute -PathType Leaf)) {
    throw ('Required completed-build input is missing: ' + $markedAbsolute)
  }
  $markedBeforeHashes[$markedRelative] = (Get-FileHash -LiteralPath $markedAbsolute -Algorithm SHA256).Hash
}

New-Item -ItemType Directory -Path $markedHelperBuild -Force | Out-Null
New-Item -ItemType Directory -Path $markedVerification -Force | Out-Null
$markedOldLeanPath = $env:LEAN_PATH
try {
  # The helper is compiled only under this review, with the standard toolchain.
  $env:LEAN_PATH = $markedHelperBuild
  $markedHelperOutput = @(& $markedLean -j 2 -R $markedInspectorRoot `
    -o (Join-Path $markedHelperBuild 'KernelDependencyPaths.olean') `
    (Join-Path $markedInspectorRoot 'KernelDependencyPaths.lean') 2>&1 | ForEach-Object { $_.ToString() })
  $markedHelperExit = $LASTEXITCODE
  if ($markedHelperExit -ne 0) {
    $markedHelperOutput | Set-Content -LiteralPath $markedLog -Encoding utf8
    throw ('The review-only helper failed with exit code ' + $markedHelperExit)
  }

  # Project libraries come only from the completed project build, never staging.
  $markedLibraries = @($markedProjectLib, $markedHelperBuild)
  $markedLibraries += Get-ChildItem -LiteralPath (Join-Path $markedProjectRoot '.lake\packages') -Directory |
    ForEach-Object { Join-Path $_.FullName '.lake\build\lib\lean' }
  $env:LEAN_PATH = $markedLibraries -join ';'
  $markedOutput = @(& $markedLean -j 2 -R $markedInspectorRoot `
    (Join-Path $markedInspectorRoot 'InspectMarkedKernelPaths.lean') 2>&1 | ForEach-Object { $_.ToString() })
  $markedInspectorExit = $LASTEXITCODE
} finally {
  $env:LEAN_PATH = $markedOldLeanPath
}

@(
  'Read-only Main proof-expression dependency inspection',
  ('Project root: ' + $markedProjectRoot),
  ('Started UTC: ' + $markedStartedUtc),
  ('Inspector exit code: ' + $markedInspectorExit)
) + $markedOutput | Set-Content -LiteralPath $markedLog -Encoding utf8

$markedPayloadLine = $markedOutput | Where-Object { $_.StartsWith('MARKED_KERNEL_PATHS_JSON:') } | Select-Object -Last 1
if (-not $markedPayloadLine) {
  throw ('The inspector returned no path report. Inspect ' + $markedLog)
}
$markedReport = $markedPayloadLine.Substring('MARKED_KERNEL_PATHS_JSON:'.Length) | ConvertFrom-Json
$markedStable = $true
$markedInputRows = foreach ($markedRelative in $markedProjectInputs) {
  $markedAbsolute = Join-Path $markedProjectRoot $markedRelative
  $markedAfter = (Get-FileHash -LiteralPath $markedAbsolute -Algorithm SHA256).Hash
  $markedSame = $markedAfter -eq $markedBeforeHashes[$markedRelative]
  $markedStable = $markedStable -and $markedSame
  [pscustomobject]@{
    path = $markedRelative
    sha256 = $markedBeforeHashes[$markedRelative]
    unchangedDuringInspection = $markedSame
  }
}
$markedInspectorSources = foreach ($markedFile in @('KernelDependencyPaths.lean', 'InspectMarkedKernelPaths.lean', 'RunMarkedKernelPaths.ps1')) {
  [pscustomobject]@{
    path = $markedFile
    sha256 = (Get-FileHash -LiteralPath (Join-Path $markedInspectorRoot $markedFile) -Algorithm SHA256).Hash
  }
}
$markedReport | Add-Member -NotePropertyName run -NotePropertyValue ([pscustomobject]@{
  startedUtc = $markedStartedUtc
  finishedUtc = [DateTime]::UtcNow.ToString('o')
  projectRoot = $markedProjectRoot
  compiler = 'leanprover/lean4:v4.32.1'
  inspectorExitCode = $markedInspectorExit
  projectInputsUnchanged = $markedStable
  librarySearchPaths = $markedLibraries
  inspectedProjectInputs = @($markedInputRows)
  inspectorSources = @($markedInspectorSources)
})
if (-not $markedStable) { $markedReport.status = 'invalid-project-input-changed-during-inspection' }
$markedReport | ConvertTo-Json -Depth 30 | Set-Content -LiteralPath $markedReportPath -Encoding utf8
if ($markedInspectorExit -ne 0 -or -not $markedStable -or -not $markedReport.allRequiredValueProofPathsFound) {
  throw ('A required expression dependency was absent or a project input changed. Inspect ' + $markedReportPath)
}
Write-Output ('Passed: ' + $markedReport.roots.Count + ' main theorem roots, ' +
  $markedReport.requiredTargetsPerRoot + ' actual proof-expression targets each. Report: ' + $markedReportPath)
