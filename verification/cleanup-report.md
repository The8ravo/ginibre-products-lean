# Cleanup and production install review

The cleanup keeps the complete proof of the original main theorem and supremum theorem. The verified pre-cleanup state is preserved by the private `verified-before-cleanup` Git tag and `verification/verified-before-cleanup.json`.

| Source set | Modules |
| --- | ---: |
| Verified production baseline | 543 |
| Main theorem dependencies | 528 |
| Clean `Audit` closure, including the library and audit roots | 531 |
| Optional baseline modules moved to the development archive | 12 |
| Staging sources inspected | 611 |
| Staging sources excluded from this install | 80 |

The umbrella import list now selects `GinibreProducts.Main.Theorem`. The completion audit retains the two exact closed target declarations. The removed import paths are optional examples, one-factor/Wishart material, tests, and superseded broad audit roots; none is a dependency of either main theorem.

The 529 diagnostics in the baseline build log were handled with declaration-local section-variable omissions, explicit names for unused binders, smaller simplification lists, and removal of no-op or unnecessary tactics. Three unreferenced private helpers (`invariant_pow`, `pairedStart_eq`, `rawLevel_flag`) and one unused `LD` notation were removed. Compiler-discovered parameter cascades were repaired at their actual callers. No mathematical obligation, required reconstruction inverse, owned mark, upper terminal occurrence, main target type, or substantive proof assumption was replaced by an input hypothesis. Lints remain enabled.

## Exact source retirement

`cleanup-removals.json` lists all 531 retained source paths and the twelve retired baseline paths, with their pre-cleanup hashes. The retired sources are preserved at `development/retired-before-cleanup/<original source path>`:

- `Audit.Axioms`, `Audit.Imports`
- `GinibreProducts.Main.OneFactor`, `GinibreProducts.Model.Wishart`
- `GinibreProducts.Pairings.WickEquiv`
- `GinibreProducts.Probability.CoordinateConstraints`, `GinibreProducts.Probability.Integrability`
- `GinibreProducts.Ribbon.FlagExamples`, `GinibreProducts.Ribbon.Reconstruction`
- `GinibreProducts.Tests.Matchings`, `GinibreProducts.Tests.WickMatchings`, `GinibreProducts.Tests.WishartMoment`

Staging contains additional historical prototypes. The installer never sweeps the staging tree or copies every `.lean` file.

## Completed Desktop verification

The reviewed installation completed on 2026-10-16 UTC. Exactly 531 active Lean
sources, eight checking inputs and forty-nine supporting files were installed;
the twelve retired sources and the earlier evidence were archived locally.
The subsequent Desktop `CheckMainClosure.ps1` run finished successfully at
2026-10-16T04:47:15Z: 531 of 531 modules freshly compiled, zero reused modules,
zero errors and zero warnings. Both exact closed main targets use only
`propext`, `Classical.choice` and `Quot.sound`.
The current certificate is `main-completion-verified.json`, SHA256
`73B30EEF5AACABFEDC02C5916048CF44939E180BC52E6CB5818F604952EFED0A`.
A thirty-sample Desktop resource check observed twelve actual Lean processes;
its minimum sampled available memory was 8.152 GiB. This is a local concurrency
measurement, not a controlled speed comparison with the old four-process run.

## Install gate and verification

`InstallCleanProject.ps1` completed after its read-only preflight. It requires a completed, strict 531-module staging checkpoint. Every accepted source, object and dependency hash is checked, along with the current eight verification inputs and the exact PowerShell executable fingerprint. Validated staging cache reuse is allowed. The old 543-module final certificate is historical evidence, not the staging install gate.

The scheduler permits up to twelve Lean processes with two threads each, subject to its memory admission guard. Admission preserves a mature threshold of 6 GiB, comprising 4 GiB headroom and 2 GiB for an incoming process, plus 1 GiB per already warming process. It collects warning diagnostics across the dependency graph, while strict completion still requires zero warnings. The reviewed development checkpoint migrations preserve only validated candidates under unchanged checking rules; they supply no final proof certificate. The curated benchmark and resource evidence documents the process cap and the retained two-thread setting.

Checkpoint publication remains an atomic replacement. Transient Windows permission locks are retried up to fifty attempts, with 0.1-second pauses between attempts; persistent locks and unrelated errors still fail the build. There is no target deletion or non-atomic fallback. The checkpoint-write migration and its independent review document this file-publication change without relaxing proof, hash, or warning checks.

Before any mutation, the installer validates all source and destination paths with `GetFullPath` boundaries, rejects reparse points, checks destination files against the reviewed baseline or the intended installed bytes, and validates the full copy/archive plan. It copies the explicit Lean closure, eight verification inputs, and forty-nine approved supplemental files. It copies no cache objects and performs no recursive deletion or Git action. Runtime source and supporting-file snapshots are checked again after copying. An ignored receipt records exact copied and moved hashes.

The supplemental allowlist includes applied residual batches 03 through 12, Ribbon batches 08 through 11, the concurrency, memory, process-cap, and checkpoint-write migration helpers and independent reviews, and the curated thread benchmark, performance review, and resource samples. The original tool snapshots and historical checkpoints are excluded. Migration and benchmark helpers are retained as provenance and are never executed by the installer. Later batch manifests require exact reviewed entries in both the installer and manifest; no directory sweep selects them. The ignore exceptions retain these curated files, including applied Ribbon manifests, without expanding the install allowlist.

The manifest lists its own path, the installer, and this report without embedding their final source hashes. The installer snapshots their actual hashes at runtime and records the reviewed manifest hash in its receipt, preserving the existing self-reference handling.

The old active Desktop 543-module certificate and its logs are preserved under the ignored development archive. Old staging final certificates and build/audit logs are not installed. After installation, root ran the fresh Desktop `verification/CheckMainClosure.ps1` without checkpoint reuse. That successful run produced the current Desktop proof certificate; `STATUS.md` records the completed delivery. TeX, the formalization plan, and website work are separate.

For a preflight-only review after the staging gate is complete:

```powershell
& .\verification\InstallCleanProject.ps1 -WhatIf
```

The same command without `-WhatIf` applies the reviewed file plan. If the staging build used a different PowerShell executable, pass its exact path with `-BuildPowerShell`. The installer itself never launches a compiler or a shell helper.
