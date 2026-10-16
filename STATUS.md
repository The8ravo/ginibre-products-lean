# Formalization complete

Theorem 1.1 and its literal finite-supremum formulation are proved:

- `GinibreProducts.mainTheorem : MainTheoremStatement`.
- `GinibreProducts.mainSupremum : MainSupremumStatement`.

Both are closed theorems about the actual real-Gaussian matrix expectations.
They cover every positive factor sequence K_N=o(N), every fixed positive
number of traces, and the full compact positive power window with the exact
matched integer powers. No reconstruction-count or asymptotic premise remains.

The final fresh build in this Desktop folder passed all 543 required modules.
Both closed-target axiom checks passed, using only `propext`, `Classical.choice`,
and `Quot.sound`. There are no admissions, added mathematical axioms, or
native-evaluation trust extensions in the main proofs.

The final certificate is `verification/main-completion-verified.json`.
It records all 543 source/object hashes and seven verification-input hashes.
The fresh build kept every proof source and verification input unchanged.
The mathlib tracked tree was clean before and after the build.
The audit also prints the actual Gaussian integral and full uniform quantifiers.

Reproduce the verification with:

```powershell
$projectPowerShell = Join-Path $env:USERPROFILE '.cache\codex-runtimes\codex-primary-runtime\dependencies\native\powershell\pwsh.exe'
& $projectPowerShell -NoProfile -File .\verification\CheckMainClosure.ps1
```

Lean is pinned to 4.32.1 (`f054605aea4b840552cca2e725580bffd1e1b704`), and
mathlib to `520045ab14e26149ee970e2e617ca04b09bde5d6`.
The manuscript and formalization plan are unchanged; their SHA256 hashes were
checked against the installation record after the final build.

All project code is saved in the requested Desktop folder. The root project
contains the verified proof closure. The `development` folder retains extra
historical drafts and checks; those exploratory files are outside the root
build. Historical receipts describe their own checkpoint dates.
Final verification completed UTC: 10/15/2026 14:16:26

