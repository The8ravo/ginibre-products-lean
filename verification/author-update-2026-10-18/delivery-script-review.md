# Author-update delivery script review

Result: no remaining blocking finding in the static code review of the three exact script versions below. Two Git-view omissions were identified and corrected before this review was finalized.

| Script | SHA-256 |
| --- | --- |
| `delivery_guard.py` | `1e2b3990c2e40a66e4247f2c7fe3069d7ad65b9b07af9b2494b3debb62eb4c73` |
| `mirror_project.py` | `02a9c344fd2a690fff438578b502e56106056a91e88796765f81b4ed44540028` |
| `final_repository_check.py` | `391b5b304308f726ee789445a15f20002efc60d15f0ff152f3aea0ee7cc7906b` |

The review used source/manifest reading and Python AST parsing only. No delivery entrypoint was imported or executed. No Lean, compiler, axiom checker, test, object/cache check, Git command, production copy, deletion, or production modification was performed by this reviewer. This is a code review, not an execution-success receipt. `prepare_delivery_utilities.py` is a staging generator and is outside the reviewed entrypoints.

## Corrected findings

1. The earlier final check compared ROOT vector figures only in the working tree. It now maps all committed Site `dist/figures/` and `scripts/figure_sources/` assets to ROOT `figures/` and `figures/source/`, compares their working bytes, and includes each in regular-file mode and index/HEAD blob comparisons. This closes the stale or unstaged author figure gap, including `chain-decoration.pdf`.
2. The earlier final check required the expected sources but allowed an additional staged source absent from the working tree. It now requires the selected index/HEAD inventory under `GinibreProducts/`, `Audit/`, and top-level `.lean` files to equal the exact 578-source set.

## Reviewed safeguards

- The fixed previous certificate SHA is `3435310ac6eea3e5ed87ab1a9b3c60d418db8d4e9d45c33fa0ff1a3aaa4c1b3e`, with previous source commit `55b5e674d74559e944772841db882e3443129f85` and checked time `2026-10-19T01:58:51.9130578Z`. Historical certificate/log bytes are required to match their historical commit; the old certificate is never rewritten to describe the current source set.
- All eight tool constants exactly match the saved previous certificate. Current mathematical source bytes must remain unchanged; only the two manifest-bound audit import/print deletions and two removed modules are allowed. The 539-module main source closure and its module list are bound to the continuity receipt.
- Current receipts must state the retained-previous-verification policy, current 578 sources, no fresh current source closure, no completed full rerun, and repeat-run cancellation. Named downloads are `previous-verification.json` and `previous-verification-build.log`.
- Cancellation evidence is hash-bound to the continuity receipt. The inspected snapshot explicitly contains `complete: false`, `completed: 131`, `modules: 578`, and 131 unique accepted entries; the inspected console tail ends at completion 131/578. These remain interrupted-run evidence.
- The only mirror deletion targets are `website/dist/sources/GinibreProducts/Ribbon/MarkedLeadingStratum.lean` (old SHA `8c4e6c5836a9dba8d3a8a46bee9735f4830899890a36ef3a6772d9670316d34c`) and `website/dist/sources/GinibreProducts/Ribbon/MarkedVertexClassInvariants.lean` (old SHA `0b68888d9f23d08b966529394a9dd283312d2cebebc1c1e654b1533c956387fd`). These constants exactly match the pruning manifest. Existing files must have their old bytes before removal; the final selected Git view must also omit both original sources and both website copies.
- Copy destinations use canonical relative paths, containment checks, and symlink/junction checks across absolute ancestors. Existing directories are refused as file targets. Site and selected ROOT Git entries must be regular files; Git calls disable optional locks and batch blob parsing uses explicit byte lengths.
- Source ZIP members are compared against the declared and derived input/asset closure, each member hash and current figure bytes. No ZIP extraction occurs. Annotation removal must recover the canonical manuscript exactly; embedding its figure fallback must recover the exact author source. The reviewed 32-page PDF and nine vector PDFs are hash-bound.
- The applied mirror manifest is written after copying and final Site checks. The final repository check binds the manifest, all listed archived evidence, current author artifacts, historical records, all Site blobs, and required source/figure files to the selected index/HEAD. All 19 required evidence files were present during this review.

Include this file as explicit extra evidence when applying the final mirror. Any subsequent change to the three scripts changes the reviewed version and should be assessed before using this report as evidence for that version.
