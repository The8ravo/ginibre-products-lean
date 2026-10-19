# Author-update delivery interfaces

These utilities only compare files, hashes, saved receipts and Git blobs. They
do not run Lean, rebuild objects, inspect caches, execute an axiom checker, or
run tests. The user declined repeat verification after cancelling a repeat run
at 131/578. That incomplete run remains cancellation evidence, never a fresh
proof certificate. The exact previous 580-module certificate and its bound logs
remain historical verification; current 578-module source continuity is static.

`mirror_project.py --site-commit FULL_SHA` is a read-only plan. Run it after the
Sites helper has packaged the final private Site commit, with the helper's exact
full SHA. Inspect the plan, then repeat with `--apply`. Add individual final
review files using repeatable `--extra-evidence relative/path` arguments. No
recursive evidence directory copy occurs.

The static guard requires `source-continuity.json` and an identical Site copy at
`qa/author-source-continuity.json`. Its policy is
`previous-verification-retained-author-declined-rerun`. It records the previous
580-module verification, current 578 sources, unchanged 539-module main proof
source closure, only two manifest-bound audit edits and two unused source
deletions. The saved `cancelled-checkpoint.json` and `fresh-console.log` hashes
must match its incomplete 131/578 cancellation record. All eight existing
verification tools must remain unchanged. No current object hash is required.

The website verification state must be `previously-verified`, with
`sourceClosureFreshlyBuilt: false`, historical `modulesVerified: 580` and
`currentSourceModules: 578`. Its certificate and build-log downloads must be the
exact previous records. Current paper, reversible annotations, author TeX,
source ZIP, reviewed 32-page PDF and all nine vector figures must match their
current receipts. The author's small accepted PDF overfull line is preserved;
this utility does not require a new zero-warning claim or alter the source.

The mirror copies only final Git-tracked regular Site files to `ROOT/website`.
It removes exactly the two obsolete `dist/sources` copies named by the pruning
manifest, and only if their bytes have the historical allowlisted hashes. Both
absolute paths and all ancestors are checked before writes; links, junctions
and directories are refused. All other ROOT-only website files remain. There
is no recursive deletion and no Git mutation. Read-only Git calls disable
optional locks.

The small explicit evidence archive is placed at
`verification/author-update-2026-10-18`. Root must install its scoped ignore
exception and `-text` attribute before staging. After mirror application, stage
only owned changes, including the two source deletions and two website-copy
deletions. Run `final_repository_check.py --site-commit FULL_SHA` against the
index, then repeat with `--head` after committing. It compares all current
source bytes, original tools, historical records, current author artifacts,
every final Site blob, and every mirror-manifest-listed evidence file. Both
deleted modules and copies must be absent from the selected Git view.

No production copy or Git mutation is performed by preparing these utilities.
Final execution belongs to root after the updated private Site is packaged.
