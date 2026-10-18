# Current marked-vertex revision delivery

Read-only inventory taken on 2026-10-18. ROOT is on `main`, with origin
`https://github.com/The8ravo/ginibre-products-lean.git`. No Git mutations were
performed when preparing this checklist.

## Gates before mirroring

1. Finish the fresh 546-module closure with zero reuse and no warnings; validate
   the 48-target marked-vertex audit independently of the two main targets.
2. Regenerate proof data from that fresh certificate. Restore the two verification
   downloads automatically through the ordinary generator, without copying an old
   certificate. Update current source/PDF/QA summaries before Site packaging.
3. Let the native Sites helper commit and package the complete clean Site. Use its
   exact full commit SHA and archive for private deployment; preserve the current
   owner-only audience. Do not run manual Git mutations in the Sites checkout.
4. Run `mirror_project.py --site-commit <full-Sites-SHA>` first as a read-only
   plan. It checks the Site is clean and all tracked working bytes equal committed
   bytes. Then run the same command with `--apply` using elevated access to ROOT.
   The script copies tracked Site files and selected scoped evidence, and deletes
   nothing. Any ROOT-only website paths are listed for explicit review.

The desktop TeX and website TeX intentionally have different bytes. The desktop
source contains embedded TikZ; the website download contains reversible Lean
annotations and loads the fallback externally. The mirror gate checks each form
against its own reviewed source, verifies annotation removal recovers canonical
TeX exactly, and verifies expanding canonical TikZ gives desktop TeX exactly.
Only the PDF files must be byte-identical between ROOT and SITE.

The initial inventories contain 756 ROOT website files and 759 currently tracked
Site files, with no ROOT-only website paths. During the pending Lean build, the
two Site verification downloads are temporarily absent; they must be restored by
the verified proof-data generator before the packaging gate above.

## Scoped repository rules

The existing `/verification/*` ignore rule excludes new evidence directories.
Add these two scoped unignore rules to ROOT `.gitignore`:

```gitignore
!/verification/marked-vertex-revision-2026-10-17/
!/verification/marked-vertex-revision-2026-10-17/**
```

Preserve the archive's exact reviewed bytes with this ROOT `.gitattributes` rule:

```gitattributes
verification/marked-vertex-revision-2026-10-17/** -text
```

`Audit/MarkedVertices.lean` is outside the ignored verification directory and
needs no new ignore exception. If the fresh 48-target audit log and validation
log are stored inside the revision archive, the two rules above include them;
there is no reason to unignore all module logs or the build checkpoint.

## Explicit owned paths to stage after verification

- `product RMT.tex`, `product RMT.pdf`.
- `Audit.lean`, `Audit/MarkedVertices.lean`.
- `GinibreProducts/Main/ActualPositiveCounts.lean`.
- The eleven new `GinibreProducts/Ribbon/*.lean` files listed by
  `marked-vertices/installed-lean.json` (do not stage unrelated untracked files).
- Figure assets `wick-gluing`, `reduction`, `marked-reduced` (`.pdf`, `.svg`) and
  their changed `figures/source` TikZ, captions, manifest, and embedded fallback.
- The fresh three main verification logs and `main-completion-verified.json`,
  the scoped revision archive, README/STATUS, and the scoped repository rules.
- The `website/` tracked-file mirror, after checking its manifest and Site SHA.

Do not stage `.lake`, partial build/checkpoint files, source credentials,
deployment tarballs, screenshots, temporary audits, or large kernel dumps.
All eight verifier tools are frozen and should remain unchanged.

## Final repository checks

1. Inspect the staged path list and whitespace check with CRLF accepted.
2. Run `verify_git_bytes.py ROOT --index --changes`; every staged blob must equal
   the corresponding final working file. The helper is at
   `reviews/ginibre-illustrated-revision/verify_git_bytes.py`.
3. Verify the installed final TeX/PDF, source mappings, fresh certificate, and
   audit source hashes agree with the current QA summaries.
4. Commit the explicit owned paths and push `origin main` through the authorized
   Git CLI. Check local HEAD equals the remote main SHA and working status is
   clean. Record the Site commit/deployment URL and private Git commit in the
   delivery receipt outside the packaged Site.

The mirror tool itself does not mutate either Git repository or delete files.
