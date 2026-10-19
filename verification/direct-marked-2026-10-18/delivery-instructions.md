# Final delivery checks

The files in this directory prepare final delivery without changing either
repository. `mirror_project.py` defaults to a read-only plan. Only its explicit
`--apply` mode writes into the existing project; it never deletes files or runs
a Git mutation. The Sites helper continues to own Site Git operations.

After the final Lean freeze, run the existing full fresh closure and its audits.
Update the Site certificate, proof index, annotations, paper, source archive,
current QA receipts and reviewed PDF. Package and publish privately with the
Sites helper. Supply that helper's exact complete commit to these checks.

Use the bundled Python executable with `mirror_project.py --site-commit SHA`.
Add `--required-module MODULE` for each final new public Lean module. Add one
`--extra-evidence relative/path.json` (or `.md`/`.log`/`.ps1`/`.py`/`.lean`) for
each final new Lean manifest or audit to archive. These are explicit files under
this review, never a recursive directory copy. Inspect the printed read-only
plan, then repeat the same arguments with `--apply`.

Before applying, all guards must pass: a new full fresh certificate; its dynamic
module count; every source, object and log hash; exactly the original eight
verification tools; unchanged main theorem source; the frozen author and
canonical TeX hashes; reversible annotations; current rendered-paper and ZIP
identity; the new reviewed 32-page PDF in both existing locations; a clean Site
checkout at the packaged commit; and exact committed bytes for each Site file.
The previous certificate is explicitly refused.

Only Git-tracked regular Site files are copied to the existing `website`
directory. Runtime folders, links, junctions, repository internals and untracked
files are refused. Existing project-only website files are reported and kept.
The small fixed evidence list and explicit extras are copied into
`verification/direct-marked-2026-10-18`. Credentials, rendered pages, large
temporary builds and source mirrors are not included.

Root must add the scoped archive ignore exception and `-text` attribute, then
stage only owned changes. Run `final_repository_check.py --site-commit SHA`
against the staged index before committing. Repeat with `--head` after the
commit. Both checks compare every certified Lean source and all eight tools,
the certificate and its logs, the author TeX/PDF, and every Site blob with the
corresponding project blob. No module count is hard-coded. The check does not
allow the review archive to be omitted: every manifest-listed review file and
the manifest itself must also be present with the exact bytes in the selected
Git view. All read-only Git calls disable optional locks and index refreshes.
The check does not
assert that a local component theorem proves a stronger direct marked-graph
statement; the current Site scope audit remains part of delivery evidence.

These scripts have only been syntax checked while artifacts are still being
updated. Final integrity checks and production copies are reserved for root.
