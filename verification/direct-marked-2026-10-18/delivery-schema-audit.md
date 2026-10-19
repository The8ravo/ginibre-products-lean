# Delivery schema audit

Read-only audit of ROOT `C:/Users/Guangyi Zou/Desktop/product RMT` and SITE `sites/ginibre-products`. The only file written by this audit is this report. Values below are a snapshot and must be recomputed after the final Lean closure and annotation generation.

## Verification certificate

`ROOT/verification/main-completion-verified.json` currently has 546 artifacts and these top-level fields: `status`, `checkedUtc`, `mainTheoremProved`, `mainSupremumProved`, `sourceClosureFreshlyBuilt`, `compilerExitCode`, `auditedClosedTargets`, `modulesVerified`, `buildLog`, `buildLogSha256`, `auditLog`, `auditLogSha256`, `permittedAxioms`, `mathlibRevision`, `mathlibTrackedTreeClean`, `artifacts`, `tools`.

There is **no `buildLogs` field**. The two log pairs are singular:

- `buildLog` = `verification/main-closure-fresh-build.log`; hash field `buildLogSha256`.
- `auditLog` = `verification/main-completion-fresh-audit.log`; hash field `auditLogSha256`.

Each artifact has exactly `module`, `source`, `sourceSha256`, `object`, `objectSha256`. Each tool has `path`, `sha256`. All eight required tool paths are:

1. `CheckProject.ps1`
2. `CheckLean.ps1`
3. `lean-toolchain`
4. `lakefile.toml`
5. `lake-manifest.json`
6. `verification/VerifyAxiomAudit.ps1`
7. `verification/CheckMainClosure.ps1`
8. `verification/BuildLean.py`

Delivery validation should require the exact tool set, count 8, no duplicate tool paths, and raw-byte SHA256 equality for every tool. Do not truncate to seven tools or infer the set from whichever paths happen to be supplied.

Require `status == "verified"`, compiler exit code 0, all three proof/fresh-build booleans true, `auditedClosedTargets == 2`, the exact allowed axiom set `{propext, Classical.choice, Quot.sound}`, pinned mathlib revision `520045ab14e26149ee970e2e617ca04b09bde5d6`, and `mathlibTrackedTreeClean == true`. The actual Audit import closure, artifact module set, artifact count, and `modulesVerified` must agree, with no duplicate module entries. Resolve each source/object path inside ROOT; compare both raw source and raw object SHA256 values, with case-insensitive hexadecimal comparison. Canonical paths are `module.replace('.', '/') + '.lean'` and `.lake/build/lib/lean/` plus that module path with `.olean`.

The existing SITE `scripts/build_proof_data.py::certificate_matches` checks the exact eight tools, both logs, source paths/hashes, counts and proof flags. It **does not check artifact object paths/hashes**. A successful website certificate check is therefore not a substitute for the delivery object's full hash check. Its log path guard also does not explicitly reject Windows drive-prefixed paths; a delivery validator should require resolved containment inside ROOT.

`CheckMainClosure.ps1` is the certificate producer. It additionally checks the warning-free complete scheduler checkpoint, no checkpoint reuse, exact accepted modules, source/object freshness, strict two-target axiom audit, and unchanged tool/mathlib inputs. Do not recreate a fresh certificate by updating old hashes. Copy the produced JSON and logs as bytes.

At this audit snapshot, all **546 source**, **546 object**, **8 tool**, and **2 log** recorded hashes matched ROOT. This confirms existing certificate consistency, not that future installed modules have been included. Use the final actual closure rather than hardcoding 546.

## Website downloads and ZIP

`SITE/qa/manuscript-downloads.json` contains `status`, `texSha256`, `archiveSha256`, `members`, `requiredTexInputs`, `sameSourceAsRenderedPaper`. `members` is an object mapping ZIP member name to SHA256; it is **not a list of `{path, sha256}` objects**. Hashes here are lowercase, whereas certificate hashes are uppercase.

Required identity chain after packaging:

- Raw `scripts/annotated-product-RMT.tex` = raw `dist/downloads/product-RMT.tex` = ZIP member **`product RMT.tex`** (space, not hyphen).
- Their SHA256 = `dist/paper.json.metadata.source.sha256` = receipt `texSha256` = receipt `members["product RMT.tex"]`.
- Raw ZIP SHA256 = receipt `archiveSha256`; `ZipFile.testzip()` must return `None`.
- ZIP names must be unique and exactly equal to receipt member keys. Every decompressed member hash must match its receipt value, and current figure/source bytes must equal their ZIP entries.
- Every recursively required static TeX input must be present. Current `requiredTexInputs` is `["figures/source/embedded-figures.tex"]`.

Current ZIP has 34 unique entries: the TeX, 18 PDF/SVG figure files, 14 files under `figures/source/`, and `README.txt`. The nine figure stems are `chain-decoration`, `corner-factors`, `fuss-catalan`, `marked-reduced`, `polygon-gluing`, `reduction`, `ribbon-corners`, `trace-word`, and `wick-gluing`. The 14 source entries are those nine `.tikz` files plus `build_figures.py`, `captions.json`, `embedded-figures.tex`, `manifest.json`, and `README.md`.

`package_manuscript.py` intentionally packages every top-level PDF/SVG in `dist/figures` and every top-level file in `scripts/figure_sources`, then resolves recursive static inputs. Inspect this derived set rather than blindly accepting unexpected new files. A source-local input overrides the fallback member, so compare the final included bytes. This ZIP contains neither the manuscript PDF nor Lean sources/certificate.

At this snapshot the ZIP is internally valid and its figures match current assets, but **its TeX is stale**. Current annotated TeX and paper metadata use SHA256 `eeef603f42df9b22d0246b375e724e59baaec878b98ff719eb2e0e678003b2ac`; the download/ZIP still use `d376f483a17c1afa66a398655aca3f27548ce330295658ddba3352e86ba5754a`. Repackage only after final annotation/render generation.

Verification downloads have separate meanings: `dist/downloads/verification.json` is a byte copy of the full ROOT certificate; `dist/downloads/verification-build.log` is a byte copy of its `buildLog`. `dist/verification.json` is a generated summary, not the full certificate and not expected to have the same hash.

## Annotation recovery and byte preservation

Use `scripts/annotate_manuscript.py::remove_annotations` on `annotated.read_bytes().decode("utf-8-sig")`, then encode UTF-8 and compare bytes to `scripts/manuscript-baseline.tex`. It strips navigation macros/equation blocks and unwraps nested-brace symbol bodies before removing statement macros/reference blocks. Do not replace this with a broad regex for `\\leansymbol` or mathematical commands.

The annotation receipts describe two stages. `qa/annotation-preservation.json.annotatedSha256` is the **statement-only** intermediate; `qa/navigation-preservation.json.sourceSha256` should equal it. The navigation receipt's `annotatedSha256` is the final annotated manuscript hash. The first receipt's intermediate hash is not expected to equal the final file. Navigation also changes the removable statement macro to contain PDF hyperlinks.

Current exact recovery succeeds. The baseline hash is `2eb63bb987a48d73883ee6ef2b8e5689da51c52d18d52f9fb6fbf92b923ac7cc`. Replacing its one `\\input{figures/source/embedded-figures.tex}` with the UTF-8 embedded-figure text after `.rstrip()` reproduces ROOT `product RMT.tex` exactly; ROOT standalone hash is `d8b0f97598c6308171a075346703a3c2d484c8035c5565f330fdd4748749accf`. These two source formats are intentionally different bytes.

Byte-preservation pitfalls:

- Python `Path.read_text()` uses universal newline conversion; a text read/write round trip can turn CRLF into LF or vice versa. Hash/copy with `read_bytes`/`write_bytes` or binary copy. On Windows, `write_text` without an explicit newline can expand LF into CRLF.
- Annotation marker regexes require their generated LF marker format. Global newline normalization can make removal fail or conceal source-byte changes. Current baseline/annotated files are BOM-free UTF-8 with LF only.
- `utf-8-sig` decoding drops a BOM, while recovery encodes ordinary UTF-8. The annotation generators therefore reject a BOM-bearing baseline through their exact-byte assertion; do not silently strip a baseline BOM to make a check pass.
- ZIP `writestr` uses current timestamps, so repackaging identical members may change the overall ZIP SHA256. Validate the newly produced archive receipt, then copy that archive as bytes to mirrors. Do not expect the old archive hash to remain stable.
- JSON reserialization, PowerShell `Set-Content`, or text-mode log copying changes formatting, newlines, and sometimes BOMs. Parse receipts for checking but retain the original receipt/log bytes when mirroring or publishing.
- SITE and ROOT use `.gitattributes` exceptions to preserve byte-sensitive outputs. SITE has `-text` rules for baseline, annotated TeX, figure sources, generated JSON, and Lean source copies; ROOT has `*.lean -text` and selected verification/source rules. ROOT's existing `website/.gitattributes` differs from SITE's current file. Mirror the relevant attributes with the files, and validate bytes again after any Git checkout/export used for delivery.

Only this report was written. No production files, build objects, or Git state were modified by this audit.

## Independent delivery-script review

Reviewed `delivery_guard.py`, `mirror_project.py`, and `final_repository_check.py`, including the parent's fixes made during review. No remaining blocking defect was found in the final versions inspected. This is a code review with isolated in-memory checks, not a successful run against final production artifacts.

Confirmed all eight `EXPECTED_TOOLS` hash constants match both the current certificate and the corresponding files. The initial `BuildLean.py` constant typo was corrected by the parent before the final comparison. The frozen canonical, standalone, main-source and reviewed-PDF constants agree with the inspected source/review receipts. The previous certificate is intentionally rejected.

Seven concrete defects were reported and corrected by the parent:

1. The original path guard skipped its base directory and ancestors; an inward-pointing `website`/archive junction could redirect writes. It now checks every absolute ancestor. An in-memory mocked base-junction test now rejects the path.
2. The original copy routine could pass an existing directory to `shutil.copy2`, which writes inside that directory before the post-copy file hash fails. Preflight and the copy routine now reject directory destinations; the isolated rejection test passed without reaching a copy.
3. ROOT index/HEAD validation originally compared blob bytes without validating Git mode. The new `regular_git_view` rejects symlink modes and unresolved stages, and accepts an ordinary stage-0 file in isolated fixtures.
4. The original source-ZIP check trusted its receipt's member list and could accept a package containing only the annotated TeX, despite its required embedded-figure input. The revised guard derives the current asset set and recursive input closure. An in-memory valid 34-member package passed; removed required input, unexpected extra file, wrong `requiredTexInputs`, and changed figure bytes were each rejected.
5. `git status` could refresh/write the index despite the read-only-plan claim. Both Git wrappers now use `--no-optional-locks`, consistent with the installed Git documentation's background-refresh guidance.
6. The applied mirror manifest was originally written before final Site checks. It is now written only after those checks succeed.
7. The final repository check originally omitted the archived evidence. It now binds the applied manifest to the final Site commit, certificate and manuscript, validates required/extra evidence hashes and sizes, and includes the evidence plus manifest in regular-file and index/HEAD blob validation.

The updated fresh-checkpoint checks match the actual checkpoint schema (`complete`, `warningsAsErrors`, `modules`, `reused`, `warningCount`, `warningModules`, `accepted`). The existing full-build log emits the two completion strings used by the guard. The added proof-index/source-download checks and author-source receipt fields are consistent with the inspected generator/receipt formats. Annotation recovery continues to use the canonical remover and raw bytes; a valid package fixture passed the full manuscript guard with only PDF/current-receipt identities supplied in memory.

Git batch framing worked against the available Site repository. A read-only ROOT Git invocation was denied by the execution sandbox before reading objects; this was an environment limitation, not a parser failure. No full certificate guard, repository checker, mirror plan/apply, production copy, or Git mutation was run by this review. Final artifacts remain deliberately stale until root's delivery run.

Final reviewed script SHA256 values:

- `delivery_guard.py`: `2751e81762b6092d56a79bc074cb19c29ed11b30975b12f60a39693152231a15`
- `mirror_project.py`: `75a90fcca49020b9a4db21c189efe5b6facf2c3eedef070ff49e585ac26afc73`
- `final_repository_check.py`: `d9971c3c97c0dd08f5bc0a6184ae63cec2b7a7517320cb28478912db50673338`

All three final reviewed versions compile syntactically. Only this report was edited by the independent reviewer; the parent made every script correction.
