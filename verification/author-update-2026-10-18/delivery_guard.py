"""Static delivery integrity only; no Lean/compiler/checker/test is invoked.

The previous 580-module kernel certificate remains historical. Current 578
sources are compared as bytes, with only the two declared audit edits/deletions.
This utility never presents the cancelled repeat run as a completed verification.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
from zipfile import ZipFile
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = Path(r"C:\Users\Guangyi Zou\Desktop\product RMT")
SITE = HERE.parents[1] / "sites/ginibre-products"
GIT = r"C:\Program Files\Git\cmd\git.exe"
ARCHIVE_NAME = "author-update-2026-10-18"
CERTIFICATE_PATH = "verification/main-completion-verified.json"
PREVIOUS_COMMIT = "55b5e674d74559e944772841db882e3443129f85"
PREVIOUS_CERTIFICATE = "3435310ac6eea3e5ed87ab1a9b3c60d418db8d4e9d45c33fa0ff1a3aaa4c1b3e"
PREVIOUS_CHECKED_UTC = "2026-10-19T01:58:51.9130578Z"
POLICY = "previous-verification-retained-author-declined-rerun"
EXPECTED_CANONICAL = "bf882d0db345dd5543aa6513392a7e5428f5dd499289f627d8f8beb9a6fd3874"
EXPECTED_STANDALONE = "823361345096d7e018b049a7743188ffc5b088a503f060ae1c381dbf81a06b19"
EXPECTED_ANNOTATED = "974c67fe4b33e035d8be230d0f53f239b66a103d112e6bb7b68c2dee71de8a29"
EXPECTED_MAIN_SOURCE = "50edb83da2b30c0239b6cb4bb374a21074cdee93bffcc661d9909d913b8ec6ab"
EXPECTED_PDF = "fc5364e7d63d0bc3c35594de1a7c942dd86d140d31c3cbd6da21254602b8caa6"
BLOCKED_SITE_PARTS = {".git", ".lake", "node_modules", ".venv", "__pycache__", "paper-build"}
ALLOWED_REMOVALS = {
    "GinibreProducts/Ribbon/MarkedLeadingStratum.lean":
        "8c4e6c5836a9dba8d3a8a46bee9735f4830899890a36ef3a6772d9670316d34c",
    "GinibreProducts/Ribbon/MarkedVertexClassInvariants.lean":
        "0b68888d9f23d08b966529394a9dd283312d2cebebc1c1e654b1533c956387fd",
}
ALLOWED_AUDIT_EDITS = {"Audit/MarkedVertices.lean", "Audit/DirectMarked.lean"}
EXPECTED_TOOLS = {
    "CheckProject.ps1": "28bad7f4e07af1eefa0c07157190960d158e6b00925ef89b5ff0c5528a0a6cb5",
    "CheckLean.ps1": "d3290ff9dd3b3d3181b59331ef404291f51e3a60311045f62abbde2bc97eea11",
    "lean-toolchain": "8e3538e0ab5f81a3ee04927d8838c8c674e0e112838b4b3ce87ec218143276af",
    "lakefile.toml": "a650573080e22010114e9008a7409ac1f5be7fe68965ad24792972d4b944535c",
    "lake-manifest.json": "45d396890ab2cfcd3abd654e69bb669d3c8e0770d34363ad86c59c2bac39be88",
    "verification/VerifyAxiomAudit.ps1": "9895d0c91cc8bc30f6e7e2aefd301c968b1ce8a82ff3587e8da842a5469b276d",
    "verification/CheckMainClosure.ps1": "ddb97de14c4271885a029f649022331800198d4b89bfacee0e892648f5863c64",
    "verification/BuildLean.py": "515aceed061e799c857e23e1aeaf909efb5fbf1f60468c3862a8928d04736471",
}

def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def sha_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def sha_file(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_json(path: Path) -> dict:
    value = json.loads(path.read_text(encoding="utf-8-sig"))
    require(isinstance(value, dict), f"Expected JSON object: {path}")
    return value


def safe_path(base: Path, relative: str, *, site_file: bool = False) -> Path:
    require(isinstance(relative, str) and relative != "", "Empty relative path")
    path = PurePosixPath(relative)
    require(path.parts and path.as_posix() == relative
            and not path.is_absolute() and ".." not in path.parts
            and not any(c in relative for c in ("\\", ":", "\n", "\r", "\0")),
            f"Unsafe relative path: {relative!r}")
    if site_file:
        require(not any(part.casefold() in BLOCKED_SITE_PARTS for part in path.parts),
                f"Runtime or repository-internal Site path refused: {relative}")
    require(base.is_absolute(), "Delivery path base must be absolute")
    candidate = base.joinpath(*path.parts)
    candidate.resolve().relative_to(base.resolve())
    # Include the base and its ancestors: an inward-pointing junction at
    # ROOT/website must not redirect writes elsewhere inside ROOT either.
    absolute = candidate.absolute()
    current = Path(absolute.anchor)
    for part in absolute.parts[1:]:
        current /= part
        require(not current.is_symlink() and not current.is_junction(),
                f"Link or junction refused: {current}")
    return candidate


def git(repository: Path, *arguments: str) -> bytes:
    return subprocess.check_output([GIT, "--no-optional-locks", "-C", str(repository), *arguments])


def check_commit(value: str) -> str:
    require(re.fullmatch(r"[0-9a-fA-F]{40}", value) is not None,
            "Supply the exact 40-character packaged Site commit")
    return value.lower()


def committed_site_files(expected_commit: str) -> list[str]:
    expected_commit = check_commit(expected_commit)
    current = git(SITE, "rev-parse", "HEAD").decode().strip().lower()
    require(current == expected_commit,
            f"Site HEAD {current} is not packaged commit {expected_commit}")
    require(not git(SITE, "status", "--porcelain=v1", "--untracked-files=all").strip(),
            "Site checkout is not clean after packaging")
    result = []
    for entry in git(SITE, "ls-tree", "-r", "-z", "HEAD").split(b"\0"):
        if not entry:
            continue
        header, encoded_name = entry.split(b"\t", 1)
        mode, kind, _oid = header.split()
        name = encoded_name.decode("utf-8")
        require(mode in (b"100644", b"100755") and kind == b"blob",
                f"Only regular committed Site files may be mirrored: {name}")
        require(safe_path(SITE, name, site_file=True).is_file(),
                f"Missing committed Site file: {name}")
        result.append(name)
    require(len(result) == len(set(result)) and len(result) > 0,
            "Empty or duplicate Site tree")
    return result


def git_blobs(repository: Path, refs: list[str]) -> list[bytes]:
    require(all("\n" not in ref and "\r" not in ref for ref in refs),
            "Newline in Git blob query")
    raw = subprocess.run([GIT, "--no-optional-locks", "-C", str(repository), "cat-file", "--batch"],
                         input="".join(ref + "\n" for ref in refs).encode("utf-8"),
                         capture_output=True, check=True).stdout
    offset, result = 0, []
    for ref in refs:
        end = raw.index(b"\n", offset)
        header = raw[offset:end].split()
        require(len(header) == 3 and header[1] == b"blob",
                f"Expected regular Git blob for {ref}: {header!r}")
        size = int(header[2])
        offset = end + 1
        result.append(raw[offset:offset + size])
        require(raw[offset + size:offset + size + 1] == b"\n", "Invalid batch delimiter")
        offset += size + 1
    require(offset == len(raw), "Unexpected trailing Git batch output")
    return result


def verify_site_bytes(names: list[str]) -> None:
    committed = git_blobs(SITE, ["HEAD:" + name for name in names])
    for name, raw in zip(names, committed, strict=True):
        require(safe_path(SITE, name, site_file=True).read_bytes() == raw,
                f"Site working bytes differ from packaged commit: {name}")


def regular_git_view(repository: Path, paths: list[str], *, head: bool) -> None:
    """Refuse symlinks, submodules, missing entries and unresolved index stages."""
    entries = {}
    command = ("ls-tree", "-r", "-z", "HEAD") if head else ("ls-files", "--stage", "-z")
    for entry in git(repository, *command).split(b"\0"):
        if not entry:
            continue
        header, encoded_name = entry.split(b"\t", 1)
        fields = header.split()
        name = encoded_name.decode("utf-8")
        mode = fields[0]
        valid = ((fields[1] == b"blob") if head else (fields[2] == b"0"))
        if name in paths:
            require(name not in entries and valid and mode in (b"100644", b"100755"),
                    f"Nonregular or unresolved Git entry: {name}")
            entries[name] = mode
    require(set(paths) <= set(entries), "A required file is absent from the selected Git view")


def imports(raw: bytes) -> set[str]:
    return set(re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)", raw.decode("utf-8-sig")))


def verify_static_continuity() -> tuple[dict, dict, dict[str, str]]:
    """Read hashes/dependencies only; never inspect or rebuild Lean objects."""
    certificate_raw = (ROOT / CERTIFICATE_PATH).read_bytes()
    require(sha_bytes(certificate_raw) == PREVIOUS_CERTIFICATE,
            "The previous certificate must remain byte-exactly historical")
    require(git_blobs(ROOT, [PREVIOUS_COMMIT + ":" + CERTIFICATE_PATH])[0] == certificate_raw,
            "Previous certificate differs from its source commit")
    certificate = json.loads(certificate_raw.decode("utf-8-sig"))
    require(certificate.get("status") == "verified"
            and certificate.get("modulesVerified") == 580
            and certificate.get("checkedUtc") == PREVIOUS_CHECKED_UTC
            and certificate.get("sourceClosureFreshlyBuilt") is True
            and certificate.get("mainTheoremProved") is True
            and certificate.get("mainSupremumProved") is True,
            "Historical certificate identity is incorrect")
    require(set(certificate.get("permittedAxioms", ()))
            == {"propext", "Classical.choice", "Quot.sound"}, "Historical axiom set changed")
    artifacts = certificate["artifacts"]
    require(len(artifacts) == len({a["source"] for a in artifacts}) == 580,
            "Historical artifact count changed")
    previous = {a["source"]: a for a in artifacts}
    tools = certificate["tools"]
    require(len(tools) == 8 and {t["path"]: t["sha256"].lower() for t in tools} == EXPECTED_TOOLS,
            "Original eight checker/tool identities changed")
    for tool in tools:
        require(sha_file(safe_path(ROOT, tool["path"])) == tool["sha256"].lower(),
                "A verification tool was modified: " + tool["path"])
    for field in ("buildLog", "auditLog"):
        name, expected = certificate[field], certificate[field + "Sha256"].lower()
        require(sha_file(safe_path(ROOT, name)) == expected,
                "Previous bound log has not been restored exactly: " + name)
        require(sha_bytes(git_blobs(ROOT, [PREVIOUS_COMMIT + ":" + name])[0]) == expected,
                "Previous log differs from its source commit: " + name)
    manifest = read_json(HERE / "lean-pruning-manifest.json")
    installed = read_json(HERE / "lean-cleanup-installed.json")
    require(installed.get("status") == "installed"
            and installed.get("removedModules") == manifest["removedModules"]
            and installed.get("edits") == manifest["edits"]
            and installed.get("closureBefore") == 580 and installed.get("closureAfter") == 578
            and installed.get("mainClosureUnchanged") == 539
            and installed.get("verificationToolsChanged") is False,
            "Installed cleanup does not match its exact manifest")
    removed = {m["relativePath"]: m["sha256"].lower() for m in manifest["removedModules"]}
    require(removed == ALLOWED_REMOVALS, "Only the two authorized unused modules may be removed")
    edits = {e["relativePath"]: e for e in manifest["edits"]}
    require(set(edits) == ALLOWED_AUDIT_EDITS, "Only two audit import/print lists may change")
    old_special = git_blobs(ROOT, [PREVIOUS_COMMIT + ":" + p for p in [*removed, *edits]])
    old_special = dict(zip([*removed, *edits], old_special, strict=True))
    for name, expected in removed.items():
        require(sha_bytes(old_special[name]) == expected
                == previous[name]["sourceSha256"].lower(), "Removed-source historical hash changed")
        require(not safe_path(ROOT, name).exists()
                and not safe_path(SITE / "dist/sources", name).exists(),
                "An obsolete source remains in ROOT or SITE: " + name)
    expected_sources = {}
    current_raw = {}
    for name, artifact in previous.items():
        if name in removed:
            continue
        raw = safe_path(ROOT, name).read_bytes()
        expected = artifact["sourceSha256"].lower()
        if name in edits:
            change = edits[name]
            require(sha_bytes(old_special[name]) == expected == change["oldSha256"].lower(),
                    "Audit old hash differs from historical certificate: " + name)
            lines = old_special[name].splitlines(keepends=True)
            deleted = change["deletedLines"]
            require(len(deleted) == len(set(deleted)), "Duplicate audit deletion instruction")
            for line in deleted:
                require(sum(x.rstrip(b"\r\n").decode("utf-8") == line for x in lines) == 1,
                        "Audit deletion is missing or ambiguous: " + line)
                require(line.startswith("import ") or line.startswith("#print axioms "),
                        "An audit edit changes mathematical code")
            rebuilt = b"".join(x for x in lines if x.rstrip(b"\r\n").decode("utf-8") not in deleted)
            require(raw == rebuilt, "Audit changes exceed exact import/print deletions: " + name)
            target_pattern = rb"(?m)^#print axioms "
            require(len(re.findall(target_pattern, old_special[name])) == change["oldAuditTargets"]
                    and len(re.findall(target_pattern, raw)) == change["newAuditTargets"],
                    "Static audit print-list counts differ: " + name)
            expected = change["newSha256"].lower()
        require(sha_bytes(raw) == expected, "Current retained mathematical source changed: " + name)
        expected_sources[name] = expected
        current_raw[artifact["module"]] = raw
    require(len(expected_sources) == 578, "Current static source set is not the expected 578 modules")
    actual_files = {p.relative_to(ROOT).as_posix() for folder in (ROOT / "GinibreProducts", ROOT / "Audit")
                    for p in folder.rglob("*.lean") if p.is_file()}
    actual_files.update(p.name for p in ROOT.glob("*.lean") if p.is_file())
    require(actual_files == set(expected_sources), "Unexpected extra or missing current Lean source")
    main = set()
    pending = ["GinibreProducts.Main.Theorem"]
    while pending:
        module = pending.pop()
        if module in main:
            continue
        require(module in current_raw, "Missing local dependency: " + module)
        main.add(module)
        pending.extend(imports(current_raw[module]) & current_raw.keys() - main)
    require(len(main) == 539 and not any(m.startswith("Audit") for m in main),
            "Unchanged main proof source closure differs from 539 modules")
    for module in main:
        name = next(a["source"] for a in artifacts if a["module"] == module)
        require(expected_sources[name] == previous[name]["sourceSha256"].lower(),
                "A main-proof dependency changed")
    require(sha_file(ROOT / "GinibreProducts/Main/Theorem.lean") == EXPECTED_MAIN_SOURCE,
            "Main theorem source changed")
    report_raw = (HERE / "source-continuity.json").read_bytes()
    report = json.loads(report_raw.decode("utf-8-sig"))
    require((SITE / "qa/author-source-continuity.json").read_bytes() == report_raw,
            "Site static-continuity receipt differs from the review")
    required = {"status": "passed", "verificationPolicy": POLICY,
                "previousSourceCommit": PREVIOUS_COMMIT,
                "previousCertificateSha256": PREVIOUS_CERTIFICATE,
                "previousCheckedUtc": PREVIOUS_CHECKED_UTC,
                "previousModulesVerified": 580, "currentModules": 578, "mainProofModules": 539,
                "mainProofSourceClosureUnchanged": True,
                "allRetainedMathematicalSourcesUnchanged": True,
                "currentSourceClosureFreshlyBuilt": False, "fullRerunCompleted": False,
                "repeatRunCancelled": True, "noLeanCommandsAfterCancellation": True,
                "currentMainTheoremSourceSha256": EXPECTED_MAIN_SOURCE}
    require(all(report.get(k) == v for k, v in required.items()),
            "Static-continuity receipt claims a different verification policy or source state")
    require(report.get("changedAuditModules") == manifest["edits"]
            and report.get("removedModules") == manifest["removedModules"]
            and report.get("tools") == tools
            and report.get("previousBuildLogSha256") == certificate["buildLogSha256"].lower()
            and set(report.get("mainProofModuleNames", [])) == main,
            "Continuity manifest details changed")
    rows = report["sourceRows"]
    require(len(rows) == len({r["source"] for r in rows}) == 578,
            "Static-continuity source row count changed")
    for row in rows:
        name = row["source"]
        require(name in expected_sources and row["sourceSha256"].lower() == expected_sources[name]
                and row["previousSourceSha256"].lower() == previous[name]["sourceSha256"].lower()
                and row["unchanged"] is (name not in edits)
                and row["module"] == previous[name]["module"], "Continuity source row changed: " + name)
    cancel = report["cancelledRun"]
    require(cancel.get("completed") == 131 and cancel.get("modules") == 578
            and cancel.get("complete") is False
            and cancel.get("reason") == "author-requested-no-repeat-verification",
            "Cancelled repeat run must remain explicitly incomplete")
    require(sha_file(HERE / "cancelled-checkpoint.json") == cancel["checkpointSha256"]
            and sha_file(HERE / "fresh-console.log") == cancel["consoleSha256"],
            "Cancelled-run evidence no longer matches its static record")
    checkpoint = read_json(HERE / "cancelled-checkpoint.json")
    require(checkpoint.get("complete") is False and checkpoint.get("modules") == 578
            and len(checkpoint.get("accepted", [])) == 131,
            "Cancellation snapshot is not the incomplete 131/578 run")
    verification = read_json(SITE / "dist/verification.json")
    require(verification.get("status") == "previously-verified"
            and verification.get("sourceClosureFreshlyBuilt") is False
            and verification.get("checkedUtc") == PREVIOUS_CHECKED_UTC
            and verification.get("modulesVerified") == 580
            and verification.get("currentSourceModules") == 578
            and verification.get("mainProofModules") == 539
            and verification.get("verificationPolicy") == POLICY
            and verification.get("fullRerunCompleted") is False
            and verification.get("repeatRunCancelled") is True,
            "Site must label the prior verification honestly, without a new fresh-build claim")
    require(verification.get("priorCertificateUrl") == "downloads/previous-verification.json"
            and verification.get("priorBuildLogUrl") == "downloads/previous-verification-build.log",
            "Historical download URLs must remain explicitly named as previous verification")
    for alias, prior in (("certificateUrl", "priorCertificateUrl"), ("buildLogUrl", "priorBuildLogUrl")):
        require(alias not in verification or verification[alias] == verification[prior],
                "A legacy verification URL alias points to a different record")
    require(safe_path(SITE / "dist", verification["priorCertificateUrl"]).read_bytes() == certificate_raw,
            "Historical certificate download differs")
    require(sha_file(safe_path(SITE / "dist", verification["priorBuildLogUrl"]))
            == certificate["buildLogSha256"].lower(), "Historical build-log download differs")
    for old_name in ("verification.json", "verification-build.log"):
        require(not safe_path(SITE / "dist/downloads", old_name).exists(),
                "An ambiguous generic verification download remains: " + old_name)
    indexed = read_json(SITE / "dist/proof-data.json")
    require(indexed.get("stats", {}).get("modules") == 578
            and {m["path"]: m["sha256"].lower() for m in indexed["modules"]} == expected_sources
            and len(indexed["modules"]) == 578, "Current Site source index differs")
    for module in indexed["modules"]:
        require(sha_file(safe_path(SITE / "dist", module["sourceUrl"])) == expected_sources[module["path"]],
                "A Site current source download differs: " + module["path"])
    return certificate, {"verificationPolicy": POLICY,
        "previousSourceCommit": PREVIOUS_COMMIT, "previousCertificateSha256": PREVIOUS_CERTIFICATE,
        "previousCheckedUtc": PREVIOUS_CHECKED_UTC, "previousModulesVerified": 580,
        "currentSourceModules": 578, "unchangedMathematicalSources": 576, "mainProofModules": 539,
        "sourceContinuitySha256": sha_bytes(report_raw), "currentSourceClosureFreshlyBuilt": False,
        "fullRerunCompleted": False, "repeatRunCancelled": True,
        "noLeanCommandsAfterCancellation": True, "objectOrCacheValidationPerformed": False}, expected_sources


def obsolete_mirror_files() -> list[tuple[str, Path, str]]:
    """Only these two former source copies are authorized deletion targets."""
    result = []
    for name, expected in ALLOWED_REMOVALS.items():
        relative = "dist/sources/" + name
        path = safe_path(ROOT / "website", relative, site_file=True)
        path.resolve().relative_to(ROOT.resolve())
        if path.exists():
            require(path.is_file() and sha_file(path) == expected,
                    "Obsolete mirror bytes differ; refusing deletion: " + str(path))
        result.append((relative, path, expected))
    return result


def verify_manuscript() -> dict:
    revision = read_json(SITE / "qa/manuscript-revision.json")
    canonical = (SITE / "scripts/manuscript-baseline.tex").read_bytes()
    annotated = (SITE / "scripts/annotated-product-RMT.tex").read_bytes()
    standalone = (ROOT / "product RMT.tex").read_bytes()
    require(sha_bytes(annotated) == EXPECTED_ANNOTATED, "Final annotation hash changed")
    require((HERE / "author-source.tex").read_bytes() == standalone, "Author source bytes changed")
    require(sha_bytes(canonical) == EXPECTED_CANONICAL
            == revision["approvedBaselineSha256"].lower(), "Canonical manuscript changed")
    require(sha_bytes(standalone) == EXPECTED_STANDALONE
            == revision["currentStandaloneSourceSha256"].lower(), "Original manuscript changed")
    require(sha_bytes(annotated) == revision["currentAnnotatedSourceSha256"].lower(),
            "Current annotation receipt does not bind the annotated source")
    require((SITE / "dist/downloads/product-RMT.tex").read_bytes() == annotated,
            "Site TeX download differs from its rendered annotated source")
    sys.path.insert(0, str(SITE / "scripts"))
    from annotate_manuscript import remove_annotations
    require(remove_annotations(annotated.decode("utf-8-sig")).encode("utf-8") == canonical,
            "Site annotations do not recover the canonical source byte exactly")
    command = r"\input{figures/source/embedded-figures.tex}"
    text = canonical.decode("utf-8")
    require(text.count(command) == 1, "Expected one canonical TikZ fallback input")
    fallback = (SITE / "scripts/figure_sources/embedded-figures.tex").read_text(encoding="utf-8").rstrip()
    require(text.replace(command, fallback).encode("utf-8") == standalone,
            "Original source is not the canonical source with the exact embedded TikZ")
    paper = read_json(SITE / "dist/paper.json")
    require(paper["metadata"]["source"]["sha256"].lower() == sha_bytes(annotated),
            "Rendered paper does not bind the current annotated source")
    package = read_json(SITE / "qa/manuscript-downloads.json")
    zip_path = SITE / "dist/downloads/product-RMT-source.zip"
    require(package.get("status") == "passed"
            and package.get("sameSourceAsRenderedPaper") is True
            and package["texSha256"].lower() == sha_bytes(annotated)
            and package["archiveSha256"].lower() == sha_file(zip_path),
            "Source ZIP receipt does not bind the current annotated source")
    with ZipFile(zip_path) as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)) and archive.testzip() is None,
                "Corrupt or duplicate source ZIP members")
        require(set(names) == set(package["members"]), "Source ZIP member list changed")
        require(archive.read("product RMT.tex") == annotated,
                "Source ZIP does not contain the current annotated TeX")
        from package_manuscript import input_paths
        expected_members = {"product RMT.tex", "README.txt"}
        expected_members.update("figures/" + p.name for p in (SITE / "dist/figures").iterdir()
                                if p.is_file() and p.suffix in {".pdf", ".svg"})
        expected_members.update("figures/source/" + p.name
                                for p in (SITE / "scripts/figure_sources").iterdir() if p.is_file())
        visited, pending = set(), input_paths(annotated)
        while pending:
            name = pending.pop()
            if name in visited:
                continue
            visited.add(name)
            require(name in names, f"Missing required TeX input in source ZIP: {name}")
            pending.extend(input_paths(archive.read(name)))
        expected_members.update(visited)
        require(set(names) == expected_members, "Source ZIP omits current assets or contains unexpected members")
        require(package.get("requiredTexInputs") == sorted(visited),
                "Source ZIP receipt has an incorrect required TeX input list")
        for name in names:
            safe_path(HERE, name)
            raw = archive.read(name)
            require(sha_bytes(raw) == package["members"][name].lower(),
                    f"ZIP member hash mismatch: {name}")
            if name.startswith("figures/source/"):
                original = SITE / "scripts/figure_sources" / name.removeprefix("figures/source/")
            elif name.startswith("figures/"):
                original = SITE / "dist" / name
            else:
                original = None
            if original is not None:
                require(original.read_bytes() == raw, f"ZIP figure differs from its source: {name}")
    pdf_path = ROOT / "product RMT.pdf"
    require(sha_file(pdf_path) == EXPECTED_PDF
            and pdf_path.read_bytes() == (SITE / "dist/downloads/ginibre-products.pdf").read_bytes(),
            "ROOT and Site PDF must both be the reviewed author-update 32-page PDF")
    review = read_json(HERE / "pdf-review.json")
    require(review.get("status") == "passed"
            and review.get("visualReview", {}).get("status") == "passed"
            and review.get("independentVisualReview", {}).get("status") == "passed"
            and review.get("sha256") == EXPECTED_PDF and review.get("pages") == 32
            and review.get("originalSourceSha256") == EXPECTED_STANDALONE
            and review.get("canonicalSourceSha256") == EXPECTED_CANONICAL,
            "Final PDF review is not passed and bound to these current sources")
    require(read_json(SITE / "qa/pdf-qa.json").get("sha256") == EXPECTED_PDF,
            "Site PDF QA still identifies a previous PDF")
    require(len(review.get("figureHashes", {})) == 9, "Final PDF review must bind all nine vector figures")
    for name, expected in review["figureHashes"].items():
        require(sha_file(safe_path(ROOT / "figures", name)) == expected
                == sha_file(safe_path(SITE / "dist/figures", name)),
                f"ROOT/Site vector figure no longer matches the PDF review: {name}")
    author_raw = (HERE / "author-update-2026-10-18.json").read_bytes()
    require((SITE / "qa/author-update-2026-10-18.json").read_bytes() == author_raw,
            "Current author-update receipt differs between review and Site")
    author = json.loads(author_raw.decode("utf-8-sig"))
    require(author.get("status") == "passed"
            and author.get("canonicalSourceSha256") == EXPECTED_CANONICAL
            and author.get("desktopStandaloneSourceSha256") == EXPECTED_STANDALONE
            and author.get("annotatedSourceSha256") == EXPECTED_ANNOTATED
            and author.get("downloadAnnotatedTexSha256") == EXPECTED_ANNOTATED
            and author.get("pdfSha256") == EXPECTED_PDF and author.get("pdfPages") == 32
            and author.get("authorSourcePreservedByteExactly") is True
            and author.get("mainTheoremUnchanged") is True,
            "Author-update receipt has stale artifact identities")
    counts = author.get("counts", {})
    require(counts.get("currentModules") == 578 and counts.get("priorVerifiedModules") == 580
            and counts.get("mainProofModulesUnchanged") == 539,
            "Author-update receipt confuses current sources with historical verification")
    lean = author.get("leanVerification", {})
    require(lean.get("status") == "previously-verified"
            and lean.get("fullRerunCompleted") is False and lean.get("repeatRunCancelled") is True
            and lean.get("noLeanCommandsAfterCancellation") is True
            and lean.get("currentSourceClosureFreshlyBuilt") is False
            and lean.get("previousCertificateSha256") == PREVIOUS_CERTIFICATE,
            "Author-update receipt must retain historical verification without a new rerun claim")
    editor = read_json(SITE / "qa/editor-compile.json")
    require(editor.get("status") == "success" and editor.get("sourceSha256") == EXPECTED_STANDALONE
            and editor.get("editorPreserved") is True,
            "Saved native document compiler receipt is not bound to the author source")
    require((HERE / "native-compile.json").read_bytes() == (SITE / "qa/editor-compile.json").read_bytes(),
            "Saved native compiler receipts differ between review and Site")
    return {"canonicalSha256": EXPECTED_CANONICAL,
            "standaloneSha256": EXPECTED_STANDALONE,
            "annotatedSha256": sha_bytes(annotated),
            "sourceZipSha256": sha_file(zip_path),
            "pdfSha256": EXPECTED_PDF, "pdfPages": 32,
            "annotationsReversibleByteExactly": True,
            "sourcePackageMembersVerified": len(names)}
