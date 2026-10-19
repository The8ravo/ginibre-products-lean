"""Read-only integrity checks shared by the final delivery scripts.

These checks consume the fresh certificate; they do not replace its compiler,
axiom, or dependency audits. No Git state or production file is changed here.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from datetime import datetime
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
ARCHIVE_NAME = "direct-marked-2026-10-18"
CERTIFICATE_PATH = "verification/main-completion-verified.json"
EXPECTED_CANONICAL = "2eb63bb987a48d73883ee6ef2b8e5689da51c52d18d52f9fb6fbf92b923ac7cc"
EXPECTED_STANDALONE = "d8b0f97598c6308171a075346703a3c2d484c8035c5565f330fdd4748749accf"
EXPECTED_MAIN_SOURCE = "50edb83da2b30c0239b6cb4bb374a21074cdee93bffcc661d9909d913b8ec6ab"
EXPECTED_PDF = "8ffa772cdaaf073c5d2663f17388f078045a744ed27f906ed72865672cfc8f52"
PREVIOUS_CERTIFICATE = "584dc707f5e062767e8ab94a0bf314a745b6f7c8085231594f55dd2f9de92e7d"
PREVIOUS_CHECKED_UTC = "2026-10-18T07:16:41.3830222Z"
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
BLOCKED_SITE_PARTS = {".git", ".lake", "node_modules", ".venv", "__pycache__", "paper-build"}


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


def utc(value: str) -> datetime:
    return datetime.fromisoformat(value.replace("Z", "+00:00"))


def verify_certificate(required_modules: tuple[str, ...] = ()) -> tuple[dict, dict]:
    cert_path = ROOT / CERTIFICATE_PATH
    certificate = read_json(cert_path)
    certificate_sha = sha_file(cert_path)
    require(certificate_sha != PREVIOUS_CERTIFICATE,
            "Previous closure certificate cannot certify the new Lean revision")
    for name in ("mainTheoremProved", "mainSupremumProved", "sourceClosureFreshlyBuilt",
                 "mathlibTrackedTreeClean"):
        require(certificate.get(name) is True, f"Fresh certificate flag is false: {name}")
    require(certificate.get("status") == "verified"
            and certificate.get("compilerExitCode") == 0
            and certificate.get("auditedClosedTargets") == 2,
            "Fresh closure or the two closed main targets did not pass")
    require(utc(certificate["checkedUtc"]) > utc(PREVIOUS_CHECKED_UTC),
            "Fresh certificate predates this direct marked-graph revision")
    require(len(certificate.get("permittedAxioms", ())) == 3
            and set(certificate.get("permittedAxioms", ()))
            == {"propext", "Classical.choice", "Quot.sound"},
            "Unexpected permitted axiom set")
    require(certificate.get("mathlibRevision") == "520045ab14e26149ee970e2e617ca04b09bde5d6",
            "Unexpected mathlib revision")
    artifacts = certificate.get("artifacts", [])
    modules = certificate.get("modulesVerified")
    require(isinstance(modules, int) and modules > 0 and len(artifacts) == modules,
            "Module count does not equal the certificate artifact count")
    require(len({a["module"] for a in artifacts}) == modules
            and len({a["source"] for a in artifacts}) == modules
            and len({a["object"] for a in artifacts}) == modules,
            "Duplicate module, source or object in certificate")
    require(set(required_modules) <= {a["module"] for a in artifacts},
            "A required new Lean module is absent from the fresh closure")
    tools = certificate.get("tools", [])
    actual_tools = {t["path"]: t["sha256"].lower() for t in tools}
    require(len(tools) == 8 and actual_tools == EXPECTED_TOOLS,
            "The eight verification tools or their original bytes changed")
    checks = [(a["source"], a["sourceSha256"]) for a in artifacts]
    checks += [(a["object"], a["objectSha256"]) for a in artifacts]
    checks += [(t["path"], t["sha256"]) for t in tools]
    checks += [(certificate[key], certificate[key + "Sha256"])
               for key in ("buildLog", "auditLog")]
    def check(entry: tuple[str, str]) -> None:
        name, expected = entry
        require(sha_file(safe_path(ROOT, name)) == expected.lower(),
                f"Fresh certificate bytes changed: {name}")
    with ThreadPoolExecutor(max_workers=8) as executor:
        list(executor.map(check, checks))
    build_log = safe_path(ROOT, certificate["buildLog"]).read_text(encoding="utf-8-sig")
    require(f"Completed Audit [{modules}/{modules}; 0 reused]" in build_log
            and f"Verified {modules} local modules, including the root audit closure." in build_log,
            "Build log does not certify the complete fresh root audit with zero reuse")
    require(not re.search(r"\b(?:warning|error):", build_log, re.IGNORECASE),
            "Compiler warning or error found in the fresh build log")
    checkpoint = read_json(ROOT / "verification/parallel-checkpoint.json")
    require(checkpoint.get("complete") is True and checkpoint.get("warningsAsErrors") is True
            and checkpoint.get("modules") == modules and checkpoint.get("reused") == 0
            and checkpoint.get("warningCount") == 0 and checkpoint.get("warningModules") == [],
            "Fresh parallel checkpoint is incomplete, reused, warned, or has a different module count")
    accepted = checkpoint.get("accepted", [])
    require(len(accepted) == modules
            and {a["module"] for a in accepted} == {a["module"] for a in artifacts},
            "Fresh checkpoint accepted-module set differs from the certificate")
    accepted_by_name = {a["module"]: a for a in accepted}
    for artifact in artifacts:
        record = accepted_by_name[artifact["module"]]
        require(record.get("warningFree") is True
                and record["sourceSha256"].lower() == artifact["sourceSha256"].lower()
                and record["objectSha256"].lower() == artifact["objectSha256"].lower(),
                f"Fresh checkpoint hashes differ: {artifact['module']}")
    require(sha_file(ROOT / "GinibreProducts/Main/Theorem.lean") == EXPECTED_MAIN_SOURCE,
            "The main theorem source changed")
    require((SITE / "dist/downloads/verification.json").read_bytes() == cert_path.read_bytes(),
            "Site certificate download differs from the fresh ROOT certificate")
    require((SITE / "dist/downloads/verification-build.log").read_bytes()
            == safe_path(ROOT, certificate["buildLog"]).read_bytes(),
            "Site build-log download differs from the fresh closure log")
    proof_data = read_json(SITE / "dist/proof-data.json")
    indexed = proof_data.get("modules", [])
    require(len(indexed) == modules and proof_data.get("stats", {}).get("modules") == modules,
            "Site proof index has a different module count")
    expected_sources = {a["source"]: a["sourceSha256"].lower() for a in artifacts}
    require({m["path"]: m["sha256"].lower() for m in indexed} == expected_sources,
            "Site proof index differs from the fresh certified source set")
    for module in indexed:
        require(sha_file(safe_path(SITE / "dist", module["sourceUrl"]))
                == expected_sources[module["path"]],
                f"Site downloadable Lean source differs: {module['path']}")
    integration = read_json(SITE / "qa/author-source-integration.json")
    lean_status = integration.get("leanVerification", {})
    require(integration.get("status") == "passed"
            and lean_status.get("status") == "verified"
            and lean_status.get("modulesVerified") == modules
            and lean_status.get("checkedUtc") == certificate["checkedUtc"]
            and lean_status.get("certificateSha256") == certificate_sha
            and lean_status.get("reused") == 0 and lean_status.get("warnings") == 0,
            "Current Site integration receipt does not bind the fresh Lean certificate")
    return certificate, {
        "modulesVerified": modules,
        "sourcesVerified": modules,
        "objectsVerified": modules,
        "verificationTools": len(tools),
        "checkedUtc": certificate["checkedUtc"],
        "certificateSha256": certificate_sha,
        "allSourceObjectLogAndToolHashesMatch": True,
        "zeroReusedModules": True,
        "mainTheoremSourceUnchanged": True,
    }


def verify_manuscript() -> dict:
    revision = read_json(SITE / "qa/manuscript-revision.json")
    canonical = (SITE / "scripts/manuscript-baseline.tex").read_bytes()
    annotated = (SITE / "scripts/annotated-product-RMT.tex").read_bytes()
    standalone = (ROOT / "product RMT.tex").read_bytes()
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
            "ROOT and Site PDF must both be the new reviewed 32-page PDF")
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
    integration = read_json(SITE / "qa/author-source-integration.json")
    require(integration.get("status") == "passed"
            and integration.get("canonicalSourceSha256") == EXPECTED_CANONICAL
            and integration.get("desktopStandaloneSourceSha256") == EXPECTED_STANDALONE
            and integration.get("annotatedSourceSha256") == sha_bytes(annotated)
            and integration.get("downloadAnnotatedTexSha256") == sha_bytes(annotated)
            and integration.get("paperSha256") == sha_file(SITE / "dist/paper.json")
            and integration.get("canonicalManuscriptRecoveredByteExactly") is True
            and integration.get("pdfSha256") == EXPECTED_PDF
            and integration.get("pdfPages") == 32
            and integration.get("mainTheoremLeanSourceSha256") == EXPECTED_MAIN_SOURCE,
            "Current Site author-source receipt is stale or has different artifact identities")
    return {"canonicalSha256": EXPECTED_CANONICAL,
            "standaloneSha256": EXPECTED_STANDALONE,
            "annotatedSha256": sha_bytes(annotated),
            "sourceZipSha256": sha_file(zip_path),
            "pdfSha256": EXPECTED_PDF, "pdfPages": 32,
            "annotationsReversibleByteExactly": True,
            "sourcePackageMembersVerified": len(names)}
