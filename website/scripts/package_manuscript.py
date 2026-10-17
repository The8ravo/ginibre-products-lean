"""Package the exact current TeX with its original vector illustrations."""
import argparse
import hashlib
import json
import re
from pathlib import Path, PurePosixPath
from zipfile import ZipFile, ZIP_DEFLATED

SITE = Path(__file__).resolve().parent.parent


def input_paths(raw):
    """Read static braced inputs without treating commented commands as files."""
    text = raw.decode("utf-8-sig")
    # A percent sign is a comment unless preceded by an odd number of slashes.
    lines = []
    for line in text.splitlines():
        for match in re.finditer("%", line):
            before = line[:match.start()]
            slashes = len(before) - len(before.rstrip("\\"))
            if slashes % 2 == 0:
                line = before
                break
        lines.append(line)
    text = "\n".join(lines)
    commands = list(re.finditer(r"\\(?:input|include)(?![A-Za-z])", text))
    paths = []
    for command in commands:
        match = re.match(r"\s*\{([^{}]+)\}", text[command.end():])
        if not match:
            raise ValueError("Source inputs must use static braced relative paths")
        value = match.group(1).strip()
        path = PurePosixPath(value)
        if (not value or "\\" in value or ":" in value or "#" in value
                or path.is_absolute() or ".." in path.parts):
            raise ValueError(f"Source input must stay inside the source package: {value}")
        if not path.suffix:
            path = path.with_suffix(".tex")
        paths.append(path.as_posix())
    return paths


def include_inputs(source, raw, members):
    """Include every static TeX input, using source-local files when present.

    The existing figure members are a portable fallback for a supplied TeX file
    stored outside the article's original directory. TeX resolves nested inputs
    from the main compilation directory, so all names use that same root.
    """
    root = source.resolve().parent
    pending = input_paths(raw)
    visited = set()
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        visited.add(name)
        local = root.joinpath(*PurePosixPath(name).parts).resolve()
        if not local.is_relative_to(root):
            raise ValueError(f"Source input escapes its directory: {name}")
        if local.is_file():
            members[name] = local.read_bytes()
        elif name not in members:
            raise ValueError(f"Missing source input required by the manuscript: {name}")
        pending.extend(input_paths(members[name]))
    return sorted(visited)


def package(source):
    raw = source.read_bytes()
    paper = json.loads((SITE / "dist/paper.json").read_text(encoding="utf-8"))
    digest = hashlib.sha256(raw).hexdigest()
    if digest != paper["metadata"]["source"]["sha256"]:
        raise ValueError("Source download must be the exact currently rendered manuscript")
    members = {"product RMT.tex": raw}
    for path in sorted((SITE / "dist/figures").iterdir()):
        if path.is_file() and path.suffix in {".pdf", ".svg"}:
            members["figures/" + path.name] = path.read_bytes()
    sources = SITE / "scripts/figure_sources"
    if sources.is_dir():
        for path in sorted(sources.iterdir()):
            if path.is_file():
                members["figures/source/" + path.name] = path.read_bytes()
    inputs = include_inputs(source, raw, members)
    fallback = (
        "Required TeX input files are included in this archive.\n"
        "Keep the extracted directory structure when compiling.\n"
        "The TeX download alone requires these companion input files.\n"
        if inputs else
        "No companion TeX input files are required by this manuscript.\n"
    )
    members["README.txt"] = (
        "Extract this archive, then compile product RMT.tex from its directory\n"
        "with a current LaTeX installation including TikZ.\n"
        "The external vector PDF figures are in figures/.\n"
        + fallback +
        "The website uses matching SVG artwork. Source code is in figures/source/.\n"
        "The website PDF is compiled from the matching author manuscript.\n"
        "This archive contains the exact current online TeX, with reversible\n"
        "Lean navigation annotations added to the author source.\n"
    ).encode("utf-8")
    downloads = SITE / "dist/downloads"
    downloads.mkdir(parents=True, exist_ok=True)
    (downloads / "product-RMT.tex").write_bytes(raw)
    target = downloads / "product-RMT-source.zip"
    with ZipFile(target, "w", ZIP_DEFLATED) as z:
        for name, content in members.items():
            z.writestr(name, content)
    with ZipFile(target) as z:
        if z.testzip() is not None or z.read("product RMT.tex") != raw:
            raise ValueError("Source package validation failed")
        if any(z.read(name) != content for name, content in members.items()):
            raise ValueError("Source package member differs from current asset")
    receipt = {"status": "passed", "texSha256": digest,
               "archiveSha256": hashlib.sha256(target.read_bytes()).hexdigest(),
               "members": {name: hashlib.sha256(content).hexdigest() for name, content in members.items()},
               "requiredTexInputs": inputs,
               "sameSourceAsRenderedPaper": True}
    (SITE / "qa/manuscript-downloads.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    return {"status": "passed", "memberCount": len(members), "sourceSha256": digest}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source", type=Path, required=True)
    print(json.dumps(package(ap.parse_args().source), indent=2))
