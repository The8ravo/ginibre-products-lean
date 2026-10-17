"""Build the Ginibre revision figures with genuine TeX mathematical typography.

Each author supplies a self-contained TikZ body and captions.json in a sibling
figures-* directory.  This script compiles only standalone figures, converts the
PDF vector outlines to SVG, and embeds the identical source body in the article
fallback.  No manuscript or website files are modified.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

HERE = Path(__file__).resolve().parent
REVISION = HERE.parent
SLUGS = (
    "trace-word", "wick-gluing", "polygon-gluing", "ribbon-corners",
    "reduction", "marked-reduced", "fuss-catalan", "corner-factors",
    "chain-decoration",
)
DEFAULT_TEXBIN = Path(r"C:\texlive\2023\bin\windows")
COLORS = r"""\definecolor{ginibreBlue}{HTML}{2563A6}
\definecolor{ginibreTeal}{HTML}{087F8C}
\definecolor{ginibreGold}{HTML}{BE8A25}
\definecolor{ginibreInk}{HTML}{263747}
\definecolor{ginibreMuted}{HTML}{657786}
\definecolor{ginibrePale}{HTML}{EEF4F8}
"""
PREAMBLE = r"""\documentclass[border=4pt,10pt]{standalone}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage{amsmath,amssymb}
\usepackage{tikz}
""" + COLORS


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args: list[str | Path], *, cwd: Path | None = None) -> str:
    command = [str(item) for item in args]
    result = subprocess.run(command, cwd=cwd, capture_output=True, timeout=120)
    output = (result.stdout + result.stderr).decode("utf-8", errors="replace")
    if result.returncode:
        raise RuntimeError(f"Command failed ({result.returncode}): {command!r}\n{output[-8000:]}")
    return output


def executable(name: str, texbin: Path) -> Path:
    candidate = texbin / f"{name}.exe"
    if candidate.is_file():
        return candidate
    found = shutil.which(name)
    if found:
        return Path(found)
    raise FileNotFoundError(f"Required executable is unavailable: {name}")


def source_paths(source_dir: Path | None) -> list[Path]:
    if source_dir:
        return sorted(source_dir.glob("*.tikz"))
    if any(HERE.glob("*.tikz")):
        return sorted(HERE.glob("*.tikz"))
    return sorted(REVISION.glob("figures-*/*.tikz"))


def sources(source_dir: Path | None) -> dict[str, Path]:
    result: dict[str, Path] = {}
    for source in source_paths(source_dir):
        if source.stem in SLUGS:
            if source.stem in result:
                raise ValueError(f"Duplicate figure source for {source.stem}")
            result[source.stem] = source
    return result


def metadata(source_dir: Path | None) -> dict[str, dict]:
    result: dict[str, dict] = {}
    if source_dir:
        paths = [source_dir / "captions.json"]
    elif (HERE / "captions.json").is_file():
        paths = [HERE / "captions.json"]
    else:
        paths = sorted(REVISION.glob("figures-*/captions.json"))
    for path in paths:
        if not path.is_file():
            continue
        data = json.loads(path.read_text(encoding="utf-8-sig"))
        if isinstance(data, dict) and "figures" in data:
            data = data["figures"]
        if isinstance(data, dict):
            entries = [dict(value, slug=key) for key, value in data.items()]
        else:
            entries = data
        for entry in entries:
            slug = entry["slug"]
            if slug in result:
                raise ValueError(f"Duplicate caption for {slug}")
            result[slug] = entry
    return result


def inspect_pdf(pdf: Path, pdfinfo: Path, pdffonts: Path) -> dict:
    info = run([pdfinfo, pdf])
    match = re.search(r"Page size:\s*([\d.]+) x ([\d.]+) pts", info)
    if not match:
        raise ValueError(f"No page-size record in pdfinfo output for {pdf.name}")
    width, height = map(float, match.groups())
    if width > 478.01:  # Maximum content width 470pt plus two 4pt borders.
        raise ValueError(f"Figure {pdf.name} is too wide: {width} pt including border")
    if "Pages:           1" not in info and not re.search(r"Pages:\s+1\s", info):
        raise ValueError(f"Figure {pdf.name} must have exactly one page")
    font_report = run([pdffonts, pdf])
    fonts = []
    for line in font_report.splitlines()[2:]:
        fields = line.split()
        if not fields:
            continue
        fonts.append(fields[0])
        if not re.search(r"\byes\s+yes\s+(?:yes|no)\s+\d+\s+\d+\s*$", line):
            raise ValueError(f"Font is not embedded and subsetted in {pdf.name}: {line}")
    if not fonts:
        raise ValueError(f"No genuine TeX font in {pdf.name}")
    if not any(re.search(r"(?:LMMI|LMSY|LMRoman|CMMI|CMSY)", name, re.I) for name in fonts):
        raise ValueError(f"Missing identifiable TeX fonts in {pdf.name}: {fonts}")
    return {"width_pt": width, "height_pt": height, "page_count": 1,
            "pdf_fonts": fonts, "all_fonts_embedded_and_subsetted": True}


def inspect_svg(svg: Path) -> dict:
    root = ET.fromstring(svg.read_bytes())
    tags = [node.tag.rsplit("}", 1)[-1] for node in root.iter()]
    if "image" in tags or "foreignObject" in tags or "text" in tags:
        raise ValueError(f"SVG {svg.name} contains raster, foreign content, or non-outlined text")
    path_count, glyph_count = tags.count("path"), tags.count("symbol")
    if not path_count or not glyph_count or "use" not in tags:
        raise ValueError(f"SVG {svg.name} lacks the expected TeX glyph outline structure")
    return {"svg_paths": path_count, "svg_glyph_symbols": glyph_count,
            "svg_text_elements": 0, "svg_raster_images": 0,
            "viewBox": root.attrib.get("viewBox")}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("slugs", nargs="*", choices=SLUGS)
    parser.add_argument("--available", action="store_true", help="Build only source bodies already present")
    parser.add_argument("--texbin", type=Path, default=DEFAULT_TEXBIN)
    parser.add_argument("--source-dir", type=Path, help="Flat directory containing the nine .tikz bodies and captions.json")
    parser.add_argument("--no-preview", action="store_true")
    parser.add_argument("--reuse-unchanged", action="store_true", help="Reuse hash-verified unchanged PDFs/SVGs while regenerating the complete manifest and fallbacks")
    options = parser.parse_args()
    found, captions = sources(options.source_dir), metadata(options.source_dir)
    selected = list(options.slugs) if options.slugs else list(SLUGS)
    missing = [slug for slug in selected if slug not in found]
    if missing and not options.available:
        raise FileNotFoundError(f"Figure bodies not yet supplied: {', '.join(missing)}")
    selected = [slug for slug in selected if slug in found]
    if not selected:
        print("No supplied figure source bodies yet; no outputs written.")
        return 0
    complete = set(selected) == set(SLUGS)
    if complete:
        no_caption = [slug for slug in selected if not captions.get(slug, {}).get("caption_tex") or not captions.get(slug, {}).get("alt")]
        if no_caption:
            raise ValueError(f"Final figures need caption_tex and alt metadata: {', '.join(no_caption)}")
        for slug in selected:
            if "$" in captions[slug]["caption_tex"]:
                raise ValueError(f"Caption {slug} must use \\( ... \\) delimiters for the manuscript/web parser")
    pdflatex = executable("pdflatex", options.texbin)
    pdftocairo = executable("pdftocairo", options.texbin)
    pdfinfo = executable("pdfinfo", options.texbin)
    pdffonts = executable("pdffonts", options.texbin)
    pdftoppm = None if options.no_preview else executable("pdftoppm", options.texbin)
    output = HERE / "output"
    previous_path = HERE / "manifest.json"
    previous = {}
    preamble_sha256 = hashlib.sha256(PREAMBLE.encode("utf-8")).hexdigest()
    if options.reuse_unchanged and previous_path.is_file():
        previous_data = json.loads(previous_path.read_text(encoding="utf-8"))
        if (previous_data.get("complete")
                and previous_data.get("preamble_sha256", preamble_sha256) == preamble_sha256):
            previous = {record["slug"]: record for record in previous_data["figures"]}
    for directory in ("pdf", "svg", "tikz", "png", "source"):
        (output / directory).mkdir(parents=True, exist_ok=True)
    records, fallbacks = [], []
    for slug in selected:
        source = found[slug]
        body = source.read_text(encoding="utf-8-sig").strip() + "\n"
        if "\\begin{document}" in body or "\\documentclass" in body:
            raise ValueError(f"Expected a TikZ body, not a standalone document: {source}")
        if "\\begin{tikzpicture}" not in body or "\\end{tikzpicture}" not in body:
            raise ValueError(f"Missing TikZ picture in {source}")
        if body.count("$") % 2:
            raise ValueError(f"Unbalanced math-dollar count in {source}")
        pdf = output / "pdf" / f"{slug}.pdf"
        svg = output / "svg" / f"{slug}.svg"
        tikz = output / "tikz" / f"{slug}.tikz"
        prior = previous.get(slug, {})
        reuse = (prior.get("source_sha256") == sha(source)
                 and pdf.is_file() and svg.is_file() and tikz.is_file()
                 and prior.get("pdf_sha256") == sha(pdf)
                 and prior.get("svg_sha256") == sha(svg)
                 and tikz.read_text(encoding="utf-8") == body)
        if not reuse:
            work = HERE / "work" / slug
            work.mkdir(parents=True, exist_ok=True)
            wrapper = work / f"{slug}.tex"
            wrapper.write_text(PREAMBLE + "\\begin{document}\n" + body + "\\end{document}\n", encoding="utf-8", newline="\n")
            run([pdflatex, "-interaction=nonstopmode", "-halt-on-error", "-no-shell-escape", wrapper.name], cwd=work)
            log = wrapper.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
            warning_lines = [line.strip() for line in log.splitlines() if "Overfull" in line or "Missing character" in line or "LaTeX Warning" in line]
            if warning_lines:
                raise ValueError(f"TeX warnings in {slug}: {warning_lines}")
            shutil.copyfile(wrapper.with_suffix(".pdf"), pdf)
            tikz.write_text(body, encoding="utf-8", newline="\n")
            run([pdftocairo, "-svg", pdf, svg])
        pdf_qa = inspect_pdf(pdf, pdfinfo, pdffonts)
        svg_qa = inspect_svg(svg)
        if pdftoppm and (not reuse or not (output / "png" / f"{slug}.png").is_file()):
            run([pdftoppm, "-png", "-r", "150", "-singlefile", pdf, output / "png" / slug])
        caption = captions.get(slug, {})
        record = dict(caption)
        record.update({"slug": slug, "label": caption.get("label", f"fig:{slug}"),
                       "pdf": f"output/pdf/{slug}.pdf", "svg": f"output/svg/{slug}.svg",
                       "tikz": f"output/tikz/{slug}.tikz", "source": f"output/source/{slug}.tikz",
                       "source_sha256": sha(source), "pdf_sha256": sha(pdf), "svg_sha256": sha(svg),
                       "fallback_body_sha256": sha(tikz), "math_typesetting": "pdflatex/lmodern outlines, identically sourced native TikZ fallback",
                       "original_vector_artwork": True, **pdf_qa, **svg_qa})
        records.append(record)
        shutil.copyfile(source, output / "source" / source.name)
        # Parameter markers in a literal TikZ style or local macro must survive
        # the outer macro definition. Doubling is TeX lexical quoting only.
        embedded_body = body.replace("#", "##")
        # Suppress wrapper whitespace so the native figure's crop is exactly
        # the PDF crop, rather than adding interword spaces beside the picture.
        local_colors = COLORS.replace("\n", "%\n")
        fallbacks.append("\\expandafter\\def\\csname ginibreFigure@" + slug + "\\endcsname{%\n\\begingroup%\n" + local_colors + embedded_body.rstrip() + "%\n\\endgroup%\n}\n")
        verb = "Reused" if reuse else "Built"
        print(f"{verb} {slug}: {pdf_qa['width_pt']} x {pdf_qa['height_pt']} pt; {svg_qa['svg_glyph_symbols']} TeX glyph outlines")
    suffix = "" if complete else ".partial"
    fallback = output / "tikz" / f"embedded-figures{suffix}.tex"
    fallback.write_text("% Generated by build_figures.py; exact native TikZ bodies used for figure PDFs.\n" + "\n".join(fallbacks), encoding="utf-8", newline="\n")
    manifest = {"source": "build_figures.py", "figure_count": len(records),
                "preamble_sha256": preamble_sha256,
                "complete": complete, "font_pipeline": "TikZ -> pdflatex PDF with embedded Latin Modern fonts -> pdftocairo SVG outlines",
                "native_tikz_fallback": f"output/tikz/embedded-figures{suffix}.tex", "figures": records}
    (HERE / f"manifest{suffix}.json").write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
    source_captions = [captions[slug] for slug in selected if slug in captions]
    (output / "source" / "captions.json").write_text(json.dumps(source_captions, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
    shutil.copyfile(Path(__file__).resolve(), output / "source" / "build_figures.py")
    readme = HERE / "README.md"
    if readme.is_file():
        shutil.copyfile(readme, output / "source" / readme.name)
    return 0


if __name__ == "__main__":
    sys.exit(main())
