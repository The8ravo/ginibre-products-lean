#!/usr/bin/env python3
"""Convert the supplied Ginibre manuscript to audited, safely escaped content.

Standard library only. The original manuscript and all Lean files are read-only.
This is deliberately a parser for this article's actual LaTeX grammar, not a
claim to implement arbitrary TeX. Unrecognized constructs are retained visibly
and reported. Equation and shared theorem counters follow the preamble.
"""

from __future__ import annotations

import argparse
import bisect
import hashlib
import html
import json
from pathlib import Path, PurePosixPath
import re
import sys
import unicodedata
from urllib.parse import quote, urlparse

from navigation_links import indexed_navigation, linked_math, load_navigation


SCRIPT_DIR = Path(__file__).resolve().parent
SITE_DIR = SCRIPT_DIR.parent


def discover_default_inputs(site_dir: Path = SITE_DIR, home_dir: Path | None = None):
    """Prefer a relocatable repository; recognize the current staging layout.

    A clone's ``website/scripts`` therefore uses that clone's manuscript and
    Lean sources. The Desktop fallback is gated by a real staging checkout,
    so an incomplete clone never silently reads an unrelated Desktop paper.
    """
    ancestors = list(site_dir.resolve().parents)
    for ancestor in ancestors:
        tex = ancestor / "product RMT.tex"
        if tex.is_file() and (ancestor / "GinibreProducts" / "Main" / "Theorem.lean").is_file():
            return tex, ancestor, "repository"
    for ancestor in ancestors:
        stage = ancestor / "work" / "GinibreProducts"
        if not (stage / "GinibreProducts" / "Main" / "Theorem.lean").is_file():
            continue
        candidates = [stage / "product RMT.tex", ancestor / "product RMT.tex",
                      (home_dir or Path.home()) / "Desktop" / "product RMT" / "product RMT.tex"]
        tex = next((candidate for candidate in candidates if candidate.is_file()), None)
        if tex is not None:
            return tex, stage, "staging"
    return None, None, "explicit-paths-required"


DEFAULT_TEX, DEFAULT_LEAN, DEFAULT_LAYOUT = discover_default_inputs()
STATEMENTS = {"theorem", "proposition", "lemma", "definition", "corollary", "remark"}
MATH_ENVS = {"equation", "equation*", "align", "align*", "gather", "gather*"}
LAYOUT_COMMANDS = {"maketitle", "hfill", "noindent", "medskip", "smallskip", "bigskip", "phantomsection", "FloatBarrier"}


def appendix_letter(number: int) -> str:
    """Use TeX's alphabetic section counter, without losing document order."""
    if number < 1:
        return "0"
    letters = ""
    while number:
        number, remainder = divmod(number - 1, 26)
        letters = chr(65 + remainder) + letters
    return letters


def load_figure_manifest(path: Path) -> dict[str, dict]:
    """Read only registered assets; never derive an image URL from TeX input."""
    if not path.is_file():
        return {}
    manifest = json.loads(path.read_text(encoding="utf-8"))
    entries = manifest.get("figures", manifest) if isinstance(manifest, dict) else manifest
    if isinstance(entries, list):
        entries = {entry["slug"]: entry for entry in entries}
    if not isinstance(entries, dict) or any(not isinstance(item, dict) for item in entries.values()):
        raise ValueError("The figure manifest must contain a mapping of slugs to assets")
    return entries


def safe_figure_path(value: str, suffix: str) -> str:
    """Accept portable local figure paths, without schemes or path traversal."""
    if not isinstance(value, str) or not re.fullmatch(r"figures/[A-Za-z0-9_./-]+", value):
        raise ValueError("A registered figure path must be relative to figures/")
    path = PurePosixPath(value)
    if any(part in {".", ".."} for part in value.split("/")) or "//" in value or path.suffix.lower() != suffix:
        raise ValueError("A registered figure path has an unsafe path or file type")
    return path.as_posix()


def strip_comments(text: str) -> str:
    """Keep every source offset and newline while removing TeX comments."""
    out = list(text)
    for i, ch in enumerate(text):
        if ch != "%":
            continue
        slash_count = 0
        j = i - 1
        while j >= 0 and text[j] == "\\":
            slash_count += 1
            j -= 1
        if slash_count % 2:
            continue
        j = i
        while j < len(text) and text[j] != "\n":
            out[j] = " "
            j += 1
    return "".join(out)


def command_at(text: str, i: int) -> tuple[str, int]:
    match = re.match(r"\\([A-Za-z]+\*?|.)", text[i:], re.S)
    if not match:
        return "", i + 1
    return match.group(1), i + len(match.group())


def inline_math_at(text: str, start: int, end: int) -> tuple[str, int] | None:
    if text.startswith(r"\(", start):
        stop = text.find(r"\)", start + 2, end)
        if stop >= 0:
            return text[start + 2:stop], stop + 2
    elif text[start] == "$":
        match = re.match(r"(?:[^$\\]|\\[\s\S])*\$", text[start + 1:end])
        if match:
            return match[0][:-1], start + 1 + match.end()
    else:
        return None
    raise ValueError("Unclosed inline math")


def skip_space(text: str, i: int) -> int:
    while i < len(text) and text[i].isspace():
        i += 1
    return i


def group_at(text: str, i: int, opening: str = "{", closing: str = "}") -> tuple[str, int, int]:
    i = skip_space(text, i)
    if i >= len(text) or text[i] != opening:
        raise ValueError(f"Expected {opening!r} at offset {i}: {text[i:i + 60]!r}")
    start = i + 1
    depth = 1
    i += 1
    brace_depth = 0
    while i < len(text):
        if text[i] == "\\":
            _, i = command_at(text, i)
            continue
        if opening == "[":
            if text[i] == "{":
                brace_depth += 1
            elif text[i] == "}":
                brace_depth -= 1
        if brace_depth == 0:
            if text[i] == opening:
                depth += 1
            elif text[i] == closing:
                depth -= 1
                if depth == 0:
                    return text[start:i], i + 1, start
        i += 1
    raise ValueError(f"Unclosed {opening!r} group at offset {start - 1}")


def math_macros(preamble: str) -> dict[str, str]:
    macros = {}
    for match in re.finditer(r"^\s*\\(newcommand|DeclareMathOperator)\{\\([A-Za-z]+)\}\s*(?=\{)", preamble, re.M):
        declaration, name = match.groups()
        body, _, _ = group_at(preamble, match.end())
        macros[name] = r"\operatorname{" + body + "}" if declaration == "DeclareMathOperator" else body
    return macros


def plain_text(value: str) -> str:
    value = re.sub(r"\\(?:emph|textit|textbf|textrm)\{([^{}]*)\}", r"\1", value)
    value = value.replace("~", " ").replace("--", "–")
    return re.sub(r"\s+", " ", value).strip()


class PaperParser:
    def __init__(self, original: str, figure_manifest: dict[str, dict] | None = None,
                 asset_root: Path | None = None):
        self.original = original
        self.text = strip_comments(original)
        self.math_macros = math_macros(self.text.split(r"\begin{document}", 1)[0])
        self.newlines = [i for i, ch in enumerate(original) if ch == "\n"]
        self.nodes: list[dict] = []
        self.bindings: dict[str, dict] = {}
        self.label_lines: dict[str, int] = {}
        self.diagnostics: list[dict] = []
        self.references: list[dict] = []
        self.citations: list[dict] = []
        self.lean_annotations: list[dict] = []
        self.equation_annotations: list[dict] = []
        self.bibliography: list[dict] = []
        self.figure_manifest = (load_figure_manifest(SCRIPT_DIR / "figure_manifest.json")
                                if figure_manifest is None else figure_manifest)
        self.asset_root = asset_root or SITE_DIR / "dist"
        self.section = 0
        self.section_index = 0
        self.appendix = False
        self.subsection = 0
        self.subsubsection = 0
        self.equation = 0
        self.theorem = 0
        self.figure = 0
        self.current_target: dict | None = None
        self.latest_statement: dict | None = None
        self.latest_headings: dict[int, dict] = {}
        self.seen_inline_diagnostics: set[tuple[int, str]] = set()

    def line(self, offset: int) -> int:
        return bisect.bisect_left(self.newlines, offset) + 1

    def report(self, code: str, message: str, offset: int, severity: str = "warning") -> None:
        item = {"code": code, "message": message, "line": self.line(offset), "severity": severity}
        if item not in self.diagnostics:
            self.diagnostics.append(item)

    def node(self, kind: str, start: int, end: int, **fields) -> dict:
        result = {"kind": kind, "_uid": len(self.nodes) + 1, "_start": start, "_end": end,
                  "sectionIndex": self.section_index, "labels": [], **fields}
        self.nodes.append(result)
        return result

    def section_number(self) -> str:
        return appendix_letter(self.section) if self.appendix else str(self.section)

    def figure_asset(self, slug: str | None, source: str | None, labels: list[str], offset: int) -> dict | None:
        if slug is None and source is not None:
            candidates = []
            for key, entry in self.figure_manifest.items():
                aliases = [entry.get("pdf"), entry.get("source"), entry.get("src"), *entry.get("sources", [])]
                if source in aliases:
                    candidates.append(key)
            if len(candidates) == 1:
                slug = candidates[0]
            elif len(candidates) > 1:
                self.report("ambiguous-figure-asset", f"More than one registered asset matches {source!r}", offset, "error")
                return None
        if slug is None and source is None:
            candidates = [label.removeprefix("fig:") for label in labels
                          if label.removeprefix("fig:") in self.figure_manifest]
            if len(set(candidates)) == 1:
                slug = candidates[0]
        entry = self.figure_manifest.get(slug or "")
        if not entry:
            self.report("unregistered-figure", f"No registered website asset for {slug or source or labels!r}", offset, "error")
            return None
        try:
            if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", slug or ""):
                raise ValueError("The figure slug must use lowercase words separated by hyphens")
            src = safe_figure_path(entry.get("src", ""), ".svg")
            registered_root = (self.asset_root / "figures").resolve()
            asset_path = (self.asset_root / src).resolve()
            if not registered_root.is_relative_to(self.asset_root.resolve()) or not asset_path.is_relative_to(registered_root):
                raise ValueError("The resolved figure asset leaves the registered figures directory")
            if not asset_path.is_file():
                raise ValueError("The registered SVG file does not exist")
            alt = entry.get("alt", "")
            if not isinstance(alt, str) or not alt.strip():
                raise ValueError("The registered figure needs nonempty alternative text")
        except ValueError as error:
            self.report("unsafe-or-missing-figure-asset", f"{slug!r}: {error}", offset, "error")
            return None
        return {"slug": slug, "src": src, "alt": alt.strip()}

    def parse_figure(self, start: int, body_start: int, body_end: int, end: int) -> dict:
        self.figure += 1
        result = self.node("figure", start, end, number=str(self.figure), caption="", captionOffset=body_start,
                           asset=None, tex=self.text[start:end])
        labels: list[tuple[str, int]] = []
        slug = source = None
        image_count = caption_count = 0
        i = body_start
        while i < body_end:
            i = skip_space(self.text, i)
            if i >= body_end:
                break
            if self.text[i] != "\\":
                stop = self.text.find("\\", i, body_end)
                stop = body_end if stop < 0 else stop
                self.report("unsupported-figure-content", "Unexpected figure content retained in source", i, "error")
                i = stop
                continue
            cmd, stop = command_at(self.text, i)
            if cmd == "paperfigure":
                slug, stop, _ = group_at(self.text, stop)
                image_count += 1
            elif cmd == "LocalColorSumsFigure":
                slug = "vertex-matrix"
                image_count += 1
            elif cmd in {"includegraphics", "includegraphics*"}:
                pos = skip_space(self.text, stop)
                if pos < body_end and self.text[pos] == "[":
                    _, stop, _ = group_at(self.text, pos, "[", "]")
                source, stop, _ = group_at(self.text, stop)
                image_count += 1
            elif cmd == "caption":
                pos = skip_space(self.text, stop)
                if pos < body_end and self.text[pos] == "[":
                    _, stop, _ = group_at(self.text, pos, "[", "]")
                caption, stop, caption_start = group_at(self.text, stop)
                caption_count += 1
                if caption_count == 1:
                    result["caption"] = caption
                    result["captionOffset"] = caption_start
                for match in re.finditer(r"\\label\s*\{([^{}]+)\}", caption):
                    labels.append((match.group(1), caption_start + match.start()))
            elif cmd == "label":
                label, stop, _ = group_at(self.text, stop)
                labels.append((label, i))
            elif cmd == "begin":
                env, native_start, _ = group_at(self.text, stop)
                _, stop = self.environment_end(env, native_start, body_end)
                if env != "tikzpicture":
                    self.report("unsupported-figure-environment", f"Unsupported figure environment {env!r}", i, "error")
                image_count += 1
            elif cmd not in LAYOUT_COMMANDS | {"centering"}:
                self.report("unsupported-figure-command", f"Unsupported figure command \\{cmd}", i, "error")
            i = stop
        if image_count != 1:
            self.report("figure-image-count", f"Expected exactly one registered image; found {image_count}", start, "error")
        if caption_count != 1:
            self.report("figure-caption-count", f"Expected exactly one caption; found {caption_count}", start, "error")
        self.current_target = result
        for label, offset in labels:
            self.bind(label, result, offset)
        result["asset"] = self.figure_asset(slug, source, result["labels"], start)
        return result

    def bind(self, label: str, target: dict | None, offset: int) -> None:
        if label in self.bindings:
            self.report("duplicate-label", f"Duplicate source label {label!r}", offset, "error")
            return
        if target is None:
            self.report("label-without-counter", f"No counter target for {label!r}", offset, "error")
            return
        target["labels"].append(label)
        self.bindings[label] = target
        self.label_lines[label] = self.line(offset)

    def environment_end(self, env: str, body_start: int, end: int) -> tuple[int, int]:
        stack = [env]
        pattern = re.compile(r"\\(begin|end)\s*\{([^{}]+)\}")
        for match in pattern.finditer(self.text, body_start, end):
            action, name = match.groups()
            if action == "begin":
                stack.append(name)
            else:
                if not stack or stack[-1] != name:
                    raise ValueError(f"Mismatched environment {name!r} on line {self.line(match.start())}")
                stack.pop()
                if not stack:
                    return match.start(), match.end()
        raise ValueError(f"Unclosed environment {env!r} on line {self.line(body_start)}")

    def split_math_rows(self, body: str) -> list[tuple[str, int]]:
        rows, start, i, depth = [], 0, 0, 0
        envs: list[str] = []
        while i < len(body):
            if body[i] == "\\":
                cmd, stop = command_at(body, i)
                if cmd in {"begin", "end"}:
                    name, stop, _ = group_at(body, stop)
                    if cmd == "begin":
                        envs.append(name)
                    elif envs and envs[-1] == name:
                        envs.pop()
                    i = stop
                    continue
                if cmd == "\\" and depth == 0 and not envs:
                    rows.append((body[start:i], start))
                    i = stop
                    if i < len(body) and body[i] == "[":
                        _, i, _ = group_at(body, i, "[", "]")
                    start = i
                    continue
                i = stop
                continue
            if body[i] == "{":
                depth += 1
            elif body[i] == "}":
                depth -= 1
            i += 1
        if body[start:].strip():
            rows.append((body[start:], start))
        return rows

    def math_node(self, env: str, start: int, body_start: int, body_end: int, end: int) -> dict:
        body = self.text[body_start:body_end]
        result = self.node("math", start, end, environment=env, tex=body, rows=[])
        pieces = self.split_math_rows(body) if env.startswith(("align", "gather")) else [(body, 0)]
        for raw, relative in pieces:
            row_start = body_start + relative
            numbered = env in {"equation", "align", "gather"} and not re.search(r"\\(?:notag|nonumber)\b", raw)
            number = None
            if numbered:
                self.equation += 1
                number = f"{self.section_number()}.{self.equation}"
            row = self.node("equation" if numbered else "display", row_start, row_start + len(raw),
                            number=number, tex=raw, aligned=env.startswith("align"))
            if numbered:
                self.current_target = row
            for label in re.finditer(r"\\label\s*\{([^{}]+)\}", raw):
                self.bind(label.group(1), self.current_target, row_start + label.start())
            row["tex"] = re.sub(r"\\label\s*\{[^{}]+\}|\\(?:notag|nonumber)\b", "", raw).strip()
            result["rows"].append(row)
        return result

    def parse_bibliography(self, start: int, body_start: int, body_end: int, end: int) -> dict:
        body = self.text[body_start:body_end]
        markers = list(re.finditer(r"\\bibitem\s*(?:\[([^\]]+)\])?\s*\{([^{}]+)\}", body))
        items = []
        for i, marker in enumerate(markers):
            stop = markers[i + 1].start() if i + 1 < len(markers) else len(body)
            key = marker.group(2)
            entry = {"key": key, "label": marker.group(1) or str(i + 1), "id": "cite-" + key,
                     "tex": body[marker.end():stop].strip(), "source": {"line": self.line(body_start + marker.start())}}
            self.bibliography.append(entry)
            items.append(entry)
        return self.node("bibliography", start, end, items=items, id="references")

    def parse_flow(self, start: int, end: int) -> list[dict]:
        nodes: list[dict] = []
        buffer: list[str] = []
        paragraph_start = start
        i = start

        def flush(stop: int) -> None:
            nonlocal buffer
            value = "".join(buffer).strip()
            if value and re.sub(r"\\(?:noindent|medskip|smallskip|bigskip)\b|\s+", "", value):
                nodes.append(self.node("paragraph", paragraph_start, stop, text=value))
            buffer = []

        while i < end:
            blank = re.match(r"\r?\n[ \t]*\r?\n(?:[ \t]*\r?\n)*", self.text[i:end])
            if blank:
                flush(i)
                i += len(blank.group())
                paragraph_start = i
                continue
            inline = inline_math_at(self.text, i, end)
            if inline:
                _, stop = inline
                buffer.append(self.text[i:stop])
                i = stop
                continue
            if self.text.startswith(r"\[", i):
                flush(i)
                stop = self.text.find(r"\]", i + 2, end)
                if stop < 0:
                    raise ValueError(f"Unclosed display math on line {self.line(i)}")
                nodes.append(self.math_node("display", i, i + 2, stop, stop + 2))
                i = stop + 2
                paragraph_start = i
                continue
            if self.text[i] != "\\":
                buffer.append(self.text[i])
                i += 1
                continue
            cmd, cmd_end = command_at(self.text, i)
            if cmd == "par":
                flush(i)
                i = paragraph_start = cmd_end
                continue
            if cmd == "appendix":
                flush(i)
                if self.appendix:
                    self.report("repeated-appendix", "The appendix counter was reset more than once", i, "error")
                self.appendix = True
                self.section = self.subsection = self.subsubsection = self.equation = self.theorem = 0
                self.current_target = self.latest_statement = None
                self.latest_headings.clear()
                i = cmd_end
                paragraph_start = i
                continue
            if cmd in {"paragraph", "paragraph*"}:
                flush(i)
                title, stop, _ = group_at(self.text, cmd_end)
                parent = next((self.latest_headings[level] for level in (3, 2, 1)
                               if level in self.latest_headings), {})
                # Article's default secnumdepth leaves paragraph headings unnumbered.
                # Give their web labels an explicit target instead of the prior equation.
                node = self.node("heading", i, stop, title=title, level=4, number=None,
                                 starred=True, appendix=self.appendix, _parentUid=parent.get("_uid"))
                nodes.append(node)
                self.latest_headings[4] = self.current_target = node
                i = stop
                paragraph_start = i
                continue
            if cmd in {"section", "section*", "subsection", "subsection*", "subsubsection", "subsubsection*"}:
                flush(i)
                title, stop, _ = group_at(self.text, cmd_end)
                level = {"section": 1, "subsection": 2, "subsubsection": 3}[cmd.rstrip("*")]
                starred = cmd.endswith("*")
                if level == 1:
                    self.section_index += 1
                if not starred:
                    if level == 1:
                        self.section += 1
                        self.subsection = self.subsubsection = self.equation = self.theorem = 0
                    elif level == 2:
                        self.subsection += 1
                        self.subsubsection = 0
                    else:
                        self.subsubsection += 1
                numbers = [self.section_number(), self.subsection, self.subsubsection]
                number = None if starred else ".".join(str(n) for n in numbers[:level])
                node = self.node("heading", i, stop, title=title, level=level, number=number, starred=starred, appendix=self.appendix,
                                 _parentUid=self.latest_headings.get(level - 1, {}).get("_uid"))
                nodes.append(node)
                self.latest_headings[level] = node
                for deeper in list(self.latest_headings):
                    if deeper > level:
                        self.latest_headings.pop(deeper)
                if not starred:
                    self.current_target = node
                i = stop
                paragraph_start = i
                continue
            if cmd == "label":
                label, stop, _ = group_at(self.text, cmd_end)
                self.bind(label, self.current_target, i)
                i = stop
                continue
            if cmd == "leanequation":
                flush(i)
                label, stop, _ = group_at(self.text, cmd_end)
                self.equation_annotations.append({"label": label, "line": self.line(i)})
                i = stop
                paragraph_start = i
                continue
            if cmd == "leanref":
                flush(i)
                qualified_name, stop, _ = group_at(self.text, cmd_end)
                if self.latest_statement is None:
                    self.report("leanref-without-statement", "A Lean annotation has no preceding numbered statement", i, "error")
                else:
                    self.latest_statement.setdefault("_leanRefs", []).append(qualified_name.strip())
                    self.lean_annotations.append({"qualifiedName": qualified_name.strip(),
                                                  "statementUid": self.latest_statement["_uid"], "line": self.line(i)})
                i = stop
                paragraph_start = i
                continue
            if cmd == "begin":
                flush(i)
                env, body_start, _ = group_at(self.text, cmd_end)
                title = ""
                pos = skip_space(self.text, body_start)
                if env in STATEMENTS | {"proof", "figure", "figure*"} and pos < end and self.text[pos] == "[":
                    title, body_start, _ = group_at(self.text, pos, "[", "]")
                elif env == "thebibliography":
                    _, body_start, _ = group_at(self.text, body_start)
                body_end, stop = self.environment_end(env, body_start, end)
                if env in MATH_ENVS:
                    nodes.append(self.math_node(env, i, body_start, body_end, stop))
                elif env in {"figure", "figure*"}:
                    nodes.append(self.parse_figure(i, body_start, body_end, stop))
                elif env in STATEMENTS:
                    self.theorem += 1
                    node = self.node("statement", i, stop, statementKind=env, title=title,
                                     number=f"{self.section_number()}.{self.theorem}", children=[])
                    self.current_target = self.latest_statement = node
                    node["children"] = self.parse_flow(body_start, body_end)
                    nodes.append(node)
                elif env == "proof":
                    node = self.node("proof", i, stop, title=title or "Proof", children=[],
                                     _candidateStatementUid=(self.latest_statement or {}).get("_uid"))
                    node["children"] = self.parse_flow(body_start, body_end)
                    nodes.append(node)
                elif env in {"samepage", "quote"}:
                    nodes.extend(self.parse_flow(body_start, body_end))
                elif env == "abstract":
                    node = self.node("abstract", i, stop, children=self.parse_flow(body_start, body_end))
                    nodes.append(node)
                elif env in {"itemize", "enumerate"}:
                    body = self.text[body_start:body_end]
                    markers = list(re.finditer(r"\\item\b", body))
                    children = []
                    for j, marker in enumerate(markers):
                        item_end = body_start + (markers[j + 1].start() if j + 1 < len(markers) else len(body))
                        children.append(self.parse_flow(body_start + marker.end(), item_end))
                    nodes.append(self.node("list", i, stop, items=children, ordered=(env == "enumerate")))
                elif env == "thebibliography":
                    nodes.append(self.parse_bibliography(i, body_start, body_end, stop))
                else:
                    self.report("unsupported-environment", f"Environment {env!r} retained as literal TeX", i, "error")
                    nodes.append(self.node("unsupported", i, stop, tex=self.text[i:stop]))
                i = stop
                paragraph_start = i
                continue
            if cmd in LAYOUT_COMMANDS:
                i = cmd_end
                continue
            buffer.append(self.text[i:cmd_end])
            i = cmd_end
        flush(end)
        return nodes

    def parse(self) -> list[dict]:
        begin = re.search(r"\\begin\{document\}", self.text)
        finish = re.search(r"\\end\{document\}", self.text)
        if not begin or not finish:
            raise ValueError("The document environment is missing")
        self.document_range = (begin.end(), finish.start())
        root = self.parse_flow(*self.document_range)
        for node in self.nodes:
            if "id" not in node:
                if node["labels"]:
                    node["id"] = node["labels"][0]
                elif node["kind"] == "heading":
                    node["id"] = "section-" + (node["number"] or str(node["_uid"])).replace(".", "-")
                else:
                    node["id"] = f"paper-{node['kind']}-{node['_uid']:03d}"
            node["source"] = {"line": self.line(node["_start"]), "endLine": self.line(max(node["_start"], node["_end"] - 1))}
        self.uid_map = {node["_uid"]: node for node in self.nodes}
        self.label_map = {}
        for label, node in self.bindings.items():
            kind = node.get("statementKind", node["kind"])
            if kind == "heading":
                kind = {1: "section", 2: "subsection", 3: "subsubsection", 4: "paragraph"}[node["level"]]
            number = node.get("number")
            display = f"{kind.capitalize()} {number}" if kind in STATEMENTS | {"figure"} else (f"({number})" if kind == "equation" else str(number or node.get("title", label)))
            self.label_map[label] = {"id": node["id"], "kind": kind, "number": number,
                                     "display": display, "source": {"line": self.label_lines[label]}}
        for node in self.nodes:
            if node["kind"] == "proof":
                title_refs = re.findall(r"\\(?:eqref|ref)\{([^{}]+)\}", node["title"])
                explicit = next((self.bindings[key] for key in title_refs if key in self.bindings and self.bindings[key]["kind"] == "statement"), None)
                target = explicit or self.uid_map.get(node.get("_candidateStatementUid"))
                node["proofOf"] = target["id"] if target else None
                if target:
                    target.setdefault("proofIds", []).append(node["id"])
        return root

    def inline(self, value: str, source_offset: int = 0) -> str:
        out: list[str] = []
        i = 0
        while i < len(value):
            inline = inline_math_at(value, i, len(value))
            if inline:
                raw, stop = inline
                tex = self.math_tex(raw)
                out.append('<span class="math">' + html.escape(r"\(" + tex + r"\)") + "</span>")
                i = stop
                continue
            if value[i] == "\\":
                cmd, stop = command_at(value, i)
                if cmd in {'"', "'", "`", "^", "~", "=", ".", "H"}:
                    accent = {'"': "\u0308", "'": "\u0301", "`": "\u0300", "^": "\u0302", "~": "\u0303",
                              "=": "\u0304", ".": "\u0307", "H": "\u030b"}[cmd]
                    stop = skip_space(value, stop)
                    if stop < len(value) and value[stop] == "{":
                        letter, stop, _ = group_at(value, stop)
                    elif stop < len(value):
                        letter, stop = value[stop], stop + 1
                    else:
                        raise ValueError("Missing letter after a TeX text accent")
                    out.append(html.escape(unicodedata.normalize("NFC", letter + accent)))
                elif cmd in {"o", "O"}:
                    out.append("ø" if cmd == "o" else "Ø")
                elif cmd in {"emph", "textit", "textbf", "textrm"}:
                    inner, stop, inner_start = group_at(value, stop)
                    tag = "strong" if cmd == "textbf" else ("em" if cmd in {"emph", "textit"} else "span")
                    out.append(f"<{tag}>" + self.inline(inner, source_offset + inner_start) + f"</{tag}>")
                elif cmd in {"ref", "eqref"}:
                    key, stop, _ = group_at(value, stop)
                    target = self.label_map.get(key)
                    self.references.append({"label": key, "kind": cmd, "line": self.line(source_offset + i),
                                            "resolved": bool(target), "targetId": target["id"] if target else None})
                    if target:
                        number = target["number"] or target["display"]
                        text = f"({number})" if cmd == "eqref" else str(number)
                        out.append(f'<a class="paper-ref" data-label="{html.escape(key, quote=True)}" data-reference-kind="{html.escape(target["kind"], quote=True)}" href="#{quote(key)}">{html.escape(text)}</a>')
                    else:
                        self.report("unresolved-reference", f"Unknown label {key!r}", source_offset + i, "error")
                        out.append(html.escape("?? (" + key + ")"))
                elif cmd == "cite":
                    note = ""
                    pos = skip_space(value, stop)
                    if pos < len(value) and value[pos] == "[":
                        raw, stop, note_start = group_at(value, pos, "[", "]")
                        note = ", " + self.inline(raw, source_offset + note_start)
                    keys, stop, _ = group_at(value, stop)
                    links = []
                    for key in keys.split(","):
                        key = key.strip()
                        entry = next((b for b in self.bibliography if b["key"] == key), None)
                        self.citations.append({"key": key, "line": self.line(source_offset + i), "resolved": bool(entry)})
                        if entry:
                            links.append(f'<a class="paper-cite" href="#{quote(entry["id"])}">{html.escape(entry["label"])}</a>')
                        else:
                            self.report("unresolved-citation", f"Unknown bibliography key {key!r}", source_offset + i, "error")
                            links.append(html.escape(key))
                    out.append("[" + ", ".join(links) + note + "]")
                elif cmd in {"url", "href"}:
                    url, stop, _ = group_at(value, stop)
                    label = html.escape(url)
                    if cmd == "href":
                        raw, stop, label_start = group_at(value, stop)
                        label = self.inline(raw, source_offset + label_start)
                    if urlparse(url).scheme in {"https", "http"}:
                        out.append(f'<a href="{html.escape(url, quote=True)}" rel="noreferrer">{label}</a>')
                    else:
                        self.report("unsafe-url", "Link retained as text because its scheme is unsupported", source_offset + i, "error")
                        out.append(label)
                elif cmd == "label":
                    _, stop, _ = group_at(value, stop)
                elif cmd in LAYOUT_COMMANDS:
                    pass
                elif cmd == "newblock":
                    out.append(" ")
                elif cmd == "allowbreak":
                    out.append("<wbr>")
                elif cmd == "\\":
                    out.append("<br>")
                elif cmd in {"%", "&", "#", "_", "$", "{", "}"}:
                    out.append(html.escape(cmd))
                elif cmd in {" ", ",", ";", ":", "!"}:
                    out.append(" ")
                else:
                    marker = (source_offset + i, cmd)
                    if marker not in self.seen_inline_diagnostics:
                        self.seen_inline_diagnostics.add(marker)
                        self.report("unsupported-text-command", f"Command \\{cmd} retained literally", source_offset + i)
                    out.append('<span class="unsupported-tex">' + html.escape(value[i:stop]) + "</span>")
                i = stop
                continue
            if value[i] == "{":
                inner, stop, inner_start = group_at(value, i)
                out.append(self.inline(inner, source_offset + inner_start))
                i = stop
                continue
            stop = i + 1
            while stop < len(value) and value[stop] not in "\\{$":
                stop += 1
            text = re.sub(r"\s+", " ", value[i:stop])
            text = text.replace("---", "—").replace("--", "–").replace("``", "“").replace("''", "”").replace("~", "\u00a0")
            out.append(html.escape(text))
            i = stop
        return "".join(out)

    def math_tex(self, value: str) -> str:
        value = linked_math(value)
        value = re.sub(r"\\label\s*\{[^{}]+\}|\\(?:notag|nonumber)\b", "", value)
        value = re.sub(r"\\([A-Za-z]+)", lambda match: self.math_macros[match[1]] + " "
                       if match[1] in self.math_macros else match[0], value)
        def replace_ref(match: re.Match) -> str:
            key = match.group(2)
            target = self.label_map.get(key)
            if not target:
                self.report("unresolved-math-reference", f"Unknown math reference {key!r}", 0, "error")
                return r"\text{??}"
            number = target["number"] or target["display"]
            return r"\text{" + (f"({number})" if match.group(1) == "eqref" else str(number)) + "}"
        return re.sub(r"\\(eqref|ref)\s*\{([^{}]+)\}", replace_ref, value).strip()

    @staticmethod
    def aliases(node: dict) -> str:
        return "".join(f'<span class="paper-anchor" id="{html.escape(label, quote=True)}"></span>'
                       for label in node["labels"] if label != node["id"])

    def render(self, node: dict) -> str:
        kind = node["kind"]
        ident = html.escape(node["id"], quote=True)
        aliases = self.aliases(node)
        if kind == "paragraph":
            return f'<p id="{ident}">' + aliases + self.inline(node["text"], node["_start"]) + "</p>"
        if kind == "heading":
            tag = "h" + str(min(node["level"] + 1, 6))
            prefix = (node["number"] + ". ") if node["number"] else ""
            css = "paper-heading paper-paragraph-heading" if node["level"] == 4 else "paper-heading"
            return f'<{tag} id="{ident}" class="{css}" data-level="{node["level"]}">' + aliases + html.escape(prefix) + self.inline(node["title"], node["_start"]) + f"</{tag}>"
        if kind == "math":
            rows = []
            for row in node["rows"]:
                tex = self.math_tex(row["tex"])
                if row["aligned"]:
                    tex = r"\begin{aligned}" + tex + r"\end{aligned}"
                number = f'<span class="equation-number">({html.escape(row["number"])})</span>' if row["number"] else ""
                rows.append(f'<div class="equation-row" id="{html.escape(row["id"], quote=True)}">' + self.aliases(row) +
                            '<div class="math">' + html.escape(r"\[" + tex + r"\]") + "</div>" + number + "</div>")
            return f'<div class="math-block" id="{ident}">' + aliases + "".join(rows) + "</div>"
        if kind == "figure":
            asset = node["asset"]
            image = ('<picture><img class="paper-figure-image" src="' + html.escape(asset["src"], quote=True) +
                     '" alt="' + html.escape(asset["alt"], quote=True) + '" loading="lazy" decoding="async"></picture>') if asset else '<div class="paper-figure-missing">Illustration unavailable.</div>'
            caption_id = ident + "-caption"
            return (f'<figure class="paper-figure" id="{ident}" data-number="{node["number"]}" '
                    f'data-source-line="{node["source"]["line"]}" aria-labelledby="{caption_id}">' + aliases + image +
                    f'<figcaption id="{caption_id}"><span class="figure-number">Figure {node["number"]}.</span> ' +
                    self.inline(node["caption"], node["captionOffset"]) + "</figcaption></figure>")
        if kind == "statement":
            title = " (" + self.inline(node["title"], node["_start"]) + ")" if node["title"] else ""
            heading = html.escape(node["statementKind"].capitalize() + " " + node["number"]) + title
            return f'<section class="paper-statement {node["statementKind"]}" id="{ident}" data-statement-id="{ident}" data-number="{node["number"]}" data-kind="{node["statementKind"]}">' + aliases + '<h4 class="statement-title">' + heading + "</h4>" + "".join(self.render(child) for child in node["children"]) + "</section>"
        if kind == "proof":
            return f'<div class="paper-proof" id="{ident}" data-proof-of="{html.escape(node.get("proofOf") or "", quote=True)}"><p class="proof-title">' + self.inline(node["title"], node["_start"]) + ".</p>" + "".join(self.render(child) for child in node["children"]) + '<span class="qed" aria-label="End of proof">□</span></div>'
        if kind == "abstract":
            return '<section class="paper-abstract" id="abstract"><h2>Abstract</h2>' + "".join(self.render(child) for child in node["children"]) + "</section>"
        if kind == "list":
            tag = "ol" if node["ordered"] else "ul"
            items = "".join("<li>" + "".join(self.render(child) for child in item) + "</li>" for item in node["items"])
            return f'<{tag} class="paper-list">{items}</{tag}>'
        if kind == "bibliography":
            entries = []
            for item in node["items"]:
                item["html"] = self.inline(item["tex"], node["_start"])
                entries.append(f'<li id="{html.escape(item["id"], quote=True)}"><span class="citation-label">[{html.escape(item["label"])}]</span> ' + item["html"] + "</li>")
            return '<section class="paper-bibliography" id="references"><h2>References</h2><ol>' + "".join(entries) + "</ol></section>"
        if kind == "unsupported":
            return '<pre class="unsupported-tex">' + html.escape(node["tex"]) + "</pre>"
        raise ValueError(f"Cannot render node kind {kind!r}")

    def metadata(self) -> dict:
        fields = {}
        for name in ("title", "author", "date"):
            match = re.search(r"\\" + name + r"\b", self.text)
            if not match:
                raise ValueError(f"Missing \\{name}")
            fields[name] = group_at(self.text, match.end())[0]
        authors = []
        for author in re.split(r"\\and\b", fields["author"]):
            affiliations = []
            name_parts = []
            i = 0
            for match in re.finditer(r"\\thanks\b", author):
                if match.start() < i:
                    continue
                name_parts.append(author[i:match.start()])
                affiliation, i, _ = group_at(author, match.end())
                affiliations.append(plain_text(affiliation))
            name_parts.append(author[i:])
            authors.append({"name": plain_text("".join(name_parts)), "affiliations": affiliations})
        return {"title": plain_text(fields["title"]), "titleHtml": self.inline(fields["title"]),
                "authors": authors, "date": plain_text(fields["date"])}


def strip_lean_comments(source: str) -> str:
    out = list(source)
    depth, i = 0, 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            out[i:i + 2] = "  "
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            out[i:i + 2] = "  "
            i += 2
        elif depth:
            if source[i] != "\n":
                out[i] = " "
            i += 1
        elif source.startswith("--", i):
            while i < len(source) and source[i] != "\n":
                out[i] = " "
                i += 1
        elif source[i] == '"':
            i += 1
            while i < len(source):
                if source[i] == "\\":
                    i += 2
                elif source[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        else:
            i += 1
    return "".join(out)


def lean_declarations(path: Path) -> dict[str, dict]:
    # Signatures are literal source slices. Preserve the verified file's line
    # endings rather than applying text-mode newline conversion on Windows.
    source = path.read_bytes().decode("utf-8-sig")
    clean = strip_lean_comments(source)
    stack: list[tuple[str, str]] = []
    declarations = {}
    offset = 0
    for line_number, line in enumerate(clean.splitlines(keepends=True), 1):
        line_start = offset
        offset += len(line)
        text = re.sub(r"^(?:@\[[^\n]*?\]\s*)+", "", line.strip())
        match = re.match(r"namespace\s+([\w.']+)", text)
        if match:
            name = match.group(1)
            stack.append(("namespace", name))
            continue
        if re.match(r"(?:noncomputable\s+)?section(?:\s|$)", text):
            stack.append(("section", ""))
            continue
        if re.match(r"end(?:\s|$)", text):
            if stack:
                stack.pop()
            continue
        match = re.match(r"(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|opaque)\s+([\w.'?!]+)", text)
        if not match or text.startswith("private "):
            continue
        kind, name = match.groups()
        namespace = ".".join(value for tag, value in stack if tag == "namespace")
        qualified = name.removeprefix("_root_.") if name.startswith("_root_.") else (namespace + "." if namespace else "") + name
        start = line_start + line.index(kind)
        j, depth, pending_lets = start, 0, 0
        while j < len(clean):
            if clean[j] in "([{":
                depth += 1
            elif clean[j] in ")]}":
                depth -= 1
            if depth == 0:
                if (j == 0 or not (clean[j - 1].isalnum() or clean[j - 1] == "_")) and re.match(r"letI?\b", clean[j:]):
                    pending_lets += 1
                if clean.startswith(":=", j):
                    if pending_lets:
                        pending_lets -= 1
                        j += 2
                        continue
                    break
                if re.match(r"where\b", clean[j:]):
                    break
            j += 1
        signature_end = j + (5 if clean.startswith("where", j) else 0)
        signature = source[start:signature_end].strip()
        declarations[name] = {"name": name, "qualifiedName": qualified, "kind": kind, "line": line_number,
                              "signature": signature, "sourceEndLine": source.count("\n", 0, signature_end) + 1,
                              "signatureScope": "Exact source declaration; section variables and typeclass context are in the linked module"}
        if kind in {"def", "abbrev", "structure", "class", "inductive"}:
            blank = re.search(r"\r?\n[ \t]*\r?\n", clean[max(j, start):])
            stop = max(j, start) + blank.start() if blank else len(source)
            declarations[name]["definitionSource"] = source[start:stop].strip()
    return declarations


def selected_lean_anchors(root: Path, labels: dict, config_path: Path,
                          explicit_refs: list[dict] | None = None) -> tuple[list[dict], list[dict]]:
    config = json.loads(config_path.read_text(encoding="utf-8"))
    anchors, warnings, cache = [], [], {}
    retained_path = SITE_DIR / "dist" / "proof-data.json"
    retained = None
    if retained_path.is_file():
        retained = {module["path"] for module in json.loads(retained_path.read_text(encoding="utf-8"))["modules"]}
    for item in config:
        relative = item["file"]
        if retained is not None and relative not in retained:
            warnings.append({"code": "unretained-lean-module", "message": relative})
            continue
        path = root / relative
        if not path.is_file():
            warnings.append({"code": "missing-lean-file", "message": relative})
            continue
        if relative not in cache:
            cache[relative] = lean_declarations(path)
        declaration = cache[relative].get(item["name"])
        if not declaration:
            warnings.append({"code": "missing-lean-declaration", "message": relative + ": " + item["name"]})
            continue
        actual_labels = [label for label in item["labels"] if label in labels]
        if len(actual_labels) != len(item["labels"]):
            warnings.append({"code": "missing-manuscript-label", "message": str(item["labels"])})
        anchors.append({**declaration, "id": declaration["qualifiedName"], "file": relative,
                        "sourceSha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                        "manuscriptLabels": actual_labels, "role": item.get("role", "related-formal-component"),
                        "note": item.get("note", ""), "statementLabels": item.get("statementLabels", []),
                        "statementNotes": item.get("statementNotes", {}), "retainedModule": retained is not None,
                        "verification": "source-index-only"})
    known = {anchor["qualifiedName"] for anchor in anchors}
    for ref in explicit_refs or []:
        name = ref["qualifiedName"]
        if name in known:
            continue
        found = None
        for relative in sorted(retained or (p.relative_to(root).as_posix() for p in (root / "GinibreProducts").rglob("*.lean"))):
            if relative not in cache:
                cache[relative] = lean_declarations(root / relative)
            declaration = next((d for d in cache[relative].values() if d["qualifiedName"] == name), None)
            if declaration:
                found = {**declaration, "id": name, "file": relative,
                         "sourceSha256": hashlib.sha256((root / relative).read_bytes()).hexdigest(),
                         "manuscriptLabels": [], "role": "component", "note": "Explicit manuscript reference; inspect its source signature and hypotheses.",
                         "statementLabels": [], "statementNotes": {}, "retainedModule": retained is not None,
                         "verification": "source-index-only"}
                break
        if found:
            anchors.append(found)
            known.add(name)
        else:
            warnings.append({"code": "unresolved-leanref", "message": name, "severity": "error"})
    return anchors, warnings


def descendant_labels(node: dict) -> set[str]:
    labels = set(node.get("labels", []))
    for child in node.get("children", []) + node.get("rows", []):
        labels.update(descendant_labels(child))
    return labels


def statement_keys(node: dict) -> set[str]:
    kind = node["statementKind"]
    keys = {*node["labels"], node["id"], f'{kind}:{node["number"]}'}
    if node["title"]:
        keys.add(f'{kind}:{node["title"]}')
    return keys


def generate(source_path: Path, lean_root: Path, output_path: Path, config_path: Path,
             figure_manifest_path: Path | None = None) -> dict:
    original_bytes = source_path.read_bytes()
    original = original_bytes.decode("utf-8-sig")
    figure_manifest = load_figure_manifest(figure_manifest_path or SCRIPT_DIR / "figure_manifest.json")
    parser = PaperParser(original, figure_manifest=figure_manifest, asset_root=SITE_DIR / "dist")
    root = parser.parse()
    metadata = parser.metadata()
    metadata["source"] = {"fileName": source_path.name, "sha256": hashlib.sha256(original_bytes).hexdigest(),
                          "lineCount": len(original.splitlines()), "byteSize": len(original_bytes)}
    anchors, anchor_warnings = selected_lean_anchors(lean_root, parser.label_map, config_path, parser.lean_annotations)
    parser.diagnostics.extend({"severity": "error", **item} for item in anchor_warnings)
    navigation = load_navigation(config_path.with_name("navigation_links.json"))
    symbols, equation_links, symbol_occurrences = indexed_navigation(navigation, parser, anchors)
    rendered = {node["_uid"]: parser.render(node) for node in root}
    abstract = next(node for node in root if node["kind"] == "abstract")
    abstract_html = "".join(parser.render(node) for node in abstract["children"])
    sections, pre_abstract, front_matter, current = [], [], [], None
    before_abstract = True
    for node in root:
        if node["kind"] == "heading" and node["level"] == 1:
            current = {"id": node["id"], "number": node["number"], "title": plain_text(node["title"]),
                       "titleHtml": parser.inline(node["title"], node["_start"]), "level": 1,
                       "appendix": node["appendix"],
                       "labels": node["labels"], "source": node["source"], "html": "", "blocks": []}
            sections.append(current)
        if current is not None:
            current["html"] += rendered[node["_uid"]] + "\n"
            current["blocks"].append({"id": node["id"], "kind": node["kind"], "source": node["source"],
                                      "html": rendered[node["_uid"]]})
        elif node["kind"] == "abstract":
            before_abstract = False
        else:
            (pre_abstract if before_abstract else front_matter).append(rendered[node["_uid"]])
    toc = []
    for node in parser.nodes:
        if node["kind"] == "heading":
            parent = parser.uid_map.get(node.get("_parentUid"))
            toc.append({"id": node["id"], "number": node["number"], "title": plain_text(node["title"]),
                        "titleHtml": parser.inline(node["title"], node["_start"]), "level": node["level"],
                        "parentId": parent["id"] if parent else None, "starred": node["starred"],
                        "appendix": node["appendix"], "labels": node["labels"]})
    statements = []
    for node in parser.nodes:
        if node["kind"] != "statement":
            continue
        proofs = [p for p in parser.nodes if p["kind"] == "proof" and p.get("proofOf") == node["id"]]
        ranges = [(node["_start"], node["_end"])] + [(p["_start"], p["_end"]) for p in proofs]
        internal = descendant_labels(node)
        for proof in proofs:
            internal.update(descendant_labels(proof))
        uses = []
        for start, end in ranges:
            for match in re.finditer(r"\\(?:eqref|ref)\s*\{([^{}]+)\}", parser.text[start:end]):
                label = match.group(1)
                if label in parser.bindings and label not in internal and label not in uses:
                    uses.append(label)
        explicit = list(dict.fromkeys(node.get("_leanRefs", [])))
        keys = statement_keys(node)
        configured = [a["id"] for a in anchors if keys.intersection(a["statementLabels"])]
        linked = explicit or configured or [a["id"] for a in anchors if set(a["manuscriptLabels"]) & descendant_labels(node)]
        lean_notes = list(dict.fromkeys(note for a in anchors for label, note in a["statementNotes"].items() if label in keys))
        statements.append({"id": node["id"], "kind": node["statementKind"], "title": plain_text(node["title"]),
                           "titleHtml": parser.inline(node["title"], node["_start"]), "number": node["number"],
                           "labels": node["labels"], "sectionId": sections[node["sectionIndex"] - 1]["id"],
                           "source": node["source"], "uses": uses, "usesKind": "manuscript-cross-references",
                           "leanAnchorIds": linked, "leanNotes": lean_notes,
                           "annotationSource": "tex" if explicit else "configuration",
                           "proofIds": node.get("proofIds", [])})
    title_html = '<header class="paper-title"><h1>' + metadata["titleHtml"] + '</h1><p class="paper-authors">' + " and ".join(html.escape(a["name"]) for a in metadata["authors"]) + '</p><p class="paper-date">' + html.escape(metadata["date"]) + "</p></header>"
    article_html = title_html + "\n" + "\n".join(rendered[n["_uid"]] for n in root)
    # Index the original source directly: repeated references are distinct and
    # their exact lines do not depend on whitespace normalization for HTML.
    refs = []
    body_start, body_end = parser.document_range
    for match in re.finditer(r"\\(eqref|ref)\s*\{([^{}]+)\}", parser.text[body_start:body_end]):
        kind, label = match.groups()
        target = parser.label_map.get(label)
        refs.append({"label": label, "kind": kind, "line": parser.line(body_start + match.start()),
                     "resolved": bool(target), "targetId": target["id"] if target else None,
                     "targetKind": target["kind"] if target else None})
    citations = []
    for match in re.finditer(r"\\cite\s*(?:\[[^\]]*\]\s*)?\{([^{}]+)\}", parser.text[body_start:body_end]):
        for key in match.group(1).split(","):
            key = key.strip()
            citations.append({"key": key, "line": parser.line(body_start + match.start()),
                              "resolved": any(entry["key"] == key for entry in parser.bibliography)})
    source_labels = re.findall(r"\\label\s*\{([^{}]+)\}", parser.text)
    inventory = {env: len(re.findall(r"\\begin\s*\{" + re.escape(env) + r"\}", parser.text)) for env in sorted(STATEMENTS | {"proof"})}
    parsed_counts = {env: sum(n["kind"] == "statement" and n["statementKind"] == env for n in parser.nodes) for env in sorted(STATEMENTS)}
    parsed_counts["proof"] = sum(n["kind"] == "proof" for n in parser.nodes)
    parsed_counts = dict(sorted(parsed_counts.items()))
    if inventory != parsed_counts:
        parser.report("inventory-mismatch", f"Source {inventory!r} differs from parsed {parsed_counts!r}", 0, "error")
    if len(source_labels) != len(parser.bindings):
        parser.report("label-coverage", "Not every source label has one exact parsed target", 0, "error")
    figures = [{"id": n["id"], "number": n["number"], "labels": n["labels"], "caption": n["caption"],
                "captionHtml": parser.inline(n["caption"], n["captionOffset"]), "asset": n["asset"],
                "source": n["source"], "captionSource": {"line": parser.line(n["captionOffset"])},
                "sectionId": sections[n["sectionIndex"] - 1]["id"] if n["sectionIndex"] else None}
               for n in parser.nodes if n["kind"] == "figure"]
    source_figure_count = len(re.findall(r"\\begin\s*\{figure\*?\}", parser.text[body_start:body_end]))
    if source_figure_count != len(figures):
        parser.report("figure-inventory-mismatch", "Not every source figure has one exact parsed target", 0, "error")
    math = [{"id": n["id"], "number": n["number"], "labels": n["labels"], "tex": n["tex"],
             "renderTex": (r"\begin{aligned}" + parser.math_tex(n["tex"]) + r"\end{aligned}") if n["aligned"] else parser.math_tex(n["tex"]),
             "source": n["source"]} for n in parser.nodes if n["kind"] in {"equation", "display"}]
    result = {"schemaVersion": 1, "metadata": metadata, "abstractHtml": abstract_html,
              "preAbstractHtml": "\n".join(pre_abstract),
              "frontMatterHtml": "\n".join(front_matter), "sections": sections,
              "toc": toc, "articleHtml": article_html, "labels": parser.label_map, "statements": statements,
              "proofs": [{"id": n["id"], "title": plain_text(n["title"]), "proofOf": n.get("proofOf"), "source": n["source"]}
                         for n in parser.nodes if n["kind"] == "proof"],
              "math": math, "figures": figures, "leanAnchors": anchors, "references": refs, "citations": citations,
              "symbols": symbols, "equationLinks": equation_links, "symbolOccurrences": symbol_occurrences,
              "explicitLeanReferences": [{"qualifiedName": ref["qualifiedName"], "statementId": parser.uid_map[ref["statementUid"]]["id"], "line": ref["line"]} for ref in parser.lean_annotations],
              "bibliography": parser.bibliography,
              "diagnostics": {"sourceInventory": inventory, "parsedInventory": parsed_counts,
                              "sectionCount": len(sections), "statementCount": len(statements),
                              "proofCount": parsed_counts["proof"], "sourceLabelCount": len(source_labels),
                              "resolvedLabelCount": len(parser.bindings), "equationCount": sum(n["kind"] == "equation" for n in parser.nodes),
                              "displayMathCount": len(math), "leanAnchorCount": len(anchors),
                              "figureCount": len(figures), "sourceFigureCount": source_figure_count,
                              "unresolvedReferences": [r for r in refs if not r["resolved"]],
                              "unsupported": parser.diagnostics, "completeDocumentParsed": True,
                              "mathRendering": "TeX preserved for local KaTeX; browser rendering must be validated separately",
                              "leanIndexScope": "Source locations only; no Lean build or axiom audit is claimed by this generator"}}
    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    if source_path.read_bytes() != original_bytes:
        raise RuntimeError("The source manuscript changed during generation")
    return result


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source", type=Path, default=DEFAULT_TEX,
                    help="Manuscript path; defaults to the discovered repository's product RMT.tex")
    ap.add_argument("--lean-root", type=Path, default=DEFAULT_LEAN,
                    help="Root containing GinibreProducts/Main/Theorem.lean; defaults to the discovered repository")
    ap.add_argument("--output", type=Path, default=SITE_DIR / "dist" / "paper.json")
    ap.add_argument("--anchors", type=Path, default=SCRIPT_DIR / "lean_anchors.json")
    ap.add_argument("--figures", type=Path, default=SCRIPT_DIR / "figure_manifest.json",
                    help="Registered PDF/TikZ to local SVG figure assets and alternative text")
    args = ap.parse_args()
    if args.source is None or args.lean_root is None:
        ap.error("Cannot discover manuscript and Lean sources. Supply --source and --lean-root explicitly.")
    if not args.source.is_file():
        ap.error("The --source manuscript file does not exist.")
    if not (args.lean_root / "GinibreProducts" / "Main" / "Theorem.lean").is_file():
        ap.error("The --lean-root directory must contain GinibreProducts/Main/Theorem.lean.")
    result = generate(args.source, args.lean_root, args.output, args.anchors, args.figures)
    diagnostics = result["diagnostics"]
    print(json.dumps({key: diagnostics[key] for key in ("sectionCount", "statementCount", "proofCount", "sourceLabelCount", "resolvedLabelCount", "equationCount", "figureCount", "leanAnchorCount")}, indent=2))
    for item in diagnostics["unsupported"]:
        print(f"{item['severity'].upper()}: {item['code']}: line {item.get('line', '?')}: {item['message']}")
    return 1 if any(item["severity"] == "error" for item in diagnostics["unsupported"]) else 0


if __name__ == "__main__":
    sys.exit(main())
