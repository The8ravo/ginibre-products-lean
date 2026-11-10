"""Small, explicit navigation annotations; no mathematical rewriting or Lean build."""
from __future__ import annotations

import bisect
import hashlib
import json
from pathlib import Path
import re

SYMBOL_COMMAND = re.compile(r"\\leansymbol(?![A-Za-z])")
SYMBOL_ID = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*\Z")
EQUATION_ID = re.compile(r"[A-Za-z0-9]+(?:[-_:][A-Za-z0-9]+)*\Z")


def braced(text: str, start: int):
    while start < len(text) and text[start].isspace():
        start += 1
    if start >= len(text) or text[start] != "{":
        raise ValueError("Navigation annotation requires a braced argument")
    body_start = start + 1
    depth, index = 1, body_start
    while index < len(text):
        if text[index] == "\\":
            match = re.match(r"\\(?:[A-Za-z]+|.)", text[index:], re.S)
            index += len(match.group()) if match else 1
            continue
        if text[index] == "{":
            depth += 1
        elif text[index] == "}":
            depth -= 1
            if depth == 0:
                return text[body_start:index], index + 1, body_start
        index += 1
    raise ValueError("Unclosed navigation annotation argument")


def symbol_calls(text: str):
    cursor = 0
    while match := SYMBOL_COMMAND.search(text, cursor):
        ident, stop, _ = braced(text, match.end())
        body, stop, body_start = braced(text, stop)
        if not SYMBOL_ID.fullmatch(ident):
            raise ValueError("Invalid symbol navigation ID: " + ident)
        if SYMBOL_COMMAND.search(body):
            raise ValueError("Nested symbol links are not supported")
        yield {"id": ident, "tex": body, "start": match.start(), "end": stop,
               "bodyStart": body_start}
        cursor = stop


def unwrap_symbols(text: str):
    result, cursor = [], 0
    for call in symbol_calls(text):
        result.extend((text[cursor:call["start"]], call["tex"]))
        cursor = call["end"]
    return "".join(result) + text[cursor:]


def linked_math(text: str):
    result, cursor = [], 0
    for call in symbol_calls(text):
        result.extend((text[cursor:call["start"]],
                       r"\href{#symbol-" + call["id"] + "}{" + call["tex"] + "}"))
        cursor = call["end"]
    return "".join(result) + text[cursor:]


def strip_navigation_annotations(text: str):
    text = re.sub(r"\n% BEGIN LEAN NAVIGATION MACROS \(annotation only\)\n.*?% END LEAN NAVIGATION MACROS\n",
                  "", text, flags=re.S)
    text = re.sub(r"\n% BEGIN LEAN EQUATION LINKS [^\n]+\n.*?% END LEAN EQUATION LINKS\n",
                  "", text, flags=re.S)
    return unwrap_symbols(text)


def load_navigation(path: Path):
    if not path.is_file():
        return {"schemaVersion": 1, "symbols": [], "equations": []}
    value = json.loads(path.read_text(encoding="utf-8"))
    for group, key in (("symbols", "id"), ("equations", "label")):
        seen = set()
        for entry in value.get(group, []):
            ident = entry[key]
            valid = SYMBOL_ID if group == "symbols" else EQUATION_ID
            if not valid.fullmatch(ident) or ident in seen:
                raise ValueError("Invalid or duplicate navigation identifier: " + ident)
            seen.add(ident)
            if not entry.get("qualifiedNames") or not entry.get("note"):
                raise ValueError("Navigation entry needs exact declarations and a scope note: " + ident)
            if group == "equations" and entry.get("role") not in {"definition", "identity", "component", "proof"}:
                raise ValueError("Invalid equation correspondence role: " + ident)
    return value


def indexed_navigation(config: dict, parser, anchors: list[dict]):
    by_name = {entry["qualifiedName"]: entry for entry in anchors}
    newlines = [i for i, ch in enumerate(parser.original) if ch == "\n"]
    begin, end = parser.document_range
    occurrences = []
    for call in symbol_calls(parser.original[begin:end]):
        occurrences.append({"symbolId": call["id"], "tex": call["tex"],
                            "line": bisect.bisect_left(newlines, begin + call["start"]) + 1})
    known_symbols = {entry["id"] for entry in config.get("symbols", [])}
    if any(entry["symbolId"] not in known_symbols for entry in occurrences):
        raise ValueError("The manuscript references an unknown symbol navigation ID")

    def checked(entry):
        names = entry["qualifiedNames"]
        if any(name not in by_name for name in names):
            raise ValueError("Unresolved navigation declaration in " + str(entry.get("id", entry.get("label"))))
        return list(dict.fromkeys(names))

    symbols = []
    for entry in config.get("symbols", []):
        names = checked(entry)
        hits = [hit for hit in occurrences if hit["symbolId"] == entry["id"]]
        symbols.append({**entry, "role": entry.get("role", "definition"), "leanAnchorIds": names,
                        "occurrenceCount": len(hits), "sourceLines": sorted({hit["line"] for hit in hits})})
    equation_links = []
    seen_annotations = {}
    for ref in parser.equation_annotations:
        label = ref["label"]
        if label in seen_annotations:
            raise ValueError("Repeated equation annotation: " + label)
        seen_annotations[label] = ref["line"]
    for entry in config.get("equations", []):
        label = entry["label"]
        target = parser.label_map.get(label)
        if entry.get("targetId"):
            row = next((row for row in parser.nodes if row.get("id") == entry["targetId"]
                        and row["kind"] in {"equation", "display"}), None)
            if not row:
                raise ValueError("Display navigation target is absent: " + label)
            digest = hashlib.sha256(unwrap_symbols(row["tex"]).encode("utf-8")).hexdigest()
            if digest != entry["targetTexSha256"]:
                raise ValueError("Display navigation target formula changed: " + label)
            target = {"id": row["id"], "kind": row["kind"], "number": row["number"]}
        if not target or target["kind"] not in {"equation", "display"}:
            raise ValueError("Equation navigation needs an existing formula: " + label)
        if label not in seen_annotations:
            raise ValueError("Equation navigation is missing its TeX annotation: " + label)
        equation_links.append({**entry, "id": label, "equationId": target["id"],
                               "number": target["number"], "leanAnchorIds": checked(entry),
                               "sourceKind": target["kind"],
                               "annotationLine": seen_annotations[label]})
    configured_equations = {entry["label"] for entry in config.get("equations", [])}
    if set(seen_annotations) != configured_equations:
        raise ValueError("TeX equation annotations and reviewed navigation map differ")
    return symbols, equation_links, occurrences
