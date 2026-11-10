#!/usr/bin/env python3
"""Check all manuscript correspondences against current local source bytes.

This is a source/document audit. It does not invoke Lean or turn a source
location into a proof certificate. Compilation evidence is published separately.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
from generate_paper import DEFAULT_LEAN, DEFAULT_TEX, SCRIPT_DIR, SITE_DIR, lean_declarations
from annotate_manuscript import remove_annotations
from manuscript_revision import approved_baseline


def audit(paper_path, source, lean_root, proof_data_path, output):
    paper_bytes = paper_path.read_bytes()
    paper = json.loads(paper_bytes)
    source_bytes = source.read_bytes()
    if hashlib.sha256(source_bytes).hexdigest() != paper["metadata"]["source"]["sha256"]:
        raise ValueError("paper.json does not describe the supplied manuscript bytes")
    recovered = remove_annotations(source_bytes.decode("utf-8-sig")).encode("utf-8")
    baseline, revision, baseline_parser = approved_baseline(SCRIPT_DIR)
    if recovered != baseline:
        raise ValueError("Annotations do not recover the approved revised manuscript bytes")
    modules = {m["path"]: m for m in json.loads(proof_data_path.read_text(encoding="utf-8"))["modules"]}
    cache, checked = {}, {}
    for anchor in paper["leanAnchors"]:
        relative = anchor["file"]
        if relative not in modules:
            raise ValueError("Anchor is outside the retained source closure: " + relative)
        path = lean_root / relative
        if relative not in cache:
            raw = path.read_bytes()
            cache[relative] = (raw, lean_declarations(path))
        raw, declarations = cache[relative]
        digest = hashlib.sha256(raw).hexdigest()
        if digest != anchor["sourceSha256"] or digest != modules[relative]["sha256"]:
            raise ValueError("Source hash differs from paper/source graph: " + relative)
        declaration = declarations[anchor["name"]]
        for key in ("qualifiedName", "kind", "line", "signature", "sourceEndLine"):
            if declaration[key] != anchor[key]:
                raise ValueError("Declaration field changed: " + anchor["qualifiedName"] + ": " + key)
        line = raw.decode("utf-8-sig").splitlines()[anchor["line"] - 1]
        if not re.search(r"\b" + re.escape(anchor["name"]) + r"\b", line):
            raise ValueError("Exact declaration is absent at recorded line: " + anchor["qualifiedName"])
        checked[anchor["id"]] = {**anchor, "checks": {
            "declarationNameAndNamespace": "passed", "line": "passed",
            "sourceSignature": "passed", "sourceSha256": "passed",
            "retainedModuleMembership": "passed", "sourceGraphSha256": "passed"}}
    statements = []
    for statement in paper["statements"]:
        ids = statement["leanAnchorIds"]
        refs = [r["qualifiedName"] for r in paper["explicitLeanReferences"] if r["statementId"] == statement["id"]]
        if ids != list(dict.fromkeys(refs)):
            raise ValueError("Statement links differ from explicit manuscript annotations")
        if not ids:
            statements.append({**statement, "correspondenceStatus": "unmapped", "anchors": []})
            continue
        if not statement["leanNotes"] or statement["annotationSource"] != "tex":
            raise ValueError("Missing reviewed correspondence note: " + statement["id"])
        anchors = [checked[name] for name in ids]
        if statement["kind"] == "definition":
            status = "definition-representation"
            if not any(a["role"] == "definition" for a in anchors) or any(a["role"] == "proof" for a in anchors):
                raise ValueError("A definition has an inaccurate proof role")
        elif all(a["role"] in {"proof", "specification"} for a in anchors):
            status = "direct-proof-and-specification"
        else:
            status = "composed-formal-components"
        statements.append({**statement, "correspondenceStatus": status, "anchors": anchors})
    expected = [node["id"] for node in baseline_parser.nodes if node["kind"] == "statement"]
    if [statement["id"] for statement in statements] != expected:
        raise ValueError("Coverage omits or duplicates an approved revised statement")
    unmapped = [statement["id"] for statement in statements if not statement["anchors"]]
    report = {"schemaVersion": 1, "status": "passed",
              "scope": "All numbered manuscript correspondences checked against exact source declarations, lines, signatures and hashes; formal compilation evidence is separate",
              "manuscript": {**paper["metadata"]["source"], "originalSha256": revision["approvedBaselineSha256"],
                             "recoveredOriginalSha256": hashlib.sha256(recovered).hexdigest(),
                             "originalRecoveredByteExactly": True, "mathematicalContentChanged": False,
                             "baselineScope": "Author manuscript; unchanged by the navigation annotation step",
                             "historicalMainTheoremUnchanged": revision["historicalMainTheoremUnchanged"]},
              "paperSha256": hashlib.sha256(paper_bytes).hexdigest(),
              "proofDataSha256": hashlib.sha256(proof_data_path.read_bytes()).hexdigest(),
              "statementCount": len(statements), "mappedStatementCount": len(statements) - len(unmapped),
              "unmappedStatements": unmapped, "explicitReferenceCount": len(paper["explicitLeanReferences"]),
              "selectedAnchorCount": len(checked), "retainedModuleCount": len(modules),
              "sourceFileCount": len(cache), "lineAndHashChecks": "passed",
              "statements": statements}
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return {key: report[key] for key in ("status", "statementCount", "mappedStatementCount", "explicitReferenceCount", "selectedAnchorCount", "retainedModuleCount", "sourceFileCount", "lineAndHashChecks")}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--paper", type=Path, default=SITE_DIR / "dist/paper.json")
    ap.add_argument("--source", type=Path)
    ap.add_argument("--lean-root", type=Path, default=DEFAULT_LEAN)
    ap.add_argument("--proof-data", type=Path, default=SITE_DIR / "dist/proof-data.json")
    ap.add_argument("--output", type=Path, default=SITE_DIR / "qa/statement-coverage.json")
    args = ap.parse_args()
    if args.source is None:
        file_name = json.loads(args.paper.read_text(encoding="utf-8"))["metadata"]["source"]["fileName"]
        review_copy = SCRIPT_DIR / file_name
        args.source = review_copy if review_copy.is_file() else DEFAULT_TEX
    if args.source is None or args.lean_root is None:
        ap.error("Supply --source and --lean-root explicitly")
    print(json.dumps(audit(args.paper, args.source, args.lean_root, args.proof_data, args.output), indent=2))


if __name__ == "__main__":
    main()
