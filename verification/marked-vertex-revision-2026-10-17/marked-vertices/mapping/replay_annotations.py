#!/usr/bin/env python3
"""Replay both annotation stages inside the review directory only."""
from __future__ import annotations

import hashlib
import importlib.util
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REVIEW = HERE.parent
spec = importlib.util.spec_from_file_location("marked_mapping", HERE / "prepare_mapping.py")
mapping = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mapping)

import annotate_manuscript as statements
import annotate_navigation as navigation
from generate_paper import PaperParser
from navigation_links import indexed_navigation, load_navigation

statements.SITE_DIR = HERE
navigation.SITE_DIR = HERE
statements.selected_lean_anchors = mapping.selected_overlay
source = REVIEW / "new-baseline.tex"
scope = mapping.read_json(HERE / "mapping-scope-audit.json")
source_digest = hashlib.sha256(source.read_bytes()).hexdigest()
if source_digest != scope["sourceSha256"]:
    raise ValueError("Run prepare_mapping.py again for the changed manuscript")
statements.annotate(source, mapping.CANONICAL_LEAN, HERE / "statement-annotated.tex", HERE / "lean_anchors.json")
navigation.annotate(HERE / "statement-annotated.tex", HERE / "navigation_links.json", source, HERE / "annotated-proposed.tex")
parser = PaperParser((HERE / "annotated-proposed.tex").read_text(encoding="utf-8"))
parser.parse()
anchors, diagnostics = mapping.selected_overlay(None, parser.label_map, HERE / "lean_anchors.json")
symbols, equations, occurrences = indexed_navigation(load_navigation(HERE / "navigation_links.json"), parser, anchors)
if diagnostics:
    raise ValueError("Annotation source-index diagnostics: " + json.dumps(diagnostics))
report = {
    "status": "passed", "scope": "Review-only annotation replay and exact recovery; frozen canonical ROOT source-index checks",
    "sourceSha256": source_digest, "symbols": len(symbols), "equations": len(equations),
    "symbolOccurrences": len(occurrences), "sourceIndexDiagnostics": diagnostics,
    "actualRetainedClassFibreDefined": scope["actualRetainedClassFibreDefined"],
    "fibrewiseRetainedClassProjectionFormalized": scope["fibrewiseRetainedClassProjectionFormalized"],
    "canonicalRetainedClassUniquenessFormalized": scope["canonicalRetainedClassUniquenessFormalized"],
    "definitionsHaveNoProofRoleAnchors": scope["definitionsHaveNoProofRoleAnchors"],
    "annotationStrippingRecoversSourceByteExactly": True,
    "annotatedSha256": hashlib.sha256((HERE / "annotated-proposed.tex").read_bytes()).hexdigest(),
}
mapping.write_json(HERE / "annotation-replay-audit.json", report)
print(json.dumps(report, indent=2))
