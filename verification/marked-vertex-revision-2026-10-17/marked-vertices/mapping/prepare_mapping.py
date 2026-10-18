#!/usr/bin/env python3
"""Prepare map copies for retained marked vertices and auxiliary S classes.

Only this mapping directory is written. The frozen canonical ROOT sources
are read to check names and source signatures. The two actual class spaces
remain distinct. This script does not itself run Lean.
"""
from __future__ import annotations

from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REVIEW = HERE.parent
HISTORICAL = REVIEW.parent
WORKSPACE = HISTORICAL.parent.parent
SCRIPTS = WORKSPACE / "sites/ginibre-products/scripts"
CANONICAL_LEAN = Path.home() / "Desktop/product RMT"
sys.path.insert(0, str(SCRIPTS))

from generate_paper import PaperParser, lean_declarations
from navigation_links import indexed_navigation, load_navigation, unwrap_symbols

ACTUAL_FILE = "GinibreProducts/Ribbon/ActualMarkedVertexMap.lean"
PUSH_FILE = "GinibreProducts/Ribbon/MarkedReductionPushforward.lean"
TRACE_ACTUAL_FILE = "GinibreProducts/Ribbon/TraceRetainedMarkedCore.lean"
MARKED_SUPPRESSION_FILE = "GinibreProducts/Ribbon/MarkedFlagSuppression.lean"
ACTUAL_RANGE_FILE = "GinibreProducts/Ribbon/ActualMarkedVertexRange.lean"
PROJECTION_FILE = "GinibreProducts/Ribbon/MarkedClassProjection.lean"
SUPPRESSION_NATURALITY_FILE = "GinibreProducts/Ribbon/MarkedSuppressionNaturality.lean"
TRACE_NATURALITY_FILE = "GinibreProducts/Ribbon/TraceRetainedMarkedNaturality.lean"
ACTUAL_NS = "GinibreProducts.Ribbon.ActualMapClass."
PUSH_NS = "GinibreProducts.Ribbon.MarkedReductionPushforward."
RETAINED_NS = "GinibreProducts.Ribbon.TraceRetainedClassFibre."
ACTUAL_DEF = "reduced-diagram-definition"
COUNT_DEF = "marked-reduction-fibre-definition"
AUX_LABEL = "fully-contracted-diagram-function"
AUX_DEF = "fully-contracted-diagram-definition"
SIZE_LABEL = "reduced-graph-lemma"
CUMULANT_LABEL = "marked-reduced-cumulant-expansion"

FORMAL_BOUNDARY = (
    "The two graph spaces remain distinct: RetainedMapIndex represents actual "
    "marked Gamma, while TracePositiveClassFibre.ClassIndex represents fully "
    "contracted (S,widehat zeta). projectRetainedMapIndex is the secondary "
    "quotient projection. project_classIndex proves its factorization on each "
    "original matching; fullySuppressedFibreEquiv and its cardinal/weighted "
    "identities prove the pushforward separately at every auxiliary class."
)
ACTUAL_DEF_NOTE = (
    "RetainedMarkedMap is the actual finite flag-map model for (Gamma,zeta): "
    "minimum degree two, every degree-two vertex supporting a face mark, and "
    "every face carrying its indexed oriented corner flag. marks retains the "
    "corner occurrence; markVertex records its supporting vertex. Several "
    "marks may have one supporting vertex. RetainedClasses is the quotient "
    "preserving the actual flag map and all indexed marks. These objects "
    "include the marked degree-two vertices in both E and V. This type/quotient "
    "also permits the all-degree-two sector; the manuscript's noncycle restriction "
    "is the positive-defect condition supplied separately. TraceRetainedMarkedCore "
    "constructs this actual marked graph from an original matching; its canonical "
    "comparison theorem identifies arbitrary pruning/suppression choices and "
    "arbitrary standard charts in the genuine retained-class quotient."
)
AUX_NOTE = (
    "This source object represents the fully contracted auxiliary (S,widehat zeta), "
    "with minimum degree three and marks carried to oriented sides. It does "
    "not represent the manuscript's retained marked graph (Gamma,zeta). "
    "TraceReducedCore performs the full suppression; markedSide and its "
    "oriented flag encode widehat zeta. projectRetainedMapIndex is the "
    "secondary quotient projection from actual retained marked classes."
)
COUNT_NOTE = (
    "TraceRetainedClassFibre.reduction applies actual tree pruning and suppresses "
    "only unmarked degree-two vertices. standardMap and standardMap_chart "
    "preserve the actual retained graph and its indexed corner marks. classIndex "
    "takes its genuine RetainedClasses quotient, with edge count included in "
    "RetainedMapIndex. Fibre is the subtype of the complete original compatible "
    "connected matching whose classIndex equals this class; Nat.card is the "
    "diagram function. This construction assumes positive s,K,n_j,h. It defines "
    "actual-class preimages. TraceRetainedMarkedCore.exists_markedComparison "
    "preserves original surviving flags and every indexed mark for arbitrary "
    "pruning and partial suppression orders; retained_standardCharts_class_eq "
    "proves equality of the resulting genuine retained classes."
)
SIZE_NOTE = (
    "The actual retained-map degree theorems prove b<=s, the upper bounds "
    "V<=2h+b and E<=3h+b, the deficit identity, and the higher-vertex trivalence "
    "criterion. The positive-defect theorem assumes that not every vertex has "
    "degree two, matching the manuscript's excluded cycle sector. The displayed "
    "lower bounds follow from existence of a higher vertex and E-V=h. "
    "The old minimum-degree-three DegreeBounds theorems apply to auxiliary S."
)
PRUNING_NOTE = (
    "TraceCorePruning supplies actual tree pruning and corner transport. "
    "MarkedFlagSuppressionReduction permits a degree-two splice only when every "
    "indexed marked flag survives; markedCorner_survives preserves both flags "
    "of each marked corner even when several marks share a vertex. "
    "TraceRetainedMarkedCore extracts an actual partially suppressed map with "
    "degree-two marked vertices and unchanged defect, and "
    "exists_standardRetainedMarkedClass gives its marked flag-map representative. "
    "MarkedFlagSuppressionReduction.order_independent compares arbitrary partial "
    "suppression orders over one marked core. TraceRetainedMarkedCore." 
    "exists_markedComparison also compares arbitrary tree-pruning orders, preserving "
    "the original surviving flags and indexed corner marks. Its "
    "retained_standardCharts_class_eq proves equality in RetainedClasses for "
    "arbitrary standard charts."
)
GROUP_NOTE = (
    "Fibre is the exact original matching fibre at the fully contracted "
    "class (S,widehat zeta). "
    "TraceRetainedClassFibre.fullySuppressedFibreEquiv is an equivalence to the disjoint union "
    "of genuine retained-map fibres under projectRetainedMapIndex. Both maps "
    "keep the exact original matching and satisfy both inverse identities. "
    "card_fullySuppressedFibre_eq_sum_retainedFibres gives the per-S cardinal "
    "identity, and sum_fullySuppressedFibre_eq_sum_retainedFibres preserves "
    "every original-matching weight. There is no extra multiplicity factor. " + FORMAL_BOUNDARY
)
CUMULANT_NOTE = (
    "COMPOSED identity. The existing cumulant theorem splits the original "
    "tree/cycle cardinalities and positive defects. "
    "TraceRetainedClassFibre.connectedGraphDefectCount_eq_sum_classFibres "
    "partitions each positive defect into genuine retained marked-map classes. "
    "Its fibres retain the entire original matching and actual corner marks. "
    "TraceRetainedMarkedCore preserves E-V, giving the written matrix-size "
    "weight. The matching support is finite. No single listed declaration "
    "literally states the entire tree/cycle/class-sum display."
)
AGGREGATE_NOTE = (
    "TraceRetainedClassFibre.connectedGraphDefectCount_eq_sum_classFibres "
    "identifies the original positive-defect count with the actual retained-Gamma "
    "fibre sum. sum_retainedFibres_eq_sum_fullySuppressedFibres identifies its "
    "total with the fully contracted-S total by two exact partitions of the "
    "same original matching carrier. Thus these aggregate bounds do not require "
    "a fibrewise secondary projection."
)


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write_json(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def parse(path):
    parser = PaperParser(path.read_text(encoding="utf-8"))
    parser.parse()
    return parser


def sha(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def resolve_source(relative):
    return CANONICAL_LEAN / relative


def selected_overlay(_root, labels, config_path, explicit_refs=None):
    """Frozen ROOT source index; no live proof-data manifest is rewritten."""
    result, diagnostics, cache = [], [], {}
    for item in read_json(config_path):
        path = resolve_source(item["file"])
        if not path.is_file():
            diagnostics.append({"code": "missing-source", "message": str(path)})
            continue
        if path not in cache:
            cache[path] = lean_declarations(path)
        declaration = cache[path].get(item["name"])
        if declaration is None:
            diagnostics.append({"code": "missing-declaration", "message": item["file"] + ": " + item["name"]})
            continue
        if any(label not in labels for label in item["labels"]):
            diagnostics.append({"code": "absent-label", "message": str(item["labels"])})
        result.append({**declaration, "id": declaration["qualifiedName"], "file": item["file"],
                       "sourceSha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                       "manuscriptLabels": item["labels"], "role": item.get("role", "component"),
                       "note": item.get("note", ""), "statementLabels": item.get("statementLabels", []),
                       "statementNotes": item.get("statementNotes", {}), "retainedModule": False,
                       "verification": "source-index-only"})
    return result, diagnostics


def add_anchor(anchors, file, name, labels, role, note, statements=None, statement_note=None):
    if any(entry["file"] == file and entry["name"] == name for entry in anchors):
        return
    statements = statements or []
    anchors.append({"file": file, "name": name, "labels": labels, "role": role, "note": note,
                    "statementLabels": statements,
                    "statementNotes": {label: statement_note or note for label in statements}})


def add_names(entry, *names):
    entry["qualifiedNames"] = list(dict.fromkeys(entry["qualifiedNames"] + list(names)))


def analytical_notation(tex):
    tex = tex.replace(r"\Gamma", "S").replace(r"\zeta", r"\widehat{\zeta}")
    return tex.replace(r"\mathfrak F_{K,S,\widehat{\zeta}}", r"\widehat{\mathfrak F}_{K,S,\widehat{\zeta}}")


def prepare():
    source = REVIEW / "new-baseline.tex"
    old = parse(HISTORICAL / "proposed-baseline.tex")
    new = parse(source)
    anchors = deepcopy(read_json(HISTORICAL / "mapping/lean_anchors.json"))
    nav = deepcopy(read_json(HISTORICAL / "mapping/navigation_links.json"))
    by_symbol = {entry["id"]: entry for entry in nav["symbols"]}
    by_equation = {entry["label"]: entry for entry in nav["equations"]}

    # Existing type and count fibres are fully suppressed auxiliary objects.
    old_actual_files = {"GinibreProducts/Ribbon/ActualMapClass.lean", "GinibreProducts/Ribbon/TraceReducedCore.lean"}
    for entry in anchors:
        if ACTUAL_DEF in entry.get("statementLabels", []) and entry["file"] in old_actual_files:
            entry["labels"] = [AUX_DEF]
            entry["statementLabels"] = []
            entry["statementNotes"] = {}
            entry["note"] = AUX_NOTE
        if COUNT_DEF in entry.get("statementLabels", []):
            entry["labels"] = [AUX_LABEL]
            entry["statementLabels"] = []
            entry["statementNotes"] = {}
            entry["note"] = GROUP_NOTE
        if SIZE_LABEL in entry.get("statementLabels", []):
            entry["labels"] = [AUX_DEF]
            entry["statementLabels"] = []
            entry["statementNotes"] = {}
            entry["note"] = "Minimum-degree-three size component for auxiliary S only. " + AUX_NOTE
        if "pruning-suppression-definition" in entry.get("statementLabels", []):
            entry["note"] = PRUNING_NOTE
            entry.setdefault("statementNotes", {})["pruning-suppression-definition"] = PRUNING_NOTE
            if entry["name"] in {"RibbonSuppressionTransport", "assignedReducedSide"}:
                entry["labels"] = [AUX_DEF]
                entry["statementLabels"] = []
                entry["statementNotes"] = {}
                entry["note"] = AUX_NOTE
        if CUMULANT_LABEL in entry.get("statementNotes", {}):
            entry["statementNotes"][CUMULANT_LABEL] = CUMULANT_NOTE
        if entry["note"].startswith("COMPOSED identity.") or "paper now writes the exceptional" in entry["note"]:
            entry["note"] = CUMULANT_NOTE
        if "exact-reconstruction" in entry.get("statementNotes", {}):
            entry["statementNotes"]["exact-reconstruction"] = (
                "The exact coefficient/packet theorem is for the fully contracted "
                "(S,widehat zeta) matching fibre, identified in the manuscript with grouped "
                "widehat F. It does not state this formula for a single retained "
                "marked Gamma. " + FORMAL_BOUNDARY)
        if "fixed-diagram-limit" in entry.get("statementNotes", {}):
            entry["statementNotes"]["fixed-diagram-limit"] = (
                "The trivalent and strict-deficit limits apply to the grouped "
                "widehat F for fully contracted S. They are not individual "
                "retained-Gamma limits. " + FORMAL_BOUNDARY)
        if entry["file"] == "GinibreProducts/Main/ActualPositiveCounts.lean" and entry["name"] == "positiveDefectCounts":
            entry["note"] = (
                "The concrete count supplier now first partitions original "
                "matchings into genuine retained-Gamma class fibres, then uses "
                "the exact global retained/fully-suppressed equality and the "
                "existing packet-cardinality identity. Its analytic target and "
                "normalization remain unchanged.")

    for name in ("RetainedMarkedMap", "RetainedClasses"):
        add_anchor(anchors, ACTUAL_FILE, name, [ACTUAL_DEF], "definition", ACTUAL_DEF_NOTE, [ACTUAL_DEF])
    add_anchor(anchors, ACTUAL_FILE, "markVertex", [ACTUAL_DEF], "definition", ACTUAL_DEF_NOTE)
    for name in ("bivalentCount", "bivalentCount_le_marks", "defect_pos_of_not_all_degree_two",
                 "edge_le_three_defect_add_bivalent", "vertex_le_two_defect_add_bivalent",
                 "deficit_identity", "trivalent_higher_iff_edge_eq"):
        add_anchor(anchors, ACTUAL_FILE, name, [SIZE_LABEL], "component", SIZE_NOTE, [SIZE_LABEL])
    for name in ("RetainedMapIndex", "edge_range_with_bivalent", "vertex_bound_with_bivalent"):
        add_anchor(anchors, ACTUAL_RANGE_FILE, name, [SIZE_LABEL], "component", SIZE_NOTE)
    add_anchor(anchors, TRACE_ACTUAL_FILE, "TraceRetainedMarkedCore",
               ["pruning-suppression-definition", ACTUAL_DEF], "definition", PRUNING_NOTE,
               ["pruning-suppression-definition"])
    for name in ("extract", "markedCorner_origin", "exists_standardRetainedMarkedClass"):
        add_anchor(anchors, TRACE_ACTUAL_FILE, name,
                   ["pruning-suppression-definition", ACTUAL_DEF], "component", PRUNING_NOTE,
                   ["pruning-suppression-definition"])
    add_anchor(anchors, TRACE_ACTUAL_FILE, "exists_further_fullSuppression", [AUX_DEF], "component", AUX_NOTE)
    for name in ("MarkedFlagSuppressionReduction", "markedCorner_survives", "exists_markPreserving_suppression"):
        add_anchor(anchors, MARKED_SUPPRESSION_FILE, name, ["pruning-suppression-definition"], "component",
                   PRUNING_NOTE, ["pruning-suppression-definition"])
    add_anchor(anchors, TRACE_ACTUAL_FILE, "corePeakCorner", ["pruning-suppression-definition"],
               "definition", PRUNING_NOTE)
    for name in ("reduction", "standardMap", "standardMap_chart", "classIndex", "Fibre"):
        add_anchor(anchors, PUSH_FILE, name, [COUNT_DEF], "definition" if name in {"classIndex", "Fibre"} else "component",
                   COUNT_NOTE, [COUNT_DEF])
    for name in ("connectedGraphDefectCount_eq_sum_classFibres", "sum_retainedFibres_eq_sum_fullySuppressedFibres"):
        add_anchor(anchors, PUSH_FILE, name, [CUMULANT_LABEL, "all-graph-bound"], "component",
                   AGGREGATE_NOTE, [CUMULANT_LABEL, "all-graph-bound"])
    for name in ("fullySuppressedFibreEquiv", "card_fullySuppressedFibre_eq_sum_retainedFibres",
                 "sum_fullySuppressedFibre_eq_sum_retainedFibres", "project_classIndex"):
        add_anchor(anchors, PUSH_FILE, name, [AUX_LABEL], "component", GROUP_NOTE)
    for name in ("projectRetainedClasses", "projectRetainedMapIndex", "oldIndex_eq_of_fullSuppression"):
        add_anchor(anchors, PROJECTION_FILE, name, [AUX_DEF, AUX_LABEL], "component", AUX_NOTE)
    for name in ("order_independent", "standardClass_eq"):
        add_anchor(anchors, SUPPRESSION_NATURALITY_FILE, name,
                   ["pruning-suppression-definition", ACTUAL_DEF], "component", PRUNING_NOTE,
                   ["pruning-suppression-definition", ACTUAL_DEF])
    for name in ("exists_markedComparison", "edgeCount_eq", "retained_standardCharts_class_eq"):
        add_anchor(anchors, TRACE_NATURALITY_FILE, name,
                   ["pruning-suppression-definition", ACTUAL_DEF, COUNT_DEF], "component", PRUNING_NOTE,
                   ["pruning-suppression-definition", ACTUAL_DEF, COUNT_DEF])

    # Keep the Gamma glossary entries, but replace their old min-degree-three sources.
    by_symbol["ribbon-reduced-graph"]["qualifiedNames"] = [ACTUAL_NS + "RetainedMarkedMap"]
    add_names(by_symbol["ribbon-reduced-graph"], "GinibreProducts.Ribbon.TraceRetainedMarkedCore",
              "GinibreProducts.Ribbon.TraceRetainedMarkedCore.exists_standardRetainedMarkedClass",
              "GinibreProducts.Ribbon.TraceRetainedMarkedCore.exists_markedComparison")
    by_symbol["ribbon-reduced-graph"]["note"] = ACTUAL_DEF_NOTE
    by_symbol["ribbon-reduced-marked-side"].update({
        "title": "Marked corner of the retained reduced graph",
        "qualifiedNames": [ACTUAL_NS + "RetainedMarkedMap", ACTUAL_NS + "RetainedMarkedMap.markVertex"],
        "note": "zeta_r is an actual marked corner, with its supporting vertex retained. " + ACTUAL_DEF_NOTE})
    by_symbol["ribbon-marked-reduced-class"]["qualifiedNames"] = [ACTUAL_NS + "RetainedClasses", ACTUAL_NS + "RetainedMarkedMap"]
    add_names(by_symbol["ribbon-marked-reduced-class"],
              "GinibreProducts.Ribbon.TraceRetainedMarkedCore.retained_standardCharts_class_eq")
    by_symbol["ribbon-marked-reduced-class"]["note"] = ACTUAL_DEF_NOTE
    by_symbol["ribbon-reconstruction-fibre"].update({
        "qualifiedNames": [RETAINED_NS + "classIndex", RETAINED_NS + "Fibre", RETAINED_NS + "reduction", RETAINED_NS + "standardMap_chart",
                           "GinibreProducts.Ribbon.TraceRetainedMarkedCore.retained_standardCharts_class_eq"],
        "scopeLabels": [COUNT_DEF], "role": "definition", "note": COUNT_NOTE})
    add_names(by_symbol["ribbon-original-peak-mark"], "GinibreProducts.Ribbon.TraceCorePruning.corePeakCorner")
    by_symbol["ribbon-original-peak-mark"]["note"] += (
        " TraceCorePruning.corePeakCorner is the transported pruned "
        "corner before the marked degree-two support is suppressed.")
    by_symbol["ribbon-degree"]["match"] = [r"\deg_\Gamma(v)", r"\deg_S(v)"]

    analytical_ids = ["local-decorations", "local-side-count-lattice", "local-marked-side-count",
                      "series-fixed-regular-series", "limits-graph-integral", "limits-graph-side-sum",
                      "limits-normalized-graph-side-sum", "limits-fixed-regular-coefficient",
                      "limits-marked-regular-sector", "limits-full-normalized-graph-sector", "limits-trivalent-profile"]
    for ident in analytical_ids:
        entry = by_symbol[ident]
        entry["tex"] = analytical_notation(entry["tex"])
        entry["match"] = [analytical_notation(tex) for tex in entry.get("match", [])]
        entry["note"] = entry["note"].replace("ζ", "widehat zeta").replace("Gamma", "S")
        entry["note"] += " This entry concerns the fully contracted auxiliary (S,widehat zeta)."
    by_symbol["limits-full-normalized-graph-sector"]["note"] += (
        " Its original count endpoint is the fully contracted matching fibre. " + FORMAL_BOUNDARY)
    by_symbol["limits-trivalent-profile"]["note"] += (
        " Trivalence is imposed on S after all degree-two vertices are suppressed.")
    by_symbol["limits-trivalent-profile"]["note"] = (
        "LiteralFixedGraphComparison.lean:31–33 defines the profile of one "
        "fully contracted auxiliary S as (8pi^(3/2))^(-h)*graphIntegral d S x, "
        "with Face=Fin s. The final proof sums these profiles over trivalent "
        "auxiliary classes at fixed h. This is not an individual retained-Gamma profile.")

    # Aggregate expressions remain sums of the new actual Gamma fibres.
    for ident in ("limits-normalized-defect-sector", "limits-fixed-cutoff-tail", "limits-high-defect-tail",
                  "limits-moderate-tail", "limits-uniform-tail-property"):
        entry = by_symbol[ident]
        marker = "For positive h, connectedGraphDefectCount_eq_sum_classFibres identifies"
        entry["note"] = entry["note"].split(marker)[0].rstrip() + " " + AGGREGATE_NOTE
        add_names(entry, RETAINED_NS + "connectedGraphDefectCount_eq_sum_classFibres",
                  RETAINED_NS + "sum_retainedFibres_eq_sum_fullySuppressedFibres")
    by_symbol["limits-normalized-defect-sector"]["note"] = (
        "fixedLiteralDefectSector is the normalized auxiliary-S class sum, with "
        "edge counts h+1 through 3h. defectTerm_eq_fixedLiteralDefectSector_of_count "
        "and concrete positiveDefectCounts identify it with the original count. "
        "The manuscript transfers this aggregate to retained-Gamma fibres by "
        "the exact aggregate partition. " + AGGREGATE_NOTE)
    by_symbol["limits-defect-support"]["note"] = (
        "The support is the finite image of original connected compatible "
        "matchings under integer graph defect. It controls the same original "
        "total before or after any of the manuscript's finite partitions.")

    nav["symbols"].extend([
        {"id": "ribbon-fully-contracted-graph", "tex": "S", "title": "Fully contracted auxiliary ribbon graph",
         "qualifiedNames": ["GinibreProducts.Ribbon.TraceReducedCore", "GinibreProducts.Ribbon.ActualMapClass.MarkedMap"],
         "scopeLabels": [AUX_DEF], "note": AUX_NOTE, "role": "definition", "match": []},
        {"id": "ribbon-fully-contracted-marked-side", "tex": r"\widehat{\zeta}_r", "title": "Marked side of the fully contracted graph",
         "qualifiedNames": ["GinibreProducts.Ribbon.TraceReducedCore.markedSide", "GinibreProducts.Ribbon.TraceReducedCore.mark"],
         "scopeLabels": [AUX_DEF, "exact-marked-coefficients"], "note": AUX_NOTE, "role": "definition", "match": [r"\widehat{\zeta}_r"]},
        {"id": "ribbon-fully-contracted-class", "tex": r"[(S,\widehat{\zeta})]", "title": "Fully contracted marked isomorphism class",
         "qualifiedNames": ["GinibreProducts.Ribbon.ActualMapClass.MarkedMap", "GinibreProducts.Ribbon.ActualMapClass.Classes",
                            ACTUAL_NS + "projectRetainedMapIndex"],
         "scopeLabels": [AUX_DEF, "real-map-count"], "note": AUX_NOTE, "role": "definition", "match": [r"[(S,\widehat{\zeta})]"]},
        {"id": "ribbon-grouped-diagram-function", "tex": r"\widehat{\mathfrak F}_{K,S,\widehat{\zeta}}(n)", "title": "Grouped diagram function of the fully contracted data",
         "qualifiedNames": ["GinibreProducts.Ribbon.TracePositiveClassFibre.Fibre", "GinibreProducts.Limits.literalUnsplitGraphCount",
                            "GinibreProducts.Ribbon.PositiveTracePacket.natCard_packetAt_eq_literalUnsplitGraphCount",
                            RETAINED_NS + "card_fullySuppressedFibre_eq_sum_retainedFibres"],
         "scopeLabels": [AUX_LABEL, "exact-marked-coefficients"], "note": GROUP_NOTE,
         "role": "component", "match": [r"\widehat{\mathfrak F}_{K,S,\widehat{\zeta}}(n)", r"\widehat{\mathfrak F}_{K,S,\widehat{\zeta}}"]},
        {"id": "ribbon-retained-bivalent-count", "tex": "b", "title": "Retained degree-two vertices",
         "qualifiedNames": [ACTUAL_NS + "RetainedMarkedMap.bivalentCount", ACTUAL_NS + "RetainedMarkedMap.bivalentCount_le_marks"],
         "scopeLabels": [SIZE_LABEL], "note": SIZE_NOTE, "role": "definition", "match": []}
    ])

    by_equation["normalized-surface-cumulant-expansion"]["note"] = CUMULANT_NOTE
    add_names(by_equation["normalized-surface-cumulant-expansion"], RETAINED_NS + "connectedGraphDefectCount_eq_sum_classFibres")
    by_equation["exact-marked-coefficients"]["note"] += (
        " The chosen representative is now auxiliary (S,widehat zeta), and this formula "
        "is for grouped widehat F. It does not count an individual retained-Gamma "
        "fibre. " + FORMAL_BOUNDARY)
    by_equation["exact-marked-coefficients"]["role"] = "identity"
    by_equation["split-marked-coefficients"]["role"] = "identity"
    for label in ("exact-marked-coefficients", "split-marked-coefficients"):
        add_names(by_equation[label], RETAINED_NS + "card_fullySuppressedFibre_eq_sum_retainedFibres",
                  RETAINED_NS + "project_classIndex")
    by_equation["split-marked-coefficients"]["note"] += (
        " This is the regular/singular decomposition of grouped widehat F for "
        "auxiliary S, not of an individual retained-Gamma fibre. " + FORMAL_BOUNDARY)
    for label in ("decoration-coefficient-bound", "critical-level-sum", "decoration-color-exponent",
                  "nonleading-graph-bound", "one-diagram-bound", "real-map-count", "trivalent-cancellation"):
        by_equation[label]["note"] = by_equation[label]["note"].replace("C_{Gamma,U}", "C_{S,U}")
        by_equation[label]["note"] += " The graph and all E,V cardinalities here refer to auxiliary S."
    by_equation["real-map-count"]["note"] += " This counts the minimum-degree-three auxiliary classes, not the retained-Gamma classes directly."
    for label in ("moderate-defect-bound", "large-defect-tail", "all-graph-tail"):
        entry = by_equation[label]
        marker = "For positive h, connectedGraphDefectCount_eq_sum_classFibres identifies"
        entry["note"] = entry["note"].split(marker)[0].rstrip() + " " + AGGREGATE_NOTE
        add_names(entry, RETAINED_NS + "connectedGraphDefectCount_eq_sum_classFibres",
                  RETAINED_NS + "sum_retainedFibres_eq_sum_fullySuppressedFibres")
    nav["equations"].append({"label": AUX_LABEL,
        "qualifiedNames": [RETAINED_NS + "fullySuppressedFibreEquiv", RETAINED_NS + "card_fullySuppressedFibre_eq_sum_retainedFibres",
                           RETAINED_NS + "sum_fullySuppressedFibre_eq_sum_retainedFibres",
                           RETAINED_NS + "project_classIndex", ACTUAL_NS + "projectRetainedMapIndex",
                           "GinibreProducts.Ribbon.TracePositiveClassFibre.Fibre"],
        "role": "component", "note": GROUP_NOTE})

    old_rows = {row["id"]: row for row in old.nodes if row["kind"] in {"equation", "display"}}
    new_rows = [row for row in new.nodes if row["kind"] in {"equation", "display"}]
    synthetic_audit = []
    for entry in nav["equations"]:
        if not entry.get("targetId"):
            continue
        original_tex = unwrap_symbols(old_rows[entry["targetId"]]["tex"])
        if sha(original_tex) != entry["targetTexSha256"]:
            raise ValueError("Historical synthetic formula guard failed: " + entry["label"])
        if entry["label"] == "navigation-reduced-size-bounds":
            size_statement = next(row for row in new.nodes if row["id"] == SIZE_LABEL)
            candidates = [row for row in new_rows if size_statement["_start"] <= row["_start"] < size_statement["_end"]
                          and "3h+b" in row["tex"] and r"\leq2h" in row["tex"]]
            entry["qualifiedNames"] = [ACTUAL_NS + "RetainedMarkedMap." + name for name in (
                "bivalentCount_le_marks", "defect_pos_of_not_all_degree_two", "vertex_le_two_defect_add_bivalent",
                "edge_le_three_defect_add_bivalent", "deficit_identity", "trivalent_higher_iff_edge_eq")]
            entry["note"] = SIZE_NOTE
            entry["role"] = "component"
            method = "Explicitly changed b-adjusted actual-Gamma formula; new degree theorem scope audited"
        else:
            candidates = [row for row in new_rows if unwrap_symbols(row["tex"]) == original_tex]
            method = "Exact historical formula preserved"
        if len(candidates) != 1:
            raise ValueError("Missing or ambiguous synthetic target: " + entry["label"])
        target = candidates[0]
        old_target, old_digest = entry["targetId"], entry["targetTexSha256"]
        entry["targetId"], entry["targetTexSha256"] = target["id"], sha(unwrap_symbols(target["tex"]))
        synthetic_audit.append({"label": entry["label"], "oldTargetId": old_target, "newTargetId": target["id"],
                                "oldSha256": old_digest, "newSha256": entry["targetTexSha256"], "method": method})

    # Every other changed reviewed formula must be exactly the authorized
    # auxiliary-object renaming, up to source whitespace. The changed actual
    # size formula is handled separately above, with new degree declarations.
    old_nav = read_json(HISTORICAL / "mapping/navigation_links.json")
    new_rows_by_id = {row["id"]: row for row in new_rows}
    labelled_changes = []
    normalize = lambda value: re.sub(r"\s+", "", value)
    for entry in old_nav["equations"]:
        if entry.get("targetId"):
            continue
        label = entry["label"]
        old_tex = old_rows[old.label_map[label]["id"]]["tex"]
        new_tex = new_rows_by_id[new.label_map[label]["id"]]["tex"]
        if old_tex == new_tex:
            continue
        if normalize(analytical_notation(old_tex)) != normalize(new_tex):
            raise ValueError("Mapped formula changed beyond audited auxiliary renaming: " + label)
        labelled_changes.append({"label": label, "oldFormula": old_tex, "newFormula": new_tex,
                                 "method": "Exact Gamma-to-S, zeta-to-widehat-zeta, and F-to-grouped-widehat-F substitution"})
        by_equation[label]["note"] += " All graph notation in this formula refers to fully contracted S."

    for entry in nav["symbols"]:
        for label in entry.get("scopeLabels", []):
            if label not in new.label_map:
                raise ValueError("Absent symbol scope: " + label)
    for entry in nav["equations"]:
        if not entry.get("targetId") and entry["label"] not in new.label_map:
            raise ValueError("Absent equation label: " + entry["label"])
    if any(ACTUAL_DEF in entry.get("statementLabels", []) and entry["file"] in old_actual_files for entry in anchors):
        raise ValueError("An old min-degree-three source still maps to the actual Gamma definition")
    if any(COUNT_DEF in entry.get("statementLabels", []) and entry["file"] == "GinibreProducts/Ribbon/TracePositiveClassFibre.lean" for entry in anchors):
        raise ValueError("An old fully contracted fibre still maps to the actual Gamma count definition")
    serialized_maps = json.dumps({"anchors": anchors, "navigation": nav}, ensure_ascii=False)
    if "GinibreProducts.Ribbon.MarkedReductionPushforward." in serialized_maps:
        raise ValueError("A superseded trial-code declaration remains in the maps")

    write_json(HERE / "lean_anchors.json", anchors)
    write_json(HERE / "navigation_links.json", nav)
    selected, diagnostics = selected_overlay(None, new.label_map, HERE / "lean_anchors.json")
    if diagnostics:
        raise ValueError("Source-index diagnostics: " + json.dumps(diagnostics))
    names = {entry["qualifiedName"] for entry in selected}
    used = {name for entry in nav["symbols"] + nav["equations"] for name in entry["qualifiedNames"]}
    if used - names:
        raise ValueError("Names absent from anchor inventory: " + str(sorted(used - names)))
    for statement in (row for row in new.nodes if row["kind"] == "statement"):
        if not any(set(entry["statementLabels"]) & set(statement["labels"]) for entry in selected):
            raise ValueError("A statement has no scoped source component: " + statement["id"])
        if statement["statementKind"] == "definition" and any(
                entry["role"] == "proof" and set(entry["statementLabels"]) & set(statement["labels"])
                for entry in selected):
            raise ValueError("A Definition has an inaccurate proof correspondence role: " + statement["id"])

    report = {"status": "passed", "scope": "Correspondence/source-index audit, not a new proof or Lean-build certificate",
              "sourceSha256": hashlib.sha256(source.read_bytes()).hexdigest(),
              "leanSourceRoot": str(CANONICAL_LEAN), "sourceIndexUsesStagedOverrides": False,
              "anchorCount": len(anchors), "symbolCount": len(nav["symbols"]), "equationCount": len(nav["equations"]),
              "newActualDefinitionSources": [ACTUAL_NS + "RetainedMarkedMap", ACTUAL_NS + "RetainedClasses"],
              "syntheticTargets": synthetic_audit, "exactOldSyntheticFormulaCount": sum(item["oldSha256"] == item["newSha256"] for item in synthetic_audit),
              "changedSyntheticFormulaCount": sum(item["oldSha256"] != item["newSha256"] for item in synthetic_audit),
              "renamedLabelledFormulaCount": len(labelled_changes), "renamedLabelledFormulas": labelled_changes,
              "allNamesAndTargetsResolve": True, "allStatementsHaveScopedComponents": True,
              "definitionsHaveNoProofRoleAnchors": True,
              "actualRetainedClassFibreDefined": True, "actualGammaAggregatePartitionFormalized": True,
              "fibrewiseRetainedClassProjectionFormalized": True, "formalBoundary": FORMAL_BOUNDARY,
              "canonicalRetainedClassUniquenessFormalized": True,
              "noLiveSiteOrDesktopEdits": True}
    write_json(HERE / "mapping-scope-audit.json", report)
    print(json.dumps({key: report[key] for key in (
        "status", "sourceSha256", "anchorCount", "symbolCount", "equationCount",
        "exactOldSyntheticFormulaCount", "changedSyntheticFormulaCount",
        "renamedLabelledFormulaCount", "allNamesAndTargetsResolve",
        "actualRetainedClassFibreDefined", "fibrewiseRetainedClassProjectionFormalized",
        "canonicalRetainedClassUniquenessFormalized")}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    prepare()
