"""Identify the approved author revision before checking reversible annotations."""
import hashlib
import json
from pathlib import Path
import re

HISTORICAL_MAIN_SHA256 = "e5fc6192b7124767454334dfc1aef974b8d8b33c2e1c1eef71be037e6778dab5"


def approved_baseline(script_dir):
    script_dir = Path(script_dir)
    path = script_dir / "manuscript-baseline.tex"
    receipt = json.loads((script_dir.parent / "qa/manuscript-revision.json").read_text(encoding="utf-8"))
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != receipt["approvedBaselineSha256"]:
        raise ValueError("The approved manuscript baseline does not match its revision receipt")
    from generate_paper import PaperParser
    parser = PaperParser(raw.decode("utf-8-sig"))
    parser.parse()
    theorem = parser.bindings[receipt.get("mainTheoremLabel", "main-theorem")]
    canonical = re.sub(r"\s+", " ", parser.text[theorem["_start"]:theorem["_end"]]).strip()
    canonical_hash = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    expected_hash = receipt.get("approvedCanonicalMainTheoremSha256", HISTORICAL_MAIN_SHA256)
    if canonical_hash != expected_hash:
        raise ValueError("The main theorem differs from the approved manuscript")
    if receipt["historicalMainTheoremUnchanged"] != (canonical_hash == HISTORICAL_MAIN_SHA256):
        raise ValueError("The main theorem continuity flag does not match the approved text")
    return raw, receipt, parser
