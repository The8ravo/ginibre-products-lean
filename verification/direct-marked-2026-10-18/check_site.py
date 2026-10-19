from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = Path(r'C:\Users\Guangyi Zou\Desktop\product RMT')
SITE = HERE.parents[1] / 'sites/ginibre-products'
NODE = Path(r'C:\Users\Guangyi Zou\.cache\codex-runtimes\codex-primary-runtime\dependencies\node\bin\node.exe')
SOURCE = SITE / 'scripts/annotated-product-RMT.tex'
LOGS = HERE / 'site-checks'
LOGS.mkdir(exist_ok=True)
TEMP = HERE / 'test-temp'
TEMP.mkdir(exist_ok=True)
ENV = dict(os.environ, PYTHONIOENCODING='utf-8', TEMP=str(TEMP), TMP=str(TEMP))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def run(name, command):
    result = subprocess.run(list(map(str, command)), cwd=SITE, env=ENV,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf-8', errors='replace')
    (LOGS / (name + '.log')).write_text(result.stdout, encoding='utf-8', newline='')
    if result.returncode:
        raise RuntimeError(f'{name}: {result.stdout[-4000:]}')
    return {'name': name, 'exitCode': result.returncode}

certificate = json.loads((ROOT / 'verification/main-completion-verified.json').read_text(encoding='utf-8-sig'))
assert certificate['status'] == 'verified' and certificate['mainTheoremProved'] and certificate['mainSupremumProved']
assert certificate['sourceClosureFreshlyBuilt']
for item in certificate['artifacts']:
    assert sha(ROOT / item['source']).upper() == item['sourceSha256']

checks = [run('proof-index', [sys.executable, 'scripts/build_proof_data.py', '--project', ROOT, '--output', SITE / 'dist'])]
proof = json.loads((SITE / 'dist/proof-data.json').read_text(encoding='utf-8'))
checks.append(run('paper', [sys.executable, 'scripts/generate_paper.py', '--source', SOURCE, '--lean-root', ROOT]))
checks.append(run('source-package', [sys.executable, 'scripts/package_manuscript.py', '--source', SOURCE]))
commands = [
    ('math', [sys.executable, 'scripts/validate_math.py', '--node', NODE]),
    ('parser', [sys.executable, 'scripts/test_generate_paper.py', '--source', SOURCE, '--lean-root', ROOT]),
    ('navigation', [sys.executable, 'scripts/test_navigation_links.py']),
    ('packaging', [sys.executable, 'scripts/test_package_manuscript.py']),
    ('frontend-render', [NODE, 'frontend-tests/test-render.cjs']),
    ('frontend-navigation', [NODE, 'frontend-tests/test-navigation.cjs']),
    ('statement-coverage', [sys.executable, 'scripts/audit_statement_coverage.py', '--source', SOURCE, '--lean-root', ROOT]),
    ('navigation-coverage', [sys.executable, 'scripts/audit_navigation_coverage.py', '--source', SOURCE, '--lean-root', ROOT]),
]
with ThreadPoolExecutor(max_workers=4) as pool:
    checks.extend(pool.map(lambda x: run(*x), commands))
paper = json.loads((SITE / 'dist/paper.json').read_text(encoding='utf-8'))
assert len(paper['statements']) == 37
assert len(paper['figures']) == 9
assert len(proof['modules']) == certificate['modulesVerified']
assert sha(SITE / 'dist/downloads/verification.json') == sha(ROOT / 'verification/main-completion-verified.json')
assert sha(SITE / 'dist/downloads/ginibre-products.pdf') == json.loads((HERE / 'pdf-review.json').read_text(encoding='utf-8'))['sha256']
assert paper['labels']['edge-split-subsection']['kind'] == 'paragraph'
assert not paper['diagnostics']['unsupported'] and not paper['diagnostics']['unresolvedReferences']
report = dict(status='passed', checkedUtc=datetime.now(timezone.utc).isoformat(), checks=checks,
    modulesVerified=certificate['modulesVerified'], leanCertificateCheckedUtc=certificate['checkedUtc'],
    selectedPaperDeclarations=len(paper['leanAnchors']), numberedStatements=len(paper['statements']),
    figures=len(paper['figures']), inlineSymbolLinks=len(paper['symbolOccurrences']),
    explicitLeanReferences=len(paper['explicitLeanReferences']), equationLinks=len(paper['equationLinks']))
(HERE / 'site-checks.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8', newline='')
print(json.dumps(report))
