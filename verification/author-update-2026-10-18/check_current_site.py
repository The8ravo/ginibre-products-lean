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
LOGS = HERE / 'site-checks'
LOGS.mkdir(exist_ok=True)
TEMP = HERE / 'test-temp'
TEMP.mkdir(exist_ok=True)
ENV = dict(os.environ, PYTHONIOENCODING='utf-8', TEMP=str(TEMP), TMP=str(TEMP))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def run(name, arguments):
    result = subprocess.run(list(map(str, arguments)), cwd=SITE, env=ENV,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf-8', errors='replace')
    (LOGS / (name + '.log')).write_text(result.stdout, encoding='utf-8', newline='')
    if result.returncode:
        raise RuntimeError(name + ': ' + result.stdout[-5000:])
    return {'name': name, 'exitCode': result.returncode}

continuity = json.loads((HERE / 'source-continuity.json').read_text(encoding='utf-8'))
assert continuity['status'] == 'passed' and not continuity['fullRerunCompleted']
checks = [run('proof-index', [sys.executable, 'scripts/build_proof_data.py', '--project', ROOT, '--output', SITE / 'dist'])]
checks.append(run('previous-verification', [sys.executable, 'scripts/publish_previous_verification.py', '--project', ROOT]))
checks.append(run('paper', [sys.executable, 'scripts/generate_paper.py', '--source', 'scripts/annotated-product-RMT.tex', '--lean-root', ROOT]))
checks.append(run('source-package', [sys.executable, 'scripts/package_manuscript.py', '--source', 'scripts/annotated-product-RMT.tex']))
commands = [
    ('math', [sys.executable, 'scripts/validate_math.py', '--node', NODE]),
    ('parser', [sys.executable, 'scripts/test_generate_paper.py', '--source', 'scripts/annotated-product-RMT.tex', '--lean-root', ROOT]),
    ('navigation', [sys.executable, 'scripts/test_navigation_links.py']),
    ('packaging', [sys.executable, 'scripts/test_package_manuscript.py']),
    ('frontend-render', [NODE, 'frontend-tests/test-render.cjs']),
    ('frontend-navigation', [NODE, 'frontend-tests/test-navigation.cjs']),
    ('statement-coverage', [sys.executable, 'scripts/audit_statement_coverage.py', '--source', 'scripts/annotated-product-RMT.tex', '--lean-root', ROOT]),
    ('navigation-coverage', [sys.executable, 'scripts/audit_navigation_coverage.py', '--source', 'scripts/annotated-product-RMT.tex', '--lean-root', ROOT]),
]
with ThreadPoolExecutor(max_workers=4) as pool:
    checks.extend(pool.map(lambda pair: run(*pair), commands))
paper = json.loads((SITE / 'dist/paper.json').read_text(encoding='utf-8'))
proof = json.loads((SITE / 'dist/proof-data.json').read_text(encoding='utf-8'))
verification = json.loads((SITE / 'dist/verification.json').read_text(encoding='utf-8'))
pdf = json.loads((HERE / 'pdf-review.json').read_text(encoding='utf-8'))
assert len(proof['modules']) == 578 and len(paper['statements']) == 37
assert len(paper['labels']) == 136 and len(paper['figures']) == 9
assert len(paper['leanAnchors']) == 431
assert not paper['diagnostics']['unsupported'] and not paper['diagnostics']['unresolvedReferences']
assert verification['status'] == 'previously-verified' and not verification['sourceClosureFreshlyBuilt']
assert verification['modulesVerified'] == 580 and verification['mainProofModules'] == 539
assert sha(SITE / 'dist/downloads/previous-verification.json') == continuity['previousCertificateSha256']
assert sha(ROOT / 'product RMT.pdf') == sha(SITE / 'dist/downloads/ginibre-products.pdf') == pdf['sha256']
for item in continuity['removedModules']:
    assert not (SITE / 'dist/sources' / item['relativePath']).exists()
report = {'status': 'passed', 'checkedUtc': datetime.now(timezone.utc).isoformat(),
    'checks': checks, 'currentModules': 578, 'priorVerifiedModules': 580, 'mainProofModulesUnchanged': 539,
    'numberedStatements': 37, 'labels': 136, 'figures': 9, 'leanAnchors': 431,
    'symbolOccurrences': len(paper['symbolOccurrences']), 'equationLinks': len(paper['equationLinks']),
    'leanCompilerInvoked': False, 'leanAxiomAuditInvoked': False,
    'verificationPolicy': continuity['verificationPolicy']}
(HERE / 'site-checks.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
(SITE / 'scripts/content-tests.log').write_bytes((LOGS / 'parser.log').read_bytes())
print(json.dumps(report))
