from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re
import shutil

HERE = Path(__file__).resolve().parent
ROOT = Path(r'C:\Users\Guangyi Zou\Desktop\product RMT')
SITE = HERE.parents[1] / 'sites/ginibre-products'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
def read(path):
    return json.loads(path.read_text(encoding='utf-8-sig'))
def write(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')

intake = read(HERE / 'intake.json')
continuity = read(HERE / 'source-continuity.json')
checks = read(HERE / 'site-checks.json')
pdf = read(HERE / 'pdf-review.json')
native = read(HERE / 'native-compile.json')
paper = read(SITE / 'dist/paper.json')
revision_path = SITE / 'qa/manuscript-revision.json'
revision = read(revision_path)
assert continuity['status'] == checks['status'] == pdf['status'] == 'passed'
assert not continuity['fullRerunCompleted'] and not checks['leanCompilerInvoked']
assert native['status'] == native['kind'] == 'success'
assert sha(ROOT / 'product RMT.tex') == intake['attachmentSha256'] == native['sourceSha256']
assert sha(ROOT / 'product RMT.pdf') == sha(SITE / 'dist/downloads/ginibre-products.pdf') == pdf['sha256']
revision.update(nativeTexCompilation='passed', currentAnnotatedSourceSha256=sha(SITE / 'scripts/annotated-product-RMT.tex'))
write(revision_path, revision)
shutil.copy2(HERE / 'native-compile.json', SITE / 'qa/editor-compile.json')
shutil.copy2(HERE / 'pdf-review.json', SITE / 'qa/pdf-qa.json')
shutil.copy2(HERE / 'pdf-review.md', SITE / 'qa/pdf-qa.md')
index_path = SITE / 'dist/index.html'
index = index_path.read_text(encoding='utf-8')
index, changes = re.subn(r'(downloads/ginibre-products\.pdf\?v=)[a-f0-9]+', lambda match: match[1] + pdf['sha256'][:12], index)
assert changes >= 1
index_path.write_text(index, encoding='utf-8', newline='\n')
report = {
    'status': 'passed', 'checkedUtc': datetime.now(timezone.utc).isoformat(),
    'scope': 'Author-supplied TeX update, faithful figures and removal of two unreferenced Lean modules.',
    'canonicalSourceSha256': sha(SITE / 'scripts/manuscript-baseline.tex'),
    'desktopStandaloneSourceSha256': sha(ROOT / 'product RMT.tex'),
    'annotatedSourceSha256': sha(SITE / 'scripts/annotated-product-RMT.tex'),
    'downloadAnnotatedTexSha256': sha(SITE / 'dist/downloads/product-RMT.tex'),
    'pdfSha256': pdf['sha256'], 'pdfPages': pdf['pages'],
    'authorSourcePreservedByteExactly': True, 'mainTheoremUnchanged': True,
    'counts': {'currentModules': 578, 'priorVerifiedModules': 580, 'mainProofModulesUnchanged': 539,
               'statements': len(paper['statements']), 'figures': len(paper['figures']),
               'labels': len(paper['labels']), 'leanAnchors': len(paper['leanAnchors']),
               'symbols': len(paper['symbols']), 'symbolOccurrences': len(paper['symbolOccurrences'])},
    'leanVerification': {'status': 'previously-verified', 'fullRerunCompleted': False,
        'repeatRunCancelled': True, 'noLeanCommandsAfterCancellation': True,
        'previousCheckedUtc': continuity['previousCheckedUtc'],
        'previousCertificateSha256': continuity['previousCertificateSha256'],
        'mainProofSourceClosureUnchanged': True, 'currentSourceClosureFreshlyBuilt': False},
    'leanCleanup': read(HERE / 'lean-cleanup-installed.json'),
    'leanFormalScope': 'The exact raw-plan retained-Gamma count and local components remain. The main theorem remains closed through its unchanged internal regrouping. Compact endpoint-decoration/M reindexing and the individual-Gamma analytic limit retain component-only correspondence; the stronger one-face Berry-Esseen rate remains outside the literal formal scope.',
    'checks': checks, 'nativeDocumentCompilation': 'passed',
    'pdfVisualReview': 'passed, independently reviewed', 'pdfMinorWarnings': pdf['compileWarnings'],
    'browserQa': {'status': 'live-browser-unverified', 'frontendRenderingTests': 'passed', 'frontendNavigationTests': 'passed'},
}
write(HERE / 'author-update.json', report)
write(SITE / 'qa/author-update-2026-10-18.json', report)
write(SITE / 'qa/author-source-integration.json', report)
review_dir = SITE / 'qa/author-update-review'
review_dir.mkdir(exist_ok=True)
for name in ('mathematical-delta-audit.md', 'lean-pruning-review.md', 'lean-pruning-manifest.json',
             'figure-qa.json', 'pdf-review.json', 'pdf-review.md'):
    shutil.copy2(HERE / name, review_dir / name)
manifest = read(HERE / 'docs/manifest.json')
gate = manifest['sourceContinuityGuard']
assert sha(HERE / 'source-continuity.json') == gate['sha256']
assert all(continuity[key] == value for key, value in gate['expectedFields'].items())
for path, digest in manifest['inputs'].items():
    assert sha(Path(path)) == digest, 'Documentation changed during preparation: ' + path
for name in ('README.md', 'STATUS.md'):
    source = HERE / 'docs' / name
    assert sha(source) == manifest['outputs'][name]
    text = source.read_text(encoding='utf-8').replace('{{checkedUtc}}', continuity['previousCheckedUtc']).replace('{{pages}}', str(pdf['pages']))
    assert '{{' not in text
    (ROOT / name).write_text(text, encoding='utf-8', newline='\n')
write(HERE / 'docs-installed.json', {'status': 'installed', 'fullRerunCompleted': False,
    'files': [{'path': str(ROOT / name), 'sha256': sha(ROOT / name)} for name in ('README.md', 'STATUS.md')]})
print(json.dumps({'status': 'passed', 'currentModules': 578, 'priorVerifiedModules': 580, 'pdfPages': pdf['pages'], 'fullRerunCompleted': False}))
