"""Bind the current direct-marked manuscript to final generated artifacts.

Run only after the fresh project certificate and site checks have passed.
Historical revision reports retain their own identities and are not rewritten.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import shutil

HERE = Path(__file__).resolve().parent
SITE = HERE.parents[1] / 'sites/ginibre-products'
ROOT = Path(r'C:\Users\Guangyi Zou\Desktop\product RMT')
def read(path):
    return json.loads(path.read_text(encoding='utf-8-sig'))
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def write(path, obj):
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')

revision = read(SITE / 'qa/manuscript-revision.json')
certificate = read(ROOT / 'verification/main-completion-verified.json')
checkpoint = read(ROOT / 'verification/parallel-checkpoint.json')
checks = read(HERE / 'site-checks.json')
pdf = read(HERE / 'pdf-review.json')
paper = read(SITE / 'dist/paper.json')
annotation = read(SITE / 'qa/annotation-preservation.json')
assert certificate['status'] == 'verified' and certificate['sourceClosureFreshlyBuilt']
assert certificate['mainTheoremProved'] and certificate['mainSupremumProved']
assert checkpoint['complete'] and checkpoint['reused'] == 0 and not checkpoint['warningModules']
assert checks['status'] == 'passed' and checks['modulesVerified'] == certificate['modulesVerified']
assert sha(SITE / 'scripts/manuscript-baseline.tex') == revision['approvedBaselineSha256']
assert sha(ROOT / 'product RMT.tex') == revision['currentStandaloneSourceSha256']
assert sha(SITE / 'scripts/annotated-product-RMT.tex') == revision['currentAnnotatedSourceSha256']
assert annotation['originalRecoveredExactly']
assert sha(ROOT / 'product RMT.pdf') == sha(SITE / 'dist/downloads/ginibre-products.pdf') == pdf['sha256']
assert pdf['status'] == 'passed'
for item in certificate['artifacts']:
    assert sha(ROOT / item['source']).lower() == item['sourceSha256'].lower()
math_validation = read(SITE / 'scripts/math-validation.json')
assert not math_validation['errors']
installed = read(HERE / 'installed-lean.json')
assert installed['status'] == 'installed'
report = {
    'status': 'passed', 'checkedUtc': datetime.now(timezone.utc).isoformat(),
    'scope': 'Author-requested direct reconstruction with the actual marked reduced graph; marks and marked bivalent vertices remain.',
    'canonicalSourceSha256': revision['approvedBaselineSha256'],
    'desktopStandaloneSourceSha256': revision['currentStandaloneSourceSha256'],
    'annotatedSourceSha256': revision['currentAnnotatedSourceSha256'],
    'downloadAnnotatedTexSha256': sha(SITE / 'dist/downloads/product-RMT.tex'),
    'paperSha256': sha(SITE / 'dist/paper.json'),
    'canonicalManuscriptRecoveredByteExactly': True,
    'pdfSha256': pdf['sha256'], 'pdfPages': pdf['pages'],
    'mainTheoremUnchanged': True,
    'mainTheoremTexSha256': revision['currentMainTheoremSha256'],
    'mainTheoremLeanSourceSha256': sha(ROOT / 'GinibreProducts/Main/Theorem.lean'),
    'changes': [
        'Keep every prescribed marked corner and its supporting vertex in Gamma.',
        'Remove the auxiliary fully contracted graph, grouped diagram function and side-count alias from the manuscript.',
        'Restore an original mark by differentiating only its prescribed corner factor.',
        'Use one generating variable per face, sum marked bivalent local weights before trivalent weights, and estimate the actual Gamma counts.',
    ],
    'checks': checks, 'mathValidation': math_validation,
    'counts': {'statements': len(paper['statements']), 'figures': len(paper['figures']),
               'leanAnchors': len(paper['leanAnchors']), 'symbols': len(paper['symbols']),
               'equationLinks': len(paper['equationLinks']),
               'symbolOccurrences': len(paper['symbolOccurrences'])},
    'leanVerification': {
        'status': certificate['status'], 'modulesVerified': certificate['modulesVerified'],
        'checkedUtc': certificate['checkedUtc'], 'reused': checkpoint['reused'], 'warnings': 0,
        'certificateSha256': sha(ROOT / 'verification/main-completion-verified.json'),
        'permittedAxioms': certificate['permittedAxioms'],
    },
    'leanAlignment': {
        'installedModules': installed['modules'],
        'mainProof': 'The original closed theorem still uses internal retained-class regrouping. Its type and source are unchanged.',
        'directRouteScope': 'The actual retained-Gamma matching fibre is in a proved bijection with independent chain, tree and indexed marked-position data, with a finite raw-plan coefficient count. Compact end-decoration/transfer-matrix reindexing is a composed correspondence. The new individual-Gamma analytic limit remains a supporting-component correspondence; no old minimum-degree-three theorem is presented as that literal result.',
        'berryEsseen': 'The stronger one-face Berry-Esseen rate remains outside the literal formal scope; the required uniform convergence is proved.',
    },
    'nativeDocumentCompilation': 'passed for the original open TeX document',
    'pdfVisualReview': 'passed, independently reviewed',
    'browserQa': {
        'status': 'live-browser-unverified',
        'reason': 'The established browser-control infrastructure was unavailable; no live-browser layout pass is claimed.',
        'frontendRenderingTests': 'passed', 'frontendNavigationTests': 'passed',
    },
    'publication': 'Native private deployment is performed after this source package is committed.',
}
write(HERE / 'direct-marked-revision.json', report)
write(SITE / 'qa/direct-marked-revision.json', report)
write(SITE / 'qa/author-source-integration.json', report)
review_dir = SITE / 'qa/direct-marked-review'
review_dir.mkdir(exist_ok=True)
for name in ('final-math-review.md', 'final-readability-review.md', 'pdf-review.md',
             'pdf-independent-review.md', 'pdf-review.json', 'site-scope-audit.md',
             'site-new-target-review.md', 'site-complete-packet-mapping-review.md',
             'integration.json', 'installed-lean.json'):
    shutil.copyfile(HERE / name, review_dir / name)
write(SITE / 'qa/editor-compile.json', {
    'status': 'success', 'source': str(ROOT / 'product RMT.tex'),
    'sourceSha256': sha(ROOT / 'product RMT.tex'),
    'compiler': 'Codex built-in standalone LaTeX compiler',
    'editorPreserved': True,
})
print(json.dumps({'status': report['status'], 'modules': certificate['modulesVerified'],
                  'statements': len(paper['statements']), 'pages': pdf['pages']}))
