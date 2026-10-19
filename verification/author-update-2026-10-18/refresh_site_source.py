from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = Path(r'C:\Users\Guangyi Zou\Desktop\product RMT')
SITE = HERE.parents[1] / 'sites/ginibre-products'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
intake = json.loads((HERE / 'intake.json').read_text(encoding='utf-8'))
revision_path = SITE / 'qa/manuscript-revision.json'
if not (HERE / 'before-manuscript-revision.json').exists():
    shutil.copy2(revision_path, HERE / 'before-manuscript-revision.json')
previous = json.loads((HERE / 'before-manuscript-revision.json').read_text(encoding='utf-8'))
assert sha(SITE / 'scripts/manuscript-baseline.tex') == intake['newBaselineSha256']
assert sha(ROOT / 'product RMT.tex') == intake['attachmentSha256']
revision = dict(previous)
revision.update(status='author-supplied-source-update',
    approvedBaselineSha256=intake['newBaselineSha256'],
    previousBaselineSha256=previous['approvedBaselineSha256'],
    previousAnnotatedSourceSha256=previous['currentAnnotatedSourceSha256'],
    currentStandaloneSourceSha256=intake['attachmentSha256'],
    authorAttachmentId='89e1cd53-5411-447a-a903-b0dfc08fbb9b',
    authorAttachmentStandaloneSha256=intake['attachmentSha256'],
    sourceIdentityNote='The open standalone TeX is the author attachment byte for byte. Expanding the canonical figure input recovers its text exactly.',
    scope='Author-supplied exposition and Figure 9 label revision; all numbered statements and the main theorem are unchanged.',
    nativeTexCompilation='pending')
revision_path.write_text(json.dumps(revision, indent=2) + '\n', encoding='utf-8')
env = dict(os.environ, PYTHONIOENCODING='utf-8')
commands = [
    ['scripts/build_proof_data.py', '--project', str(ROOT), '--output', str(SITE / 'dist')],
    ['scripts/annotate_manuscript.py', '--source', 'scripts/manuscript-baseline.tex', '--lean-root', str(ROOT)],
    ['scripts/annotate_navigation.py', '--source', 'scripts/annotated-product-RMT.tex', '--original', 'scripts/manuscript-baseline.tex'],
    ['scripts/generate_paper.py', '--source', 'scripts/annotated-product-RMT.tex', '--lean-root', str(ROOT)],
]
for command in commands:
    subprocess.run([sys.executable, *command], cwd=SITE, env=env, check=True)
revision['currentAnnotatedSourceSha256'] = sha(SITE / 'scripts/annotated-product-RMT.tex')
revision_path.write_text(json.dumps(revision, indent=2) + '\n', encoding='utf-8')
manifest = json.loads((HERE / 'lean-pruning-manifest.json').read_text(encoding='utf-8'))
removed = []
for item in manifest['removedModules']:
    path = SITE / 'dist/sources' / item['relativePath']
    if path.exists():
        path.resolve().relative_to((SITE / 'dist/sources').resolve())
        assert sha(path) == item['sha256']
        path.unlink()
        removed.append(str(path.relative_to(SITE)))
(HERE / 'site-source-updated.json').write_text(json.dumps({
    'status': 'updated', 'annotatedSha256': revision['currentAnnotatedSourceSha256'],
    'canonicalSha256': revision['approvedBaselineSha256'], 'removedSourceCopies': removed,
}, indent=2) + '\n', encoding='utf-8')
