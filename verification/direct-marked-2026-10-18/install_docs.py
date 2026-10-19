from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = Path(r'C:\Users\Guangyi Zou\Desktop\product RMT')
SITE = HERE.parents[1] / 'sites/ginibre-products'
def read(path):
    return json.loads(path.read_text(encoding='utf-8-sig'))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
certificate = read(ROOT / 'verification/main-completion-verified.json')
checkpoint = read(ROOT / 'verification/parallel-checkpoint.json')
checks = read(HERE / 'site-checks.json')
manifest = read(HERE / 'delivery-docs/manifest.json')
assert certificate['status'] == 'verified' and certificate['sourceClosureFreshlyBuilt']
assert checkpoint['complete'] and checkpoint['reused'] == 0 and not checkpoint['warningModules']
assert checks['status'] == 'passed' and checks['modulesVerified'] == certificate['modulesVerified']
modules = {x['module'] for x in certificate['artifacts']}
required = {'GinibreProducts.Ribbon.RetainedTracePacketCounting',
            'GinibreProducts.Ribbon.RetainedTracePacketEquiv',
            'GinibreProducts.Ribbon.PointedCornerDerivative',
            'GinibreProducts.Decorations.MarkedGraphCriticalMass',
            'GinibreProducts.Estimates.MarkedCornerAsymptotic'}
assert required <= modules
for item in certificate['artifacts']:
    assert sha(ROOT / item['source']).lower() == item['sourceSha256'].lower()
proof = read(SITE / 'dist/proof-data.json')
names = {d['name'] for m in proof['modules'] for d in m['declarations']}
assert manifest['requiredNewPublicTarget'] in names
for name, digest in manifest['inputs'].items():
    assert sha(Path(name)) == digest, 'A documentation input changed: ' + name
paper = read(SITE / 'dist/paper.json')
pdf = read(HERE / 'pdf-review.json')
values = {'modules': str(certificate['modulesVerified']), 'checkedUtc': certificate['checkedUtc'],
          'statements': str(len(paper['statements'])), 'pages': str(pdf['pages'])}
outputs = [(HERE / 'delivery-docs/README.md', ROOT / 'README.md'),
           (HERE / 'delivery-docs/STATUS.md', ROOT / 'STATUS.md'),
           (HERE / 'delivery-docs/scripts-README.md', SITE / 'scripts/README.md')]
report = []
for source, target in outputs:
    assert sha(source) == manifest['outputs'][source.name]
    text = source.read_text(encoding='utf-8')
    for name, value in values.items():
        text = text.replace('{{' + name + '}}', value)
    assert '{{' not in text
    target.write_text(text, encoding='utf-8', newline='\n')
    report.append({'path': str(target), 'sha256': sha(target)})
(HERE / 'documentation-installed.json').write_text(json.dumps({
    'status': 'installed', 'certificateCheckedUtc': certificate['checkedUtc'], 'files': report},
    indent=2) + '\n', encoding='utf-8')
print(json.dumps({'installedDocuments': len(report), **values}))
