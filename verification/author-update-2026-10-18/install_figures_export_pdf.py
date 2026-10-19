from pathlib import Path
import hashlib
import json
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = Path(r'C:\Users\Guangyi Zou\Desktop\product RMT')
SITE = HERE.parents[1] / 'sites/ginibre-products'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
qa = json.loads((HERE / 'figure-qa.json').read_text(encoding='utf-8'))
assert qa['status'] == 'passed' and qa['allNineNativeBodiesMatchAuthor']
for item in qa['readyFiles']:
    assert sha(Path(item['source'])) == item['sha256']
for item in qa['readyFiles']:
    source = Path(item['source'])
    target = SITE / item['target']
    target.resolve().relative_to(SITE.resolve())
    shutil.copy2(source, target)
    assert sha(target) == item['sha256']
    if item['target'].startswith('scripts/figure_sources/'):
        root_target = ROOT / 'figures/source' / target.name
    elif item['target'].startswith('dist/figures/'):
        root_target = ROOT / 'figures' / target.name
    else:
        continue
    root_target.resolve().relative_to(ROOT.resolve())
    shutil.copy2(source, root_target)
    assert sha(root_target) == item['sha256']
source = ROOT / 'product RMT.tex'
intake = json.loads((HERE / 'intake.json').read_text(encoding='utf-8'))
assert sha(source) == intake['attachmentSha256']
passes = []
for number in (1, 2):
    result = subprocess.run([r'C:\texlive\2023\bin\windows\pdflatex.exe',
        '-interaction=nonstopmode', '-halt-on-error', '-no-shell-escape', source.name],
        cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (HERE / f'pdf-compile-pass-{number}.log').write_bytes(result.stdout)
    passes.append(result.returncode)
    if result.returncode:
        print(result.stdout[-5000:].decode('utf-8', errors='replace'))
        raise SystemExit(result.returncode)
assert sha(source) == intake['attachmentSha256']
pdf = ROOT / 'product RMT.pdf'
shutil.copy2(pdf, SITE / 'dist/downloads/ginibre-products.pdf')
report = {'status': 'compiled', 'passes': passes, 'pdf': str(pdf), 'pdfSha256': sha(pdf),
          'sourceSha256': sha(source), 'sitePdfSha256': sha(SITE / 'dist/downloads/ginibre-products.pdf'),
          'figure9PdfSha256': qa['chainFigurePdfSha256'], 'existingOriginalDocumentCompiledInPlace': True}
(HERE / 'pdf-export.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
print(json.dumps(report))
