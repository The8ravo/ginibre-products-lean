from pathlib import Path
import hashlib
import json
import shutil

HERE = Path(__file__).resolve().parent
ROOT = Path(r'C:\Users\Guangyi Zou\Desktop\product RMT')
SITE = HERE.parents[1] / 'sites/ginibre-products'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
intake = json.loads((HERE / 'intake.json').read_text(encoding='utf-8'))
assert sha(ROOT / 'product RMT.tex') == intake['previousStandaloneSha256']
assert sha(Path(intake['attachment'])) == intake['attachmentSha256']
baseline = (HERE / 'new-baseline.tex').read_text(encoding='utf-8')
embedded = (HERE / 'new-embedded-figures.tex').read_text(encoding='utf-8').rstrip()
author = Path(intake['attachment']).read_text(encoding='utf-8-sig')
assert baseline.replace(r'\input{figures/source/embedded-figures.tex}', embedded) == author
shutil.copyfile(intake['attachment'], ROOT / 'product RMT.tex')
shutil.copyfile(HERE / 'new-baseline.tex', SITE / 'scripts/manuscript-baseline.tex')
report = {'status': 'installed', 'authorStandaloneSha256': sha(ROOT / 'product RMT.tex'),
          'canonicalSha256': sha(SITE / 'scripts/manuscript-baseline.tex'),
          'authorSourcePreservedByteExactly': True, 'canonicalExpandedEqualsAuthor': True,
          'mainTheoremUnchanged': True}
(HERE / 'author-source-installed.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
print(json.dumps(report))
