from pathlib import Path
import hashlib,json,re,shutil
HERE=Path(__file__).resolve().parent
SITE=HERE.parents[1]/'sites/ginibre-products'
ROOT=Path(r'C:\Users\Guangyi Zou\Desktop\product RMT')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report=json.loads((HERE/'pdf-qa.json').read_text(encoding='utf-8'))
assert report['visualReview']['status']=='passed'
pdf=Path(report['pdf']);assert sha(pdf)==report['sha256']
for target in [ROOT/'product RMT.pdf',SITE/'dist/downloads/ginibre-products.pdf']:
    shutil.copy2(pdf,target)
index=SITE/'dist/index.html'
html,count=re.subn(r'downloads/ginibre-products\.pdf\?v=[a-f0-9]+',
    'downloads/ginibre-products.pdf?v='+report['sha256'][:12],index.read_text(encoding='utf-8'))
assert count==1
index.write_text(html,encoding='utf-8',newline='')
print(json.dumps({'pdfInstalled':True,'pages':report['pages'],'sha256':report['sha256']}))
