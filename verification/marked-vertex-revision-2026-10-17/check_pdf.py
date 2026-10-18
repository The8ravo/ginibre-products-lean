"""Check and render the current PDF before publishing its new notation."""
from pathlib import Path
from collections import Counter
import hashlib, json, re, subprocess, sys
from PIL import Image, ImageOps, ImageDraw
import pdfplumber
from pypdf import PdfReader

HERE=Path(__file__).resolve().parent
SITE=HERE.parents[1]/'sites/ginibre-products'
BUILD=SITE/'paper-build/current-minor'
PDF=BUILD/'product-RMT.pdf'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
reader=PdfReader(PDF)
pages=[]; footers=[]; undefined=[]; replacement=[]; texts=[]
with pdfplumber.open(PDF) as document:
    for i,p in enumerate(document.pages,1):
        text=p.extract_text() or ''
        texts.append(text)
        if '??' in text: undefined.append(i)
        if '\ufffd' in text: replacement.append(i)
        chars=p.chars
        outside=[c for c in chars if c['x0'] < -0.01 or c['x1'] > p.width+.01 or c['top'] < -.01 or c['bottom'] > p.height+.01]
        pages.append(dict(page=i,pageSize=[p.width,p.height],textBounds=[round(min(c[k] for c in chars),2) for k in ['x0','top']]+[round(max(c[k] for c in chars),2) for k in ['x1','bottom']],outsidePageCharacters=len(outside)))
        last=text.splitlines()[-1] if text else ''
        footers.append(dict(page=i,lastTextLine=last,matchesExpectedPageNumber=last==str(i)))
assert not undefined and not replacement and all(p['outsidePageCharacters']==0 for p in pages)
assert all(p['matchesExpectedPageNumber'] for p in footers)
destinations=reader.named_destinations
missing=[]; links=Counter(); fonts={}
def resource_fonts(resources):
    if not resources:return
    resources=resources.get_object()
    for ref in resources.get('/Font',{}).get_object().values() if '/Font' in resources else []:
        font=ref.get_object()
        name=str(font.get('/BaseFont',''))
        descriptor=font.get('/FontDescriptor')
        embedded=descriptor is not None and any(k in descriptor.get_object() for k in ['/FontFile','/FontFile2','/FontFile3'])
        fonts[name]=dict(font=name,subtype=str(font['/Subtype']),embedded=embedded)
    for obj in resources.get('/XObject',{}).get_object().values() if '/XObject' in resources else []:
        resource_fonts(obj.get_object().get('/Resources'))
for page in reader.pages:
    resource_fonts(page.get('/Resources'))
    for ann in page.get('/Annots',[]):
        annotation=ann.get_object(); action=annotation.get('/A')
        if action:
            action=action.get_object();typ=str(action.get('/S',''));links[typ]+=1
            target=action.get('/D') if typ=='/GoTo' else None
            if isinstance(target,str) and target not in destinations:missing.append(target)
assert not missing and fonts and all(f['embedded'] for f in fonts.values())
log=(BUILD/'product-RMT.log').read_text(encoding='utf-8',errors='replace')
warnings=[s for s in log.splitlines() if any(x in s for x in ['Warning:','Overfull','Underfull','Missing character','! '])]
assert not warnings
figure5=[i for i,t in enumerate(texts,1) if re.search(r'Figure\s+5:',t)]
assert len(figure5)==1
assert '\u03a5' in texts[figure5[0]-1] and '\u0393' in texts[figure5[0]-1]
render=HERE/'render';render.mkdir(exist_ok=True)
subprocess.run([r'C:\texlive\2023\bin\windows\pdftoppm.exe','-r','90','-png',str(PDF),str(render/'page')],check=True,capture_output=True)
images=sorted(render.glob('page-*.png'))
assert len(images)==len(reader.pages)
for first in range(0,len(images),6):
    sheet=Image.new('RGB',(1040,1580),'#d6d6d6');draw=ImageDraw.Draw(sheet)
    for k,p in enumerate(images[first:first+6]):
        with Image.open(p) as original:
            thumbnail=ImageOps.contain(original,(500,500))
            x=(k%2)*520+(520-thumbnail.width)//2
            y=(k//2)*526+22
            sheet.paste(thumbnail,(x,y))
            draw.text(((k%2)*520+12,(k//2)*526+5),f'Page {first+k+1}',fill='black')
    sheet.save(HERE/f'contact-{first//6+1}.jpg',quality=92)
figure_pages={str(f):[i for i,t in enumerate(texts,1) if re.search(r"Figure\s+"+str(f)+r":",t)][0] for f in range(1,10)}
details=sorted(set(figure_pages[str(f)] for f in [2,5,7,9]))
for page in details:
    subprocess.run([r'C:\texlive\2023\bin\windows\pdftoppm.exe','-f',str(page),'-l',str(page),'-scale-to','1600','-png','-singlefile',str(PDF),str(HERE/f'detail-{page}')],check=True,capture_output=True)
report=dict(status='automated-checks-passed-awaiting-visual-review',pdf=str(PDF),sha256=sha(PDF),pages=len(reader.pages),
    undefinedReferencePages=undefined,replacementCharacterPages=replacement,pageBounds=pages,
    fonts=list(fonts.values()),missingNamedDestinations=missing,namedDestinationCount=len(destinations),links=dict(links),
    pageFooters=footers,figure5Page=figure5[0],figurePages=figure_pages,sourceSha256=sha(SITE/'scripts/manuscript-baseline.tex'),
    source_tex='scripts/manuscript-baseline.tex',source_tex_sha256=sha(SITE/'scripts/manuscript-baseline.tex'),
    download_pdf='dist/downloads/ginibre-products.pdf',download_pdf_sha256=sha(PDF),
    matching_annotated_tex_sha256=sha(SITE/'scripts/annotated-product-RMT.tex'),annotationsStripToExactPdfSource='pending-updated-annotations',
    compileLogSha256=sha(BUILD/'product-RMT.log'),compileWarnings=warnings,
    figureHashes={p.name:sha(p) for p in sorted((BUILD/'figures').glob('*.pdf'))},
    contactSheets=[f'contact-{i}.jpg' for i in range(1,(len(images)+5)//6+1)],detailPagesAt1600px=details,
    scope='Minor author revisions: Figure2 endpoint colors, diagram-function sums, and simplified Sections2–3; full PDF compilation and layout checks.')
(HERE/'pdf-qa.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:report[k] for k in ['status','pages','sha256','figure5Page','detailPagesAt1600px']}))
