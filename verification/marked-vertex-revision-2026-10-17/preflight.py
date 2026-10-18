from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime,timezone
import hashlib,json,os,subprocess,sys
HERE=Path(__file__).resolve().parent
SITE=HERE.parents[1]/'sites/ginibre-products'
ROOT=Path(r'C:\Users\Guangyi Zou\Desktop\product RMT')
NODE=Path(r'C:\Users\Guangyi Zou\.cache\codex-runtimes\codex-primary-runtime\dependencies\node\bin\node.exe')
SOURCE=SITE/'scripts/annotated-product-RMT.tex'
LOGS=HERE/'preflight';LOGS.mkdir(exist_ok=True)
TEMP=HERE/'test-temp';TEMP.mkdir(exist_ok=True)
ENV=dict(os.environ,PYTHONIOENCODING='utf-8',TEMP=str(TEMP),TMP=str(TEMP))
commands=[
 ('math',[sys.executable,'scripts/validate_math.py','--node',NODE]),
 ('parser',[sys.executable,'scripts/test_generate_paper.py','--source',SOURCE,'--lean-root',ROOT]),
 ('navigation',[sys.executable,'scripts/test_navigation_links.py']),
 ('packaging',[sys.executable,'scripts/test_package_manuscript.py']),
 ('frontend-render',[NODE,'frontend-tests/test-render.cjs']),
 ('frontend-navigation',[NODE,'frontend-tests/test-navigation.cjs']),
 ('statement-coverage',[sys.executable,'scripts/audit_statement_coverage.py','--source',SOURCE,'--lean-root',ROOT]),
 ('navigation-coverage',[sys.executable,'scripts/audit_navigation_coverage.py','--source',SOURCE,'--lean-root',ROOT]),
 ('proof-index-tests',[sys.executable,'scripts/test_proof_data.py']),
]
def run(item):
 name,command=item
 result=subprocess.run(list(map(str,command)),cwd=SITE,env=ENV,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8',errors='replace')
 (LOGS/(name+'.log')).write_text(result.stdout,encoding='utf-8',newline='')
 return {'name':name,'exitCode':result.returncode,'tail':result.stdout[-2500:] if result.returncode else result.stdout[-500:]}
with ThreadPoolExecutor(max_workers=4) as pool:
 checks=list(pool.map(run,commands))
report={'status':'passed' if all(x['exitCode']==0 for x in checks) else 'failed','checkedUtc':datetime.now(timezone.utc).isoformat(),'checks':checks}
(HERE/'preflight.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8',newline='')
print(json.dumps(report))
sys.exit(report['status']!='passed')
