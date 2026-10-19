"""Continue final artifact checks only after this exact fresh run is certified."""
from datetime import datetime, timezone
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = Path(r'C:\Users\Guangyi Zou\Desktop\product RMT')
SITE = HERE.parents[1] / 'sites/ginibre-products'
RUN_ID = '3857ac37-3214-4589-b321-dfe5571c734d'
ENV = dict(os.environ, PYTHONIOENCODING='utf-8')
LOGS = HERE / 'final-artifact-checks'
LOGS.mkdir(exist_ok=True)
steps = []

def read(path):
    return json.loads(path.read_text(encoding='utf-8-sig'))

deadline = time.monotonic() + 6 * 3600
while True:
    if time.monotonic() > deadline:
        raise TimeoutError('The selected fresh run was not certified within six hours.')
    try:
        checkpoint = read(ROOT / 'verification/parallel-checkpoint.json')
        certificate = read(ROOT / 'verification/main-completion-verified.json')
        assert checkpoint['runId'] == RUN_ID, 'A different fresh run replaced the selected run.'
        if checkpoint['complete'] and certificate['modulesVerified'] == checkpoint['modules']:
            cert_time = datetime.fromisoformat(certificate['checkedUtc'].replace('Z', '+00:00'))
            run_time = datetime.fromisoformat(checkpoint['startedUtc'])
            if cert_time > run_time:
                break
    except (json.JSONDecodeError, OSError):
        pass
    time.sleep(5)

for name in ('validate_fresh_direct_audit.py', 'check_site.py', 'update_current_qa.py', 'install_docs.py'):
    result = subprocess.run([sys.executable, str(HERE / name)], cwd=HERE.parents[1], env=ENV,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf-8', errors='replace')
    (LOGS / (name + '.log')).write_text(result.stdout, encoding='utf-8', newline='')
    steps.append({'script': name, 'exitCode': result.returncode})
    print(json.dumps(steps[-1]), flush=True)
    if result.returncode:
        print(result.stdout[-6000:], flush=True)
        raise SystemExit(result.returncode)
shutil.copyfile(HERE / 'site-checks/parser.log', SITE / 'scripts/content-tests.log')
receipt = {
    'status': 'passed', 'checkedUtc': datetime.now(timezone.utc).isoformat(),
    'freshRunId': RUN_ID, 'certificateCheckedUtc': certificate['checkedUtc'],
    'modulesVerified': certificate['modulesVerified'], 'steps': steps,
}
(HERE / 'final-artifact-checks.json').write_text(json.dumps(receipt, indent=2) + '\n', encoding='utf-8', newline='')
print(json.dumps({'status': receipt['status'], 'modulesVerified': receipt['modulesVerified']}), flush=True)
