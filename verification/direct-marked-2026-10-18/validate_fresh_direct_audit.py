"""Bind the strict direct-route axiom audit to the final fresh closure."""
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = Path(r'C:\Users\Guangyi Zou\Desktop\product RMT')
PWSH = Path(r'C:\Users\Guangyi Zou\.cache\codex-runtimes\codex-primary-runtime\dependencies\native\powershell\pwsh.exe')

def read(path):
    return json.loads(path.read_text(encoding='utf-8-sig'))

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

certificate = read(ROOT / 'verification/main-completion-verified.json')
checkpoint = read(ROOT / 'verification/parallel-checkpoint.json')
installed = read(HERE / 'installed-lean.json')
assert certificate['status'] == 'verified' and certificate['sourceClosureFreshlyBuilt']
assert certificate['mainTheoremProved'] and certificate['mainSupremumProved']
assert checkpoint['complete'] and checkpoint['reused'] == 0
assert checkpoint['completed'] == checkpoint['modules'] == certificate['modulesVerified']
assert checkpoint['warningsAsErrors'] and checkpoint['warningCount'] == 0 and not checkpoint['warningModules']
assert datetime.fromisoformat(certificate['checkedUtc'].replace('Z', '+00:00')) > datetime.fromisoformat(checkpoint['startedUtc'])
sources = {item['module']: item for item in certificate['artifacts']}
audit = sources['Audit.DirectMarked']
source = ROOT / audit['source']
assert sha(source).lower() == audit['sourceSha256'].lower()
assert sha(ROOT / audit['object']).lower() == audit['objectSha256'].lower()
assert installed['expectedAuditCount'] == 152
expected = [line.removeprefix('#print axioms ').strip() for line in source.read_text(encoding='utf-8-sig').splitlines() if line.startswith('#print axioms ')]
assert len(expected) == len(set(expected)) == installed['expectedAuditCount']
assert expected == installed['auditTargets']
for item in installed['modules']:
    assert sha(ROOT / item['source']).lower() == item['sourceSha256'].lower()
    assert sources[item['module']]['sourceSha256'].lower() == item['sourceSha256'].lower()
validator = ROOT / 'verification/VerifyAxiomAudit.ps1'
tool = next(item for item in certificate['tools'] if item['path'] == 'verification/VerifyAxiomAudit.ps1')
assert sha(validator).lower() == tool['sha256'].lower()
raw = ROOT / 'verification/parallel-module-logs/Audit.DirectMarked.log'
assert datetime.fromtimestamp(raw.stat().st_mtime, timezone.utc) >= datetime.fromisoformat(checkpoint['startedUtc'])
log = HERE / 'direct-axiom-audit.log'
shutil.copyfile(raw, log)
result = subprocess.run([str(PWSH), '-NoProfile', '-File', str(validator), '-AuditSource', str(source), '-AuditLog', str(log), '-ExpectedCount', str(len(expected))], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf-8', errors='replace')
validation = HERE / 'direct-axiom-validation.log'
validation.write_text(result.stdout, encoding='utf-8', newline='')
assert result.returncode == 0, result.stdout
receipt = {
    'status': 'passed', 'checkedUtc': datetime.now(timezone.utc).isoformat(),
    'freshRunId': checkpoint['runId'], 'freshStartedUtc': checkpoint['startedUtc'],
    'certificateCheckedUtc': certificate['checkedUtc'],
    'certificateSha256': sha(ROOT / 'verification/main-completion-verified.json'),
    'modulesVerified': certificate['modulesVerified'], 'reused': 0, 'warnings': 0,
    'selectedDeclarations': len(expected), 'auditSource': audit['source'],
    'auditSourceSha256': sha(source), 'auditObjectSha256': sha(ROOT / audit['object']),
    'rawAuditLogSha256': sha(log), 'validationLogSha256': sha(validation),
    'validatorSha256': sha(validator), 'exitCode': result.returncode,
    'permittedAxioms': certificate['permittedAxioms'], 'targets': expected,
}
(HERE / 'direct-axiom-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n', encoding='utf-8', newline='')
print(json.dumps({k: receipt[k] for k in ('status', 'selectedDeclarations', 'modulesVerified', 'warnings', 'reused')}))
