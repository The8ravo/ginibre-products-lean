"""Static continuity of proof sources; this does not run or certify a new build."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import runpy
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = Path(r'C:\Users\Guangyi Zou\Desktop\product RMT')
SITE = HERE.parents[1] / 'sites/ginibre-products'
GIT = r'C:\Program Files\Git\cmd\git.exe'
PREVIOUS = '55b5e674d74559e944772841db882e3443129f85'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
digest = lambda b: hashlib.sha256(b).hexdigest()

def old_blob(path):
    return subprocess.check_output([GIT, '--no-optional-locks', '-C', str(ROOT), 'show', PREVIOUS + ':' + path])

certificate_path = ROOT / 'verification/main-completion-verified.json'
old_raw = old_blob('verification/main-completion-verified.json')
assert certificate_path.read_bytes() == old_raw
assert digest(old_raw) == '3435310ac6eea3e5ed87ab1a9b3c60d418db8d4e9d45c33fa0ff1a3aaa4c1b3e'
certificate = json.loads(old_raw.decode('utf-8-sig'))
assert certificate['status'] == 'verified' and certificate['modulesVerified'] == 580
(HERE / 'previous-verification.json').write_bytes(old_raw)
checkpoint_path = ROOT / 'verification/parallel-checkpoint.json'
shutil.copy2(checkpoint_path, HERE / 'cancelled-checkpoint.json')
checkpoint = json.loads((HERE / 'cancelled-checkpoint.json').read_text(encoding='utf-8-sig'))
assert not checkpoint['complete'] and checkpoint['completed'] == 131 and checkpoint['modules'] == 578
assert checkpoint['warningCount'] == 0
# Restore the last completed log that the cancelled attempt had overwritten.
# The partial attempt is retained separately in this review's fresh-console.log.
build_raw = old_blob(certificate['buildLog'])
assert digest(build_raw).upper() == certificate['buildLogSha256']
(ROOT / certificate['buildLog']).write_bytes(build_raw)
assert sha(ROOT / certificate['auditLog']).upper() == certificate['auditLogSha256']
for item in certificate['tools']:
    assert sha(ROOT / item['path']).upper() == item['sha256']
module = runpy.run_path(str(ROOT / 'verification/BuildLean.py'), run_name='static_source_continuity')
paths, imports, ordered, _ = module['graph'](ROOT)
assert len(ordered) == 578
manifest = json.loads((HERE / 'lean-pruning-manifest.json').read_text(encoding='utf-8'))
old_sources = {item['module']: item for item in certificate['artifacts']}
removed = {item['module'] for item in manifest['removedModules']}
assert set(old_sources) - set(ordered) == removed
assert not set(ordered) - set(old_sources)
edits = {item['module']: item for item in manifest['edits']}
rows = []
for name in ordered:
    previous = old_sources[name]
    current = sha(paths[name])
    unchanged = current == previous['sourceSha256'].lower()
    if not unchanged:
        edit = edits[name]
        assert current == edit['newSha256'] and previous['sourceSha256'].lower() == edit['oldSha256']
        old_lines = old_blob(edit['relativePath']).splitlines(keepends=True)
        retained = [line for line in old_lines if line.decode('utf-8').strip() not in edit['deletedLines']]
        assert b''.join(retained) == paths[name].read_bytes()
        assert all(line.startswith(('import ', '#print axioms ')) for line in edit['deletedLines'])
    rows.append({'module': name, 'source': previous['source'], 'sourceSha256': current,
                 'previousSourceSha256': previous['sourceSha256'].lower(), 'unchanged': unchanged})
assert {row['module'] for row in rows if not row['unchanged']} == set(edits)
main_modules = set()
def visit(name):
    if name in main_modules:
        return
    main_modules.add(name)
    for imported in imports[name]:
        visit(imported)
visit('GinibreProducts.Main.Theorem')
assert len(main_modules) == 539
assert all(row['unchanged'] for row in rows if row['module'] in main_modules)
for item in manifest['removedModules']:
    assert not (ROOT / item['relativePath']).exists()
    assert digest(old_blob(item['relativePath'])) == item['sha256']
report = {
    'status': 'passed', 'checkedUtc': datetime.now(timezone.utc).isoformat(),
    'verificationPolicy': 'previous-verification-retained-author-declined-rerun',
    'previousSourceCommit': PREVIOUS, 'previousCertificateSha256': digest(old_raw),
    'previousCheckedUtc': certificate['checkedUtc'], 'previousModulesVerified': 580,
    'currentModules': 578, 'mainProofModules': 539,
    'mainProofSourceClosureUnchanged': True, 'allRetainedMathematicalSourcesUnchanged': True,
    'currentSourceClosureFreshlyBuilt': False, 'fullRerunCompleted': False,
    'repeatRunCancelled': True, 'noLeanCommandsAfterCancellation': True,
    'cancelledRun': {'completed': 131, 'modules': 578, 'complete': False,
        'reason': 'author-requested-no-repeat-verification',
        'checkpointSha256': sha(HERE / 'cancelled-checkpoint.json'),
        'consoleSha256': sha(HERE / 'fresh-console.log')},
    'sourceRows': rows, 'mainProofModuleNames': sorted(main_modules),
    'changedAuditModules': manifest['edits'], 'removedModules': manifest['removedModules'],
    'tools': certificate['tools'], 'previousBuildLogSha256': digest(build_raw),
    'currentMainTheoremSourceSha256': sha(ROOT / 'GinibreProducts/Main/Theorem.lean'),
    'scope': 'Static source and dependency comparison only. Prior kernel verification is retained; no new compiler or axiom audit is claimed.',
}
raw = (json.dumps(report, indent=2) + '\n').encode('utf-8')
(HERE / 'source-continuity.json').write_bytes(raw)
(SITE / 'qa/author-source-continuity.json').write_bytes(raw)
print(json.dumps({k: report[k] for k in ('status', 'previousModulesVerified', 'currentModules', 'mainProofModules', 'fullRerunCompleted')}))
