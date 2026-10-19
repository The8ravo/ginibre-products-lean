"""Install explicitly selected, frozen direct-marked proof modules.

No existing theorem is changed. The full root audit is rebuilt afresh next.
The JSON input must list every selected staged source and its reviewed hash.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import shutil

HERE = Path(__file__).resolve().parent
ROOT = Path(r'C:\Users\Guangyi Zou\Desktop\product RMT')
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
parser = argparse.ArgumentParser()
parser.add_argument('manifest', type=Path)
args = parser.parse_args()
manifest = json.loads(args.manifest.read_text(encoding='utf-8-sig'))
assert manifest['status'] == 'frozen'
assert sha(ROOT / 'GinibreProducts/Main/Theorem.lean') == '50edb83da2b30c0239b6cb4bb374a21074cdee93bffcc661d9909d913b8ec6ab'
items = manifest['modules']
assert len({x['module'] for x in items}) == len(items)
for item in items:
    assert re.fullmatch(r'GinibreProducts\.(?:Ribbon|Decorations|Estimates|Limits)\.[A-Za-z][A-Za-z0-9]*', item['module'])
    source = Path(item['source'])
    source.resolve().relative_to(HERE.resolve())
    assert sha(source).lower() == item['sourceSha256'].lower(), source
    target = ROOT / (item['module'].replace('.', '/') + '.lean')
    assert not target.exists() or target.read_bytes() == source.read_bytes(), target
    text = source.read_text(encoding='utf-8-sig')
    assert not re.search(r'\b(?:sorry|admit|native_decide|implemented_by)\b', text)
    for dep in re.findall(r'^import\s+(\S+)', text, re.M):
        assert dep.startswith(('Mathlib.', 'GinibreProducts.')), (source, dep)
audit_targets = list(dict.fromkeys(manifest['auditTargets']))
assert audit_targets and all(re.fullmatch(r'GinibreProducts\.[A-Za-z0-9_.]+', name) for name in audit_targets)
audit = '\n'.join('import ' + x['module'] for x in items) + '\n\n'
audit += '/-! Direct marked-corner interfaces. The two closed main targets are audited separately. -/\n\n'
audit += '\n'.join('#print axioms ' + name for name in audit_targets) + '\n'
target_audit = ROOT / 'Audit/DirectMarked.lean'
if target_audit.exists() and target_audit.read_text(encoding='utf-8') != audit:
    previous = json.loads((HERE / 'installed-lean.json').read_text(encoding='utf-8'))
    assert sha(target_audit) == previous['auditSourceSha256'], 'The installed audit was edited outside this task.'
root_audit = ROOT / 'Audit.lean'
expected = b'import GinibreProducts\nimport Audit.MainCompletion\nimport Audit.MarkedVertices\n'
actual = root_audit.read_bytes().replace(b'\r\n', b'\n')
assert actual == expected or actual == expected + b'import Audit.DirectMarked\n'
for item in items:
    target = ROOT / (item['module'].replace('.', '/') + '.lean')
    target.parent.mkdir(exist_ok=True, parents=True)
    shutil.copyfile(item['source'], target)
target_audit.write_text(audit, encoding='utf-8', newline='\n')
root_audit.write_bytes(expected + b'import Audit.DirectMarked\n')
report = {'status': 'installed', 'modules': [{'module': x['module'],
    'source': x['module'].replace('.', '/') + '.lean', 'sourceSha256': x['sourceSha256'].lower()} for x in items],
    'auditSource': 'Audit/DirectMarked.lean', 'auditSourceSha256': sha(target_audit),
    'auditTargets': audit_targets, 'expectedAuditCount': len(audit_targets),
    'mainTheoremSourceUnchanged': True, 'fullFreshVerification': 'required next'}
(HERE / 'installed-lean.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
print(json.dumps({'installedModules': len(items), 'auditTargets': len(audit_targets), 'mainSourceUnchanged': True}))
