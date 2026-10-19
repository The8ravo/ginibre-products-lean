from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
def read(path):
    return json.loads(path.read_text(encoding='utf-8-sig'))
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
local = read(HERE / 'lean-final/production-local-verification.json')
assert local['status'] == 'verified'
modules = [{'module': x['module'], 'source': x['source'], 'sourceSha256': x['sourceSha256']}
           for x in local['modules']]
coeff = read(HERE / 'lean-coeff/verification.json')
assert coeff['status'] == 'verified'
modules += [{'module': x['module'], 'source': x['source'], 'sourceSha256': x['sourceSha256']}
            for x in coeff['artifacts']]
integral = read(HERE / 'lean-integral/verification.json')
integral_source = HERE / 'lean-integral' / integral['productionSource']
modules += [{'module': integral['productionSource'].removesuffix('.lean').replace('/', '.'),
             'source': str(integral_source), 'sourceSha256': integral['sourceSha256']}]
packet = read(HERE / 'lean-packet/final/components-frozen.json')
assert packet['status'] == 'frozen'
for x in packet['files']:
    path = Path(x['final'])
    name = path.relative_to(HERE / 'lean-packet/final').with_suffix('').as_posix().replace('/', '.')
    modules += [{'module': name, 'source': str(path), 'sourceSha256': x['sha256']}]
assert len({x['module'] for x in modules}) == len(modules)
for x in modules:
    assert sha(Path(x['source'])).lower() == x['sourceSha256'].lower(), x['module']
targets = re.findall(r'^#print axioms\s+(\S+)',
    (HERE / 'lean-final/Audit/DirectMarkedLocal.lean').read_text(encoding='utf-8-sig'), re.M)
targets += coeff['audit']['targets']
targets += ['GinibreProducts.Limits.RetainedGraphIntegral.' + name for name in integral['axiomAudit']['targets']]
targets += packet.get('auditTargets', [])
selected = {x['module'].replace('.', '/') + '.lean' for x in modules}
for item in read(HERE / 'site-final-target-plan.json')['items']:
    if item['productionFile'] in selected:
        targets += [x['qualifiedName'] for x in item['targets']]
out = {'status': 'frozen', 'scope': 'Selected direct marked-corner proof modules; full fresh root verification still required.',
       'modules': modules, 'auditTargets': list(dict.fromkeys(targets))}
(HERE / 'selected-lean.json').write_text(json.dumps(out, indent=2) + '\n', encoding='utf-8')
print(json.dumps({'selectedModules': len(modules), 'selectedAxiomTargets': len(out['auditTargets'])}))
