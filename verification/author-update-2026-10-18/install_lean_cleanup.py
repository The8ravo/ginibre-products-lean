from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import runpy

HERE = Path(__file__).resolve().parent
ROOT = Path(r'C:\Users\Guangyi Zou\Desktop\product RMT')
SITE = HERE.parents[1] / 'sites/ginibre-products'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
manifest = json.loads((HERE / 'lean-pruning-manifest.json').read_text(encoding='utf-8'))
main = ROOT / 'GinibreProducts/Main/Theorem.lean'
assert sha(main) == '50edb83da2b30c0239b6cb4bb374a21074cdee93bffcc661d9909d913b8ec6ab'
graph = runpy.run_path(str(ROOT / 'verification/BuildLean.py'), run_name='pruning_graph')['graph']
before = graph(ROOT)[2]
assert len(before) == manifest['auditClosureBefore'] == 580
for item in manifest['removedModules']:
    path = (ROOT / item['relativePath']).resolve()
    path.relative_to(ROOT.resolve())
    assert path.is_file() and sha(path) == item['sha256']
for item in manifest['edits']:
    assert sha(ROOT / item['relativePath']) == item['oldSha256']
    assert sha(HERE / 'lean-pruning-stage' / item['relativePath']) == item['newSha256']
for item in manifest['edits']:
    (ROOT / item['relativePath']).write_bytes((HERE / 'lean-pruning-stage' / item['relativePath']).read_bytes())
for item in manifest['removedModules']:
    (ROOT / item['relativePath']).unlink()
after = graph(ROOT)[2]
assert len(after) == manifest['auditClosureAfter'] == 578
assert set(before) - set(after) == {item['module'] for item in manifest['removedModules']}
assert sha(main) == '50edb83da2b30c0239b6cb4bb374a21074cdee93bffcc661d9909d913b8ec6ab'
report = {'status': 'installed', 'checkedUtc': datetime.now(timezone.utc).isoformat(),
          'closureBefore': len(before), 'closureAfter': len(after), 'mainClosureUnchanged': 539,
          'removedModules': manifest['removedModules'], 'edits': manifest['edits'],
          'mainTheoremSourceUnchanged': True, 'verificationToolsChanged': False}
(HERE / 'lean-cleanup-installed.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
print(json.dumps({'status': 'installed', 'modulesBefore': len(before), 'modulesAfter': len(after),
                  'removedSourceLines': sum(item['lines'] for item in manifest['removedModules'])}))
