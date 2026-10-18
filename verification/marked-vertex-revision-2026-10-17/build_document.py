"""Compile the exact current author source with its checked vector assets."""
from pathlib import Path
import hashlib
import json
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
SITE = HERE.parents[1] / 'sites/ginibre-products'
BUILD = SITE / 'paper-build/current-minor'
BUILD.mkdir(parents=True, exist_ok=True)
source = SITE / 'scripts/manuscript-baseline.tex'
shutil.copy2(source, BUILD / 'product-RMT.tex')
(BUILD / 'figures/source').mkdir(parents=True, exist_ok=True)
shutil.copy2(SITE / 'scripts/figure_sources/embedded-figures.tex', BUILD / 'figures/source/embedded-figures.tex')
for pdf in (SITE / 'dist/figures').glob('*.pdf'):
    shutil.copy2(pdf, BUILD / 'figures' / pdf.name)
passes = 0
for index in range(3):
    result = subprocess.run([r'C:\texlive\2023\bin\windows\pdflatex.exe', '-interaction=nonstopmode',
        '-halt-on-error', '-no-shell-escape', 'product-RMT.tex'], cwd=BUILD,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (HERE / f'pdflatex-pass-{index+1}.log').write_bytes(result.stdout)
    if result.returncode:
        raise RuntimeError(result.stdout.decode('utf-8', errors='replace')[-5000:])
    passes += 1
    log = (BUILD / 'product-RMT.log').read_text(encoding='utf-8', errors='replace')
    if index >= 1 and not any(x in log for x in ['Rerun to get', 'Label(s) may have changed', 'rerunfilecheck Warning']):
        break
warnings = [line for line in log.splitlines() if any(x in line for x in ['Warning:', 'Overfull', 'Underfull', 'Missing character'])]
assert not warnings, warnings
assert (BUILD / 'product-RMT.tex').read_bytes() == source.read_bytes()
print(json.dumps({'status': 'compiled', 'passes': passes,
    'pdfSha256': hashlib.sha256((BUILD / 'product-RMT.pdf').read_bytes()).hexdigest()}))
