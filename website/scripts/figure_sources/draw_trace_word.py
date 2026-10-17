"""Render the native trace-word diagram as a vector SVG for the paper website."""
from pathlib import Path
from html import escape
from math import hypot

HERE = Path(__file__).resolve().parent
OUT = HERE / "figure-work" / "figures"
OUT.mkdir(parents=True, exist_ok=True)
parts = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 940 490" role="img">',
         '<title>One trace word for K=3 with row-to-column arrows and vertex colors.</title>',
         '<defs><marker id="arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="5" markerHeight="5" orient="auto-start-reverse"><path d="M 0 0 L 10 5 L 0 10 z" fill="context-stroke"/></marker></defs>',
         '<style>text{font-family:Georgia,serif;font-size:19px;fill:#222}</style>']
p = {"c0": (70,250), "c1p": (250,85), "c2p": (580,85), "c3": (760,250),
     "c2m": (580,415), "c1m": (250,415)}
colors = ["#21618C", "#168579", "#BA6A24"]
for start, end, color in [("c0","c1p",0),("c1p","c2p",1),("c2p","c3",2),
                           ("c2m","c3",2),("c1m","c2m",1),("c0","c1m",0)]:
    x1,y1=p[start]; x2,y2=p[end]
    dx,dy=x2-x1,y2-y1
    length=hypot(dx,dy)
    x1,y1=x1+22*dx/length,y1+22*dy/length
    x2,y2=x2-22*dx/length,y2-22*dy/length
    parts.append(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{colors[color]}" stroke-width="3" marker-end="url(#arrow)"/>')
for x,y,text,c in [(118,132,r"$(t,1,+):X_1$",0),(415,48,r"$(t,2,+):X_2$",1),
                   (720,132,r"$(t,3,+):X_3$",2),(720,370,r"$(t,3,-):X_3^\top$",2),
                   (415,454,r"$(t,2,-):X_2^\top$",1),(118,370,r"$(t,1,-):X_1^\top$",0)]:
    text=text.replace('$','').replace(r'\top','T').replace('_1','₁').replace('_2','₂').replace('_3','₃').replace('^T','ᵀ')
    parts.append(f'<text x="{x}" y="{y}" text-anchor="middle" dominant-baseline="middle" style="fill:{colors[c]}">{escape(text)}</text>')
for name, label in [("c0",0),("c1p",1),("c2p",2),("c3",3),("c2m",2),("c1m",1)]:
    x,y=p[name]
    parts.append(f'<circle cx="{x}" cy="{y}" r="16" fill="white" stroke="#222" stroke-width="1.4"/><text x="{x}" y="{y}" text-anchor="middle" dominant-baseline="middle">{label}</text>')
parts += ['<path d="M 500 285 C 470 370 300 360 300 255" fill="none" stroke="#444" stroke-width="1.5" stroke-dasharray="6 5" marker-end="url(#arrow)"/>',
          '<text x="400" y="378" text-anchor="middle">face orientation</text>',
          '<text x="420" y="215" text-anchor="middle">matrix arrows:</text>',
          '<text x="420" y="242" text-anchor="middle">row color a−1 to column color a</text>',
          '<text x="730" y="250" text-anchor="middle" dominant-baseline="middle" style="font-size:25px">⋆</text>',
          '<text x="790" y="260">marked</text><text x="790" y="286">color-3 corner</text>', '</svg>']
(OUT/'trace-word.svg').write_text('\n'.join(parts)+'\n',encoding='utf-8')
print(OUT/"trace-word.svg")
