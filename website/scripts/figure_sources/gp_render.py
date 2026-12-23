import re, os, subprocess, json, shutil
from pathlib import Path

ROOT = Path(".")
MANUSCRIPT = ROOT / "product RMT.tex"
TEXBIN = Path(r"C:\texlive\2023\bin\windows")
FIGDIR = ROOT / "website" / "dist" / "figures"
WORK = ROOT / "website" / "scripts" / "figure_sources" / "_gp_work"
FIGDIR.mkdir(parents=True, exist_ok=True)
WORK.mkdir(parents=True, exist_ok=True)

GP_COLORS = r"""\definecolor{gpInk}{HTML}{203647}
\definecolor{gpBlue}{HTML}{1B6190}
\definecolor{gpTeal}{HTML}{087775}
\definecolor{gpOrange}{HTML}{B75018}
\definecolor{gpGray}{HTML}{576D7C}
\definecolor{gpPale}{HTML}{E1EFF5}
\definecolor{gpSand}{HTML}{FBEBD9}
\definecolor{traceX1}{HTML}{165DAB}
\definecolor{traceX2}{HTML}{BD4F10}
\definecolor{traceX3}{HTML}{007C57}
\tikzset{
  gp/.style={x=1cm,y=1cm,font=\small,text=gpInk,draw=gpInk,line cap=round,line join=round,line width=.8pt,>=Stealth,
    every node/.style={inner sep=1.5pt,outer sep=0pt}},
  gp/head/.style={font=\small},
  gp/note/.style={font=\footnotesize,text=gpGray},
  gp/v/.style={circle,draw=gpInk,fill=white,minimum size=5.4mm,inner sep=0pt,line width=.8pt},
  gp/dot/.style={circle,draw=gpInk,fill=white,minimum size=2mm,inner sep=0pt,line width=.8pt},
  gp/step/.style={draw=gpBlue,line width=1.05pt},
  gp/walk/.style={draw=gpInk,dash pattern=on 3pt off 2pt,line width=.75pt},
  gp/thin/.style={draw=gpGray,line width=.55pt},
  gp/sep/.style={draw=gpGray!38,line width=.45pt},
  gp/arrow/.style={-{Stealth[length=2.1mm,width=1.52mm]}},
  gp/mid/.style={postaction={decorate},decoration={markings,mark=at position #1 with {\arrow{Stealth[length=2mm,width=1.55mm]}}}},
  gp/mid/.default=.57,
  gp/mark/.style={inner sep=0pt,text=gpOrange,font=\large},
  gp/tree/.style={draw=gpTeal,fill=gpTeal!6,line width=.75pt,dash pattern=on 3pt off 1.55pt},
  gp/band/.style={draw=gpPale,line width=5pt,preaction={draw=gpInk,line width=6.3pt}}
}
"""

PREAMBLE = (r"""\documentclass[border=4pt,10pt]{standalone}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage{amsmath,amssymb}
\usepackage{tikz}
\usetikzlibrary{arrows.meta,calc,positioning,decorations.markings,decorations.pathreplacing,patterns,backgrounds,fit}
""" + GP_COLORS + r"""\DeclareMathOperator{\Tr}{Tr}
\newcommand{\E}{\mathbb E}
\newcommand{\Z}{\mathbb Z}
\newcommand{\one}{\mathbf 1}
\newcommand{\dd}{\mathrm d}
\begin{document}
""")

def run(args, cwd):
    r = subprocess.run(args, cwd=cwd, capture_output=True, timeout=180)
    out = (r.stdout + r.stderr).decode("utf-8", errors="replace")
    return r.returncode, out

text = open(MANUSCRIPT, encoding="utf-8").read()

# Extract each figure: full tikzpicture env, caption, label
fig_re = re.compile(r"\\begin\{figure\}.*?\\end\{figure\}", re.S)
figures = []
for m in fig_re.finditer(text):
    body = m.group(0)
    labels = re.findall(r"\\label\{([^}]+)\}", body)
    cap = re.search(r"\\caption\{(.*?)\}(?:\s*\\label|\s*\\end)", body, re.S)
    caption = cap.group(1) if cap else ""
    tikz = re.search(r"(\\begin\{tikzpicture\}.*?\\end\{tikzpicture\})", body, re.S)
    if tikz and labels:
        label = labels[0]
        slug = label.replace("fig:", "")
        figures.append({"slug": slug, "label": label, "tikz": tikz.group(1), "caption": caption})

print("figures to render:", len(figures))

def texbin(name):
    p = TEXBIN / (name + ".exe")
    return str(p)

def clean_alt(cap):
    cap = re.sub(r"\$[^$]*\$", "", cap)
    cap = re.sub(r"\\\(.*?\\\)", "", cap, flags=re.S)
    cap = re.sub(r"\\[a-zA-Z]+", "", cap)
    cap = cap.replace("{", "").replace("}", "").replace("~", " ")
    cap = re.sub(r"\s+", " ", cap).strip()
    return cap

manifest_figures = {}
for f in figures:
    slug = f["slug"]
    body = f["tikz"]
    # wrap: use tikzpicture with gp option already in body (body includes \begin{tikzpicture}[...])
    wrapper = PREAMBLE + body + "\n\\end{document}\n"
    texfile = WORK / (slug + ".tex")
    texfile.write_text(wrapper, encoding="utf-8", newline="\n")
    rc, out = run([texbin("pdflatex"), "-interaction=nonstopmode", "-halt-on-error", "-no-shell-escape", texfile.name], cwd=WORK)
    if rc != 0:
        print("PDFLATEX FAIL", slug)
        print(out[-3000:])
        continue
    pdf = texfile.with_suffix(".pdf")
    svg = (FIGDIR / (slug + ".svg")).resolve()
    rc2, out2 = run([texbin("pdftocairo"), "-svg", pdf.name, str(svg)], cwd=WORK)
    if rc2 != 0:
        print("CAIRO FAIL", slug, out2[-1500:])
        continue
    alt = clean_alt(f["caption"])
    if not alt:
        alt = slug.replace("-", " ")
    manifest_figures[slug] = {"src": "figures/" + slug + ".svg", "alt": alt}
    print("OK", slug, "svg bytes:", svg.stat().st_size, "alt:", alt[:70])

manifest = {"figures": manifest_figures}
out_path = ROOT / "website" / "scripts" / "figure_manifest.json"
out_path.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
print("manifest written to", out_path)
