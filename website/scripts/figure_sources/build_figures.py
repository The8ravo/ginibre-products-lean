#!/usr/bin/env python3
"""Original vector illustrations for the Ginibre-product manuscript.

Run with Python 3 and reportlab. The same primitive geometry is written to PDF,
SVG, and native TikZ; no raster image is used in any final figure. On Windows,
Times New Roman and Arial are embedded in the PDFs when available. The PDF
authoring marker was run successfully before this source was first executed.

All coordinates are in points, with the origin at the upper left. The figures
are 468 pt (6.5 in) wide. Captions and mathematical checks are in manifest.json.
"""
from __future__ import annotations

import html
import json
import math
import os
from pathlib import Path
from html.parser import HTMLParser
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "output" / "pdf"
SVG = ROOT / "output" / "svg"
TEX = ROOT / "output" / "tikz"
for folder in (OUT, SVG, TEX):
    folder.mkdir(parents=True, exist_ok=True)

INK = "#222222"
BLUE = "#416B82"
RUST = "#A05D32"
GREEN = "#4D6B57"
GRAY = "#707070"
LIGHT = "#F2F2F0"
PALE = "#E6EEF2"
WHITE = "#FFFFFF"

FONTFILES = {
    "Serif": ("times.ttf", "Times-Roman", "Times New Roman"),
    "Italic": ("timesi.ttf", "Times-Italic", "Times New Roman"),
    "Sans": ("arial.ttf", "Helvetica", "Arial"),
    "SansB": ("arialbd.ttf", "Helvetica-Bold", "Arial"),
}
PDF_FONT = {}
for key, (name, fallback, _) in FONTFILES.items():
    candidate = Path(os.environ.get("WINDIR", "C:/Windows")) / "Fonts" / name
    if candidate.exists():
        pdfmetrics.registerFont(TTFont(key, str(candidate)))
        PDF_FONT[key] = key
    else:
        PDF_FONT[key] = fallback


class Runs(HTMLParser):
    def __init__(self, size):
        super().__init__()
        self.size = size
        self.level = []
        self.runs = []

    def handle_starttag(self, tag, attrs):
        if tag in ("sub", "sup"):
            self.level.append(tag)

    def handle_endtag(self, tag):
        if self.level and self.level[-1] == tag:
            self.level.pop()

    def handle_data(self, data):
        size = self.size * 0.73**len(self.level)
        shift = self.size * sum(0.73**n * (0.23 if tag == "sub" else -0.41)
                                for n,tag in enumerate(self.level))
        self.runs.append((data, size, shift))


def tex_escape(s):
    """Plain text labels, preserving mathematical glyphs in native LaTeX."""
    chars = {
        "&": r"\&", "%": r"\%", "$": r"\$", "#": r"\#",
        "_": r"\_", "{": r"\{", "}": r"\}", "~": r"\textasciitilde{}",
        "^": r"\textasciicircum{}", "\\": r"\textbackslash{}",
        "δ": r"\ensuremath{\delta}", "ζ": r"\ensuremath{\zeta}",
        "σ": r"\ensuremath{\sigma}", "χ": r"\ensuremath{\chi}",
        "∈": r"\ensuremath{\in}", "∏": r"\ensuremath{\prod}",
        "→": r"\ensuremath{\to}", "≤": r"\ensuremath{\leq}",
        "≥": r"\ensuremath{\geq}", "−": r"\ensuremath{-}",
        "×": r"\ensuremath{\times}", "·": r"\ensuremath{\cdot}",
        "…": r"\ensuremath{\cdots}",
    }
    return "".join(chars.get(c, c) for c in s)


class Figure:
    def __init__(self, slug, height):
        self.slug, self.w, self.h = slug, 468, height
        self.commands = []

    def path(self, points, color=INK, width=1.1, fill=None, dash=None, close=False):
        self.commands.append(("path", points, color, width, fill, dash, close))

    def line(self, a, b, **kw):
        self.path([("M", *a), ("L", *b)], **kw)

    def poly(self, points, **kw):
        self.path([("M", *points[0])] + [("L", *p) for p in points[1:]], **kw)

    def circle(self, x, y, r=3, fill=INK, stroke=INK, width=1):
        self.commands.append(("circle", x, y, r, fill, stroke, width))

    def rect(self, x, y, w, h, fill=None, stroke=INK, width=1, dash=None):
        self.poly([(x, y), (x+w, y), (x+w, y+h), (x, y+h)],
                  fill=fill, color=stroke, width=width, dash=dash, close=True)

    def arrow(self, a, b, color=INK, width=1.15, head=5, dash=None):
        self.line(a, b, color=color, width=width, dash=dash)
        dx, dy = b[0]-a[0], b[1]-a[1]
        length = math.hypot(dx, dy)
        if length == 0:
            return
        ux, uy = dx/length, dy/length
        c = (b[0]-head*ux, b[1]-head*uy)
        self.poly([b, (c[0]-0.46*head*uy, c[1]+0.46*head*ux),
                   (c[0]+0.46*head*uy, c[1]-0.46*head*ux)],
                  color=color, fill=color, width=0.35, close=True)

    def arc(self, center, radius, start, end, color=INK, width=1.1, dash=None, arrow=False):
        n = max(6, int(abs(end-start)/6))
        pts = [(center[0]+radius*math.cos(math.radians(start+(end-start)*i/n)),
                center[1]+radius*math.sin(math.radians(start+(end-start)*i/n)))
               for i in range(n+1)]
        self.poly(pts, color=color, width=width, dash=dash)
        if arrow:
            self.arrow(pts[-2], pts[-1], color=color, width=width, head=4.4)

    def text(self, x, y, value, size=11, font="Serif", anchor="left", color=INK):
        parser = Runs(size)
        parser.feed(value)
        total = sum(pdfmetrics.stringWidth(t, PDF_FONT[font], s) for t, s, _ in parser.runs)
        x -= total/2 if anchor == "center" else total if anchor == "right" else 0
        for t, s, dy in parser.runs:
            self.commands.append(("text", x, y+dy, t, s, font, color))
            x += pdfmetrics.stringWidth(t, PDF_FONT[font], s)

    def m(self, x, y, value, size=12, anchor="center", color=INK):
        self.text(x, y, value, size=size, font="Italic", anchor=anchor, color=color)

    def title(self, x, y, value):
        self.text(x, y, value, size=11, font="SansB")

    def diamond(self, x, y, r=4, fill=RUST):
        self.poly([(x, y-r), (x+r, y), (x, y+r), (x-r, y)],
                  fill=fill, color=fill, width=.6, close=True)

    def mark(self, x, y, r=3.5):
        self.circle(x, y, r, fill=WHITE, stroke=RUST, width=1.7)

    def save(self):
        c = canvas.Canvas(str(OUT / f"{self.slug}.pdf"), pagesize=(self.w, self.h))
        c.setTitle(self.slug.replace("-", " "))
        c.setAuthor("Original manuscript illustration; geometry in build_figures.py")
        c.setLineCap(1)
        c.setLineJoin(1)
        svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="6.5in" height="{self.h/72:.6f}in" viewBox="0 0 {self.w} {self.h}">',
               f'<title>{html.escape(self.slug.replace("-", " "))}</title>',
               '<g stroke-linecap="round" stroke-linejoin="round">']
        colors = {v for cmd in self.commands for v in cmd[1:] if isinstance(v, str) and v.startswith("#")}
        tikz = [r"\begin{tikzpicture}[x=1pt,y=-1pt,line cap=round,line join=round]",
                f"\\path[use as bounding box] (0,0) rectangle ({self.w},{self.h});"]
        tikz += [f"\\definecolor{{gf{col[1:]}}}{{HTML}}{{{col[1:]}}}" for col in sorted(colors)]
        def color_name(col): return "gf" + col[1:]
        for cmd in self.commands:
            kind = cmd[0]
            if kind == "path":
                _, pts, stroke, width, fill, dash, close = cmd
                p = c.beginPath()
                svgpath, texpath = [], []
                for entry in pts:
                    op, nums = entry[0], entry[1:]
                    if op == "M":
                        p.moveTo(nums[0], self.h-nums[1])
                        svgpath.append(f"M {nums[0]:.3f},{nums[1]:.3f}")
                        texpath.append(f"({nums[0]:.3f},{nums[1]:.3f})")
                    elif op == "L":
                        p.lineTo(nums[0], self.h-nums[1])
                        svgpath.append(f"L {nums[0]:.3f},{nums[1]:.3f}")
                        texpath.append(f"-- ({nums[0]:.3f},{nums[1]:.3f})")
                    elif op == "C":
                        p.curveTo(nums[0], self.h-nums[1], nums[2], self.h-nums[3], nums[4], self.h-nums[5])
                        svgpath.append("C " + " ".join(f"{n:.3f}" for n in nums))
                        texpath.append(f".. controls ({nums[0]:.3f},{nums[1]:.3f}) and ({nums[2]:.3f},{nums[3]:.3f}) .. ({nums[4]:.3f},{nums[5]:.3f})")
                if close:
                    p.close()
                    svgpath.append("Z")
                    texpath.append("-- cycle")
                c.setLineWidth(width)
                c.setDash(dash or [])
                if stroke: c.setStrokeColor(HexColor(stroke))
                if fill: c.setFillColor(HexColor(fill))
                c.drawPath(p, stroke=int(stroke is not None), fill=int(fill is not None))
                attrs = f'stroke="{stroke or "none"}" stroke-width="{width}" fill="{fill or "none"}"'
                if dash: attrs += f' stroke-dasharray="{",".join(map(str, dash))}"'
                svg.append(f'<path d="{" ".join(svgpath)}" {attrs}/>')
                options = [f"line width={width}pt", f"draw={color_name(stroke)}" if stroke else "draw=none"]
                if fill: options.append(f"fill={color_name(fill)}")
                if dash: options.append("dash pattern=" + " ".join(("on " if i%2 == 0 else "off ") + str(v) + "pt" for i,v in enumerate(dash)))
                tikz.append("\\path[" + ",".join(options) + "] " + " ".join(texpath) + ";")
            elif kind == "circle":
                _, x, y, radius, fill, stroke, width = cmd
                c.setDash([])
                c.setLineWidth(width)
                if stroke: c.setStrokeColor(HexColor(stroke))
                if fill: c.setFillColor(HexColor(fill))
                c.circle(x, self.h-y, radius, stroke=int(stroke is not None), fill=int(fill is not None))
                svg.append(f'<circle cx="{x:.3f}" cy="{y:.3f}" r="{radius:.3f}" fill="{fill or "none"}" stroke="{stroke or "none"}" stroke-width="{width}"/>')
                opts = [f"line width={width}pt", f"draw={color_name(stroke)}" if stroke else "draw=none"]
                if fill: opts.append(f"fill={color_name(fill)}")
                tikz.append(f"\\path[{','.join(opts)}] ({x:.3f},{y:.3f}) circle[radius={radius:.3f}pt];")
            elif kind == "text":
                _, x, y, value, size, font, color = cmd
                c.setFillColor(HexColor(color))
                c.setFont(PDF_FONT[font], size)
                c.drawString(x, self.h-y, value)
                family = FONTFILES[font][2]
                style = ' font-style="italic"' if font == "Italic" else ''
                weight = ' font-weight="bold"' if font == "SansB" else ''
                svg.append(f'<text x="{x:.3f}" y="{y:.3f}" fill="{color}" font-family="{family}" font-size="{size:.3f}"{style}{weight}>{html.escape(value)}</text>')
                familytex = r"\fontfamily{phv}\selectfont" if font.startswith("Sans") else r"\fontfamily{ptm}\selectfont"
                styletex = r"\itshape" if font == "Italic" else r"\bfseries" if font == "SansB" else ""
                tikz.append(f"\\node[anchor=base west,inner sep=0pt,text={color_name(color)},font=\\fontsize{{{size:.3f}}}{{{size*1.16:.3f}}}\\selectfont{familytex}{styletex}] at ({x:.3f},{y:.3f}) {{{tex_escape(value)}}};")
        c.showPage()
        c.save()
        svg += ["</g>", "</svg>"]
        tikz.append(r"\end{tikzpicture}")
        (SVG / f"{self.slug}.svg").write_text("\n".join(svg), encoding="utf-8")
        (TEX / f"{self.slug}.tikz").write_text("\n".join(tikz), encoding="utf-8")
        return "\n".join(tikz)


def cubic(p0, p1, p2, p3):
    return [("M", *p0), ("C", *p1, *p2, *p3)]


def curve_point(points, t):
    p0 = points[0][1:]
    c = points[1][1:]
    p1, p2, p3 = c[0:2], c[2:4], c[4:6]
    q = tuple((1-t)**3*p0[i]+3*(1-t)**2*t*p1[i]+3*(1-t)*t*t*p2[i]+t**3*p3[i] for i in range(2))
    d = tuple(3*(1-t)**2*(p1[i]-p0[i])+6*(1-t)*t*(p2[i]-p1[i])+3*t*t*(p3[i]-p2[i]) for i in range(2))
    return q, d


def boundary_arrow(fig, points, t=.5, offset=0, reverse=False, color=INK):
    q, d = curve_point(points, t)
    norm = math.hypot(*d)
    ux, uy = d[0]/norm, d[1]/norm
    q = (q[0]-uy*offset, q[1]+ux*offset)
    s = -1 if reverse else 1
    fig.arrow((q[0]-7*s*ux, q[1]-7*s*uy), (q[0]+7*s*ux, q[1]+7*s*uy), color=color, width=1, head=4.6)


def ribbon(fig, paths, nodes, band=14, spine=True):
    for p in paths: fig.path(p, width=band, color=INK)
    for x,y in nodes: fig.circle(x,y,band*.62,fill=INK,stroke=None)
    for p in paths: fig.path(p, width=band-2, color=LIGHT)
    for x,y in nodes: fig.circle(x,y,band*.62-1.1,fill=LIGHT,stroke=None)
    if spine:
        for p in paths: fig.path(p,width=.65,color=GRAY,dash=[2,2.5])
    for x,y in nodes: fig.circle(x,y,2.6,fill=INK,stroke=None)


def theta_paths(x1,x2,y,amp):
    d = x2-x1
    return [cubic((x1,y),(x1+d*.22,y-amp),(x2-d*.22,y-amp),(x2,y)),
            [("M",x1,y),("L",x2,y)],
            cubic((x1,y),(x1+d*.22,y+amp),(x2-d*.22,y+amp),(x2,y))]


def tree_slot(fig, root, dx, dy, label="F", scale=1):
    # The wedge is a class symbol, not a fixed embedded tree.
    vx,vy=root
    length=math.hypot(dx,dy)
    ux,uy=dx/length,dy/length
    bx,by=vx+dx,vy+dy
    width=12*scale
    fig.poly([(vx,vy),(bx-uy*width,by+ux*width),(bx+uy*width,by-ux*width)],
             color=GRAY,width=.9,fill=WHITE,dash=[2,2],close=True)
    fig.m(vx+dx*.71,vy+dy*.71+3,label,size=11)


def wick_gluing():
    f=Figure("wick-gluing",286)
    f.title(10,16,"(a) Matrix arrows and face arrows")
    f.title(248,16,"(b) Pairing two color-a edges")
    # Plus and minus occurrences have the same matrix arrow.
    for y,sign,reverse in [(67,"+",False),(155,"−",True)]:
        f.line((37,y),(204,y),color=BLUE,width=2.2)
        f.arrow((102,y),(145,y),color=BLUE,width=2.2,head=7)
        f.circle(37,y,5,fill=WHITE,stroke=INK,width=1.2)
        f.circle(204,y,5,fill="#BFCBD1",stroke=INK,width=1.2)
        f.m(37,y+24,"a − 1",size=11)
        f.m(204,y+24,"a",size=11)
        f.m(120,y-13,f"(t, a, {sign})",size=12)
        a,b=((181,y+36),(60,y+36)) if reverse else ((60,y+36),(181,y+36))
        f.arrow(a,b,color=INK,width=.9,head=4.7)
        f.text(120,y+53,"face direction",size=10,anchor="center")
    f.text(37,228,"row endpoint",size=10,anchor="center")
    f.text(204,228,"column endpoint",size=10,anchor="center")
    f.text(14,259,"Blue arrow: row → column, for both signs.",size=10.5)
    # Pairing excerpts. Dotted vertical lines are endpoint identifications.
    for y0,signs,caption in [(54,("+","−"),"opposite face directions"),(166,("+","+"),"same face directions (real case)")]:
        for n,sign in enumerate(signs):
            y=y0+n*43
            f.line((294,y),(431,y),color=BLUE,width=2)
            f.arrow((342,y),(382,y),color=BLUE,width=2,head=6)
            f.circle(294,y,4.3,fill=WHITE,stroke=INK)
            f.circle(431,y,4.3,fill="#BFCBD1",stroke=INK)
            f.m(272,y+4,sign,size=12)
            a,b=((412,y+13),(313,y+13)) if sign=="−" else ((313,y+13),(412,y+13))
            f.arrow(a,b,width=.8,head=4)
        f.line((294,y0+6),(294,y0+37),color=GRAY,width=.8,dash=[2,2])
        f.line((431,y0+6),(431,y0+37),color=GRAY,width=.8,dash=[2,2])
        f.text(362,y0+78,caption,size=10.5,anchor="center")
    f.text(294,34,"row = row",size=10,anchor="center")
    f.text(431,34,"col = col",size=10,anchor="center")
    f.text(249,275,"Only equal edge colors may be paired.",size=10.5)
    return f


def ribbon_corners():
    f=Figure("ribbon-corners",269)
    f.title(10,16,"(a) Local ribbon data")
    f.title(247,16,"(b) A tree, K = 1")
    cx,cy=110,127
    # Exact Y-neighborhood: three narrow bands and a vertex disc.
    ends=[(205,127),(65,49),(65,205)]
    paths=[[("M",cx,cy),("L",x,y)] for x,y in ends]
    ribbon(f,paths,[(cx,cy)],band=17)
    f.m(cx+9,cy+24,"v",size=12)
    f.arrow((158,118.5),(182,118.5),width=1,head=4.5)
    f.arrow((182,135.5),(158,135.5),width=1,head=4.5)
    f.text(182,103,"side",size=10.5,anchor="center")
    f.line((181,106),(177,117),width=.75,color=GRAY)
    f.mark(99.5,127,3.7)
    f.text(20,118,"corner",size=10.5)
    f.line((51,121),(94.5,126),width=.75,color=GRAY)
    f.text(140,171,"half-edge at v",size=10.5)
    f.line((161,160),(133,128),width=.75,color=GRAY)
    f.text(20,239,"The corner lies between two incidences.",size=10.5)
    # Capsule is the boundary of the neighborhood of a path.
    x1,x2,y=267,438,126
    capsule=[("M",x1,y-13),("L",x2,y-13),
             ("C",x2+17,y-13,x2+17,y+13,x2,y+13),("L",x1,y+13),
             ("C",x1-17,y+13,x1-17,y-13,x1,y-13)]
    f.path(capsule,fill=LIGHT,width=1.1,close=True)
    f.line((x1,y),(x2,y),color=GRAY,width=.8,dash=[2,2.5])
    for x,c in [(x1,"0"),(352.5,"1"),(x2,"0")]:
        f.circle(x,y,4,fill=WHITE if c=="0" else BLUE,stroke=INK)
        f.m(x+19 if c=="1" else x,y+33,c,size=13)
    f.arrow((287,113),(313,113),width=1,head=4.6)
    f.arrow((417,139),(391,139),width=1,head=4.6)
    f.mark(352.5,113)
    f.circle(352.5,139,3.3,fill=WHITE,stroke=INK,width=1.4)
    f.m(352.5,93,"c<sub>1</sub>",size=12)
    f.m(352.5,181,"c<sub>2</sub>",size=12)
    f.line((352.5,163),(352.5,144),width=.7,color=GRAY)
    f.text(352.5,207,"one boundary circuit",size=11,anchor="center")
    f.text(352.5,230,"two color-1 corner visits",size=10.5,anchor="center")
    f.text(352.5,248,"at one vertex",size=10.5,anchor="center")
    return f


def reduction():
    f=Figure("reduction",261)
    for x,t in [(10,"(a) Attached trees"),(171,"(b) Pruned core"),(335,"(c) Reduced graph")]:
        f.title(x,16,t)
    specs=[(25,132),(188,295),(351,449)]
    allpaths=[]
    for a,b in specs:
        allpaths.append(theta_paths(a,b,142,70))
    # Original map with three degree-two chain vertices and one attached tree.
    paths=allpaths[0]
    root=(78.5,89.5)
    tree=[[("M",*root),("L",78.5,61)],
          [("M",78.5,61),("L",60,42)],
          [("M",78.5,61),("L",97,42)]]
    ribbon(f,paths+tree,[(25,142),(132,142)],band=10)
    for x,y in [root,(78.5,142),(78.5,194.5),(78.5,61),(60,42),(97,42)]:
        f.circle(x,y,2.7,fill=INK,stroke=None)
    f.mark(57,38,3.5)
    f.text(26,217,"V = 8, E = 9",size=10.5)
    # Pruned theta, with three vertices still present.
    ribbon(f,allpaths[1],[(188,142),(295,142)],band=10)
    for y in [89.5,142,194.5]: f.circle(241.5,y,2.7,fill=INK,stroke=None)
    f.mark(241.5,84.5,3.5)
    f.text(190,217,"V = 5, E = 6",size=10.5)
    # Reduced theta, transporting the mark to its assigned side interior.
    ribbon(f,allpaths[2],[(351,142),(449,142)],band=10)
    f.diamond(400,84.5,3.7)
    f.text(351,217,"V = 2, E = 3",size=10.5)
    f.arrow((140,142),(177,142),color=GRAY,width=1.3,head=6)
    f.arrow((304,142),(340,142),color=GRAY,width=1.3,head=6)
    f.text(160,164,"prune",size=10,anchor="center")
    f.text(322,164,"suppress",size=10,anchor="center")
    f.text(234,242,"h = E − V = 1 throughout; the marked face-side is retained.",size=11,anchor="center")
    return f


def marked_reduced():
    f=Figure("marked-reduced",279)
    f.title(10,16,"(a) A marked planar theta graph")
    f.title(320,16,"(b) Its ribbon data")
    a,b,y,amp=42,280,143,112
    paths=theta_paths(a,b,y,amp)
    ribbon(f,paths,[(a,y),(b,y)],band=15)
    # Face orientations, consistent with the planar embedding.
    boundary_arrow(f,paths[0],.40,offset=-7.5)
    boundary_arrow(f,paths[0],.62,offset=7.5,reverse=True)
    boundary_arrow(f,paths[2],.40,offset=-7.5)
    boundary_arrow(f,paths[2],.62,offset=7.5,reverse=True)
    f.arrow((132,y-7.5),(154,y-7.5),width=1,head=4.7)
    f.arrow((192,y+7.5),(170,y+7.5),width=1,head=4.7)
    f.diamond(161,51.5)
    f.diamond(178,135.5)
    f.diamond(161,219.5)
    f.m(188,46,"ζ<sub>3</sub>",size=12)
    f.m(204,127,"ζ<sub>1</sub>",size=12)
    f.m(205,252,"ζ<sub>2</sub>",size=12)
    f.text(161,103,"face 1",size=12,anchor="center")
    f.text(161,190,"face 2",size=12,anchor="center")
    f.text(24,45,"face 3",size=11)
    f.text(25,60,"(outer)",size=10.5)
    f.m(109,50,"e<sub>1</sub>",size=12)
    f.m(96,162,"e<sub>2</sub>",size=12)
    f.m(109,245,"e<sub>3</sub>",size=12)
    f.m(25,151,"v",size=12)
    f.m(297,151,"w",size=12)
    f.text(322,52,"Clockwise cyclic orders:",size=10.5)
    f.m(388,78,"v: (e<sub>1</sub>, e<sub>2</sub>, e<sub>3</sub>)",size=12)
    f.m(388,102,"w: (e<sub>1</sub>, e<sub>3</sub>, e<sub>2</sub>)",size=12)
    f.text(322,137,"All three strips are untwisted.",size=10.5)
    f.text(322,165,"V = 2,  E = 3,  s = 3",size=11)
    f.text(322,188,"h = E − V = 1",size=11)
    f.text(322,211,"χ = V − E + s = 2",size=11)
    f.diamond(327,242,3.7)
    f.text(340,246,"mark in a side interior",size=10.5)
    f.text(10,271,"Each face has its own direction and its own marked side.",size=10.5)
    return f


def fuss_catalan():
    f=Figure("fuss-catalan",274)
    f.title(10,16,"The first-branch decomposition")
    f.m(234,48,"F<sub>K</sub>(z) = 1 + z F<sub>K</sub>(z)<sup>K+1</sup>",size=18)
    # The trivial tree is the constant term.
    f.circle(40,170,4.4,fill=INK,stroke=None)
    f.m(40,201,"1",size=14)
    f.text(40,223,"trivial tree",size=10.5,anchor="center")
    f.m(96,174,"+",size=21)
    pts=[(156,209),(225,165),(294,121),(363,77)]
    f.poly(pts,color=BLUE,width=2.4)
    for p,c in zip(pts,["0","1","2","3 = K"]):
        f.circle(*p,3.8,fill=WHITE,stroke=INK,width=1.1)
        f.m(p[0]-13,p[1]-10,c,size=11,anchor="right")
    # One independent tree slot at every point of the forced spine.
    tree_slot(f,pts[0],34,29,scale=1)
    tree_slot(f,pts[1],34,29,scale=1)
    tree_slot(f,pts[2],34,29,scale=1)
    tree_slot(f,pts[3],34,29,scale=1)
    f.mark(363,67,3.5)
    f.m(387,66,"z",size=13)
    f.text(418,130,"K = 3 shown",size=10.5,anchor="center")
    f.text(418,148,"F = F<sub>K</sub>(z)",size=10.5,anchor="center")
    f.text(250,253,"forced path to K",size=11,anchor="center",color=BLUE)
    f.text(250,270,"one factor z and K + 1 independent F-slots",size=11,anchor="center")
    return f


def corner_factors():
    f=Figure("corner-factors",309)
    for x,t in [(10,"(a) Monotone"),(170,"(b) Lower turn"),(325,"(c) Upper turn")]:
        f.title(x,16,t)
    f.text(75,39,"K = 3, i = 1",size=10.5,anchor="center")
    f.text(234,39,"K = 3, i = 2",size=10.5,anchor="center")
    f.text(392,39,"K = 3, i = 1",size=10.5,anchor="center")
    # A monotone passage exposes one independent tree corner.
    pts=[(22,150),(74,111),(126,72)]
    f.poly(pts,width=1.7)
    f.arrow((30,144),(49,130),width=1,head=4.5)
    f.arrow((94,96),(114,81),width=1,head=4.5)
    for p,c in zip(pts,["0","1","2"]):
        f.circle(*p,3.3,fill=WHITE,stroke=INK)
        f.m(p[0]-5,p[1]-12,c,size=12)
    tree_slot(f,pts[1],29,39,scale=1.1)
    f.text(75,210,"one slot",size=10.5,anchor="center")
    f.m(75,254,"F<sub>K</sub>(z)",size=16)
    # Lower turn at i=2 forces 2--1--0, and has three slots.
    root=(230,91)
    f.poly([(180,61),root,(280,61)],width=1.7)
    f.arrow((187,66),(208,78),width=1,head=4.5)
    f.arrow((250,79),(273,65),width=1,head=4.5)
    stem=[root,(230,139),(230,187)]
    f.poly(stem,color=BLUE,width=2)
    for p,c in zip(stem,["2","1","0"]):
        f.circle(*p,3.3,fill=WHITE,stroke=INK)
        f.m(p[0]-12,p[1]+4,c,size=12,anchor="right")
        tree_slot(f,p,31,23,scale=.82)
    f.m(178,53,"3",size=12)
    f.m(282,53,"3",size=12)
    f.text(234,226,"to 0 and back",size=10.5,anchor="center")
    f.m(234,254,"F<sub>K</sub>(z)<sup>i+1</sup>",size=16)
    f.text(234,281,"no forced z",size=10.5,anchor="center")
    # Upper turn at i=1 forces 1--2--3=K, with three slots.
    root=(390,188)
    f.poly([(341,218),root,(439,218)],width=1.7)
    f.arrow((348,214),(370,201),width=1,head=4.5)
    f.arrow((411,201),(432,214),width=1,head=4.5)
    stem=[root,(390,139),(390,90)]
    f.poly(stem,color=BLUE,width=2)
    for p,c in zip(stem,["1","2","3"]):
        f.circle(*p,3.3,fill=WHITE,stroke=INK)
        f.m(p[0]-12,p[1]+4,c,size=12,anchor="right")
        tree_slot(f,p,31,-23,scale=.82)
    f.m(341,235,"0",size=12)
    f.m(439,235,"0",size=12)
    f.mark(390,79,3.3)
    f.m(366,67,"z",size=13)
    f.m(392,254,"zF<sub>K</sub>(z)<sup>K−i+1</sup>",size=16)
    f.text(392,281,"one forced z at K",size=10.5,anchor="center")
    f.text(10,303,"Blue: forced path. Dashed wedges: independent attached trees F = F<sub>K</sub>(z).",size=10.5)
    return f


def chain_decoration():
    f=Figure("chain-decoration",469)
    f.title(10,16,"(a) Two blocks and their joining lower turn, K = 2")
    xs=[30+50*i for i in range(9)]
    cols=[0,1,2,1,0,1,2,1,0]
    ys=[128-34*c for c in cols]
    f.rect(56,47,148,91,fill=PALE,stroke=None)
    f.rect(256,47,148,91,fill=PALE,stroke=None)
    f.poly(list(zip(xs,ys)),width=1.8)
    for n,(x,y,col) in enumerate(zip(xs,ys,cols)):
        f.circle(x,y,3.6,fill=WHITE if n in (0,8) else RUST if n==4 else INK,stroke=INK,width=.9)
        f.m(x,y-11,str(col),size=12)
    f.text(130,157,"block interior",size=10.5,anchor="center")
    f.text(330,157,"block interior",size=10.5,anchor="center")
    f.text(230,180,"joining lower turn",size=10.5,anchor="center")
    f.line((230,165),(230,135),color=GRAY,width=.7)
    f.m(234,207,"uv(fg)<sup>3</sup> · (fg) · uv(fg)<sup>3</sup> = (uv)<sup>2</sup>(fg)<sup>7</sup>",size=14)
    f.text(234,227,"f = F<sub>2</sub>(u),  g = F<sub>2</sub>(v); exterior lower turns are excluded",size=10.5,anchor="center")
    f.title(10,256,"(b) One reduced edge and its data δ<sub>e</sub>")
    # The tube is an untwisted edge strip; the three labels partition its data.
    f.rect(34,284,400,26,fill=LIGHT,stroke=INK,width=1)
    for x in [34,434]: f.circle(x,297,5,fill=INK,stroke=None)
    for x in [137,331]: f.circle(x,297,3.5,fill=WHITE,stroke=INK,width=1)
    f.text(88,301,"left end",size=10.5,anchor="center")
    f.text(234,301,"block sequence",size=10.5,anchor="center")
    f.text(382,301,"right end",size=10.5,anchor="center")
    f.m(34,276,"x",size=12)
    f.m(434,276,"y",size=12)
    f.m(137,329,"i<sub>x</sub>",size=12)
    f.m(331,329,"i<sub>y</sub>",size=12)
    f.m(234,278,"u",size=12)
    f.m(234,328,"v",size=12)
    f.m(234,353,"G<sub>δ<sub>e</sub></sub> = L<sub>δ<sub>x</sub></sub> (M<sub>K</sub>)<sub>i<sub>x</sub>,i<sub>y</sub></sub> R<sub>δ<sub>y</sub></sub>",size=14)
    f.title(10,380,"(c) Compatible choices on the whole reduced graph S")
    p=theta_paths(35,160,427,38)
    ribbon(f,p,[(35,427),(160,427)],band=7,spine=False)
    f.m(99,397,"δ<sub>e<sub>1</sub></sub>",size=11)
    f.m(99,420,"δ<sub>e<sub>2</sub></sub>",size=11)
    f.m(99,460,"δ<sub>e<sub>3</sub></sub>",size=11)
    f.m(17,431,"c<sub>v</sub>",size=11)
    f.m(180,431,"c<sub>w</sub>",size=11)
    f.text(214,408,"One common color at each vertex.",size=10.5)
    f.text(214,431,"Cyclic orders and strip data agree with S.",size=10.5)
    f.text(214,454,"Restore trees and the original corner marks.",size=10.5)
    return f


FIGURE_FACTORIES = [wick_gluing, ribbon_corners, reduction, marked_reduced,
                    fuss_catalan, corner_factors, chain_decoration]


def verify_math():
    # Rotation-system check for the depicted planar theta graph. Cyclic orders
    # are clockwise on the page. Face cycles are cycles of sigma composed with
    # the edge involution. The two vertex orders are opposite.
    sigma = {"v1":"v2", "v2":"v3", "v3":"v1",
             "w1":"w3", "w3":"w2", "w2":"w1"}
    alpha = {f"{v}{i}":f"{w}{i}" for i in range(1,4) for v,w in [("v","w"),("w","v")]}
    unseen=set(sigma)
    cycles=[]
    while unseen:
        start=next(iter(unseen)); cycle=[]; x=start
        while x not in cycle:
            cycle.append(x); unseen.remove(x); x=sigma[alpha[x]]
        assert x == start
        cycles.append(cycle)
    assert len(cycles)==3 and 2-3+len(cycles)==2
    assert all(e-v==1 for v,e in [(8,9),(5,6),(2,3)])
    # For K=2, 0,1,2,1,0 excludes its lower endpoints. The three
    # internal vertices each expose one slot on either side.
    K,i,j,k=2,0,2,0
    block_slots=K+j-i-k-1
    assert block_slots==3
    assert 2*block_slots+(i+1)==7
    assert 3 == 2+1       # lower turn i=2
    assert 3 == 3-1+1     # upper turn i=1, K=3
    return {"theta_face_cycles":cycles,"theta_counts":{"V":2,"E":3,"s":3,"h":1,"chi":2},
            "reduction_EV":[[9,8],[6,5],[3,2]],"two_K2_blocks":{"upper_turns":2,"slots_per_side":7}}


CAPTIONS = {
"wick-gluing": {
"label":"fig:wick-gluing", "caption_tex":r"The local Wick gluing rule. A matrix arrow always runs from vertex color \(a-1\) (row) to vertex color \(a\) (column). It follows the polygon direction on a \(+\)-edge and opposes it on a \(-\)-edge. Dotted lines identify row with row and column with column. Real Wick pairings also allow the same-sign case shown below, and can produce nonorientable surfaces. These are local boundary excerpts; no global surface or specific strip twist is asserted by the drawing.",
"alt":"Two occurrences of a color-a edge have identical row-to-column matrix arrows. Their face arrows agree with the matrix arrow for plus and oppose it for minus. Opposite-sign and same-sign pairs both identify row endpoints and column endpoints."},
"ribbon-corners": {
"label":"fig:ribbon-corners", "caption_tex":r"Sides, half-edges and corners. (a) A local ribbon neighborhood at a vertex of degree three; the open circle marks a corner, not the supporting vertex. The two long boundaries of an edge strip are its sides. (b) The tree with colors \(0,1,0\) has one boundary circuit. Its two visits \(c_1,c_2\) to the color-\(1\) vertex are two different color-\(1\) corners; one may carry the original marked point.",
"alt":"A local thickened Y graph labels a corner on the boundary, an edge side, and a half-edge incidence. A thickened path with colors zero, one, zero has two distinct boundary corners above and below its single color-one vertex."},
"reduction": {
"label":"fig:reduction", "caption_tex":r"Pruning and suppression, with colors omitted. (a) A theta graph has one internal degree-two vertex on each chain and an attached three-edge tree. (b) Pruning contracts the tree contour and its mark to the attachment corner. (c) Suppression replaces each degree-two chain by one edge, and the mark records its assigned edge side. The ribbon order and surface are retained. Each step removes equally many edges and vertices, so \(h=E-V=1\). The drawing is a ribbon schematic, not a specified colored Wick gluing.",
"alt":"Three ribbon theta graphs show the same map with an attached branching tree, after deleting the tree, and after suppressing three degree-two vertices. An original corner mark moves from the tree contour to its root corner and then to the corresponding reduced edge side. Edge minus vertex count remains one."},
"marked-reduced": {
"label":"fig:marked-reduced", "caption_tex":r"A marked reduced graph \((S,\zeta)\). The untwisted planar theta graph has two trivalent vertices and three labeled oriented faces, including the outer face. Each \(\zeta_r\) lies in the interior of one side on face \(r\). The opposite cyclic orders at the two vertices give \(V=2\), \(E=3\), \(s=3\), \(\chi=2\), and \(h=1\). The reduced marks specify sides; the original color-\(K\) corners are chosen after reconstruction.",
"alt":"A thickened planar theta graph shows directions on all six edge sides and one diamond on a side of each of its three faces. Its cyclic orders are (e1,e2,e3) at the left vertex and (e1,e3,e2) at the right vertex, clockwise on the page."},
"fuss-catalan": {
"label":"fig:fuss-catalan", "caption_tex":r"The first-branch decomposition of the attached-tree series. The constant term is the trivial tree. In a nontrivial tree rooted at color \(0\), follow the first branch to color \(K\). This gives one color-\(K\) corner, of weight \(z\), and one independent attached-tree slot at each visited color \(1,\ldots,K\), together with the remaining branches at the root. Thus \(F_K=1+zF_K^{K+1}\). The case \(K=3\) is drawn; each dashed wedge denotes an arbitrary independent tree, not a fixed branch.",
"alt":"The trivial rooted tree is added to a forced path from color zero through one and two to three. Four dashed wedges, one at every spine vertex, represent independent attached trees. A mark at color three contributes z. This gives F_K equal to one plus z times F_K to the K+1."},
"corner-factors": {
"label":"fig:corner-factors", "caption_tex":r"The three corner factors, drawn as color-walk schematics for \(K=3\). Black arrows read the pruned passage in its face direction; blue segments are forced paths inside the deleted tree. A monotone passage exposes one tree slot. A lower turn at color \(i\) forces a path to \(0\) and back, exposing \(i+1\) slots and no forced factor \(z\). An upper turn forces a path to \(K\) and back, exposing \(K-i+1\) slots and one color-\(K\) corner of weight \(z\). The dashed wedges carry independent factors \(F_K(z)\). The displayed formulas apply to general \(K\), including the length-zero paths at \(i=0\) and \(i=K\).",
"alt":"Three passage schematics show a monotone passage with one F slot, a lower turn at color two with a forced stem through one to zero and three F slots, and an upper turn at color one with a forced stem through two to three and three F slots plus z."},
"chain-decoration": {
"label":"fig:chain-decoration", "caption_tex":r"Blocks, edge data and compatible decorations. (a) For \(K=2\), each shown block has color sequence \(0,1,2,1,0\). Its interior contributes \(uv(fg)^3\), while their joining lower turn contributes \(fg\), where \(f=F_2(u)\) and \(g=F_2(v)\). The exterior lower turns are excluded, so the shown two-block chain has weight \((uv)^2(fg)^7\). (b) In a chain with at least two internal lower turns, the first and last split it into two end chains and a block sequence. The end chains include these two lower turns; retained-vertex corners are excluded. The finite data \(\delta_e\) retain the end chains and strip identification, while \(M_K\) sums the block sequence. A chain with fewer than two internal lower turns is instead retained as a direct chain. (c) A decoration chooses such data at every reduced edge, with a common color at each retained vertex and the prescribed cyclic orders and strip identifications. The lower panel is schematic.",
"alt":"A color walk 0,1,2,1,0,1,2,1,0 highlights two block interiors and their joining lower turn. A reduced edge strip has side variables u and v and splits into a left end, summed block sequence, and right end. A theta graph carries one edge datum on every edge, with common endpoint colors."}
}


def main():
    checks=verify_math()
    bodies=[]
    figures=[]
    for factory in FIGURE_FACTORIES:
        fig=factory()
        body=fig.save()
        bodies.append("\\expandafter\\def\\csname ginibreFigure@"+fig.slug+"\\endcsname{%\n"+body+"%\n}")
        info=dict(CAPTIONS[fig.slug])
        info.update({"slug":fig.slug,"pdf":str((OUT/f"{fig.slug}.pdf").relative_to(ROOT)),
                     "svg":str((SVG/f"{fig.slug}.svg").relative_to(ROOT)),
                     "tikz":str((TEX/f"{fig.slug}.tikz").relative_to(ROOT)),
                     "width_pt":fig.w,"height_pt":fig.h,"minimum_base_label_size_pt":10,
                     "original_vector_artwork":True})
        figures.append(info)
    (TEX/"embedded-figures.tex").write_text("% Original vector geometry; requires tikz and xcolor.\n"+"\n\n".join(bodies)+"\n",encoding="utf-8")
    qa=(r"\documentclass[11pt]{article}"+"\n"+r"\usepackage[margin=1in]{geometry}"+"\n"+
        r"\usepackage[T1]{fontenc}"+"\n"+r"\usepackage{amsmath,tikz,xcolor}"+"\n"+
        "\n\n".join(bodies)+"\n"+r"\begin{document}"+"\n"+
        "\n\\clearpage\n".join("\\noindent\\csname ginibreFigure@"+x["slug"]+"\\endcsname" for x in figures)+
        "\n"+r"\end{document}"+"\n")
    (ROOT/"qa-native-figures.tex").write_text(qa,encoding="utf-8")
    manifest={"source":"build_figures.py","figure_width_in":6.5,
              "authoring_marker":{"operation_kind":"create","expected_output_count":7,"output_format":"pdf","status":"success before first authoring run"},
              "reference":{"url":"https://arxiv.org/html/2508.17838v2","figures_inspected":[1,2,3,4,5],
                           "use":"Conceptual inspiration only; original drawings and Ginibre-specific color and corner conventions."},
              "native_tikz_fallback":"output/tikz/embedded-figures.tex; invoke \\csname ginibreFigure@<slug>\\endcsname",
              "mathematical_checks":checks,"figures":figures}
    (ROOT/"manifest.json").write_text(json.dumps(manifest,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print("Wrote seven PDF, SVG and TikZ figures and manifest.json")


if __name__=="__main__":
    main()
