import json
from pathlib import Path

alts = {
  "trace-word": "A trace polygon for K = 3 and n_1 = 2. The solid arrows are the matrix arrows and the dashed arrows show the boundary walk. The star marks the corner between the sides (1,3,+) and (1,3,-).",
  "wick-data": "Wick gluing for two sides of color a. The matrix arrows must agree after gluing. The two boundary walks run in opposite directions in (a) and in the same direction in (b).",
  "wick-example": "In (a) dashed curves join paired sides. Each pair gives the edge with the same letter in (b). From the star, the clockwise boundary walk in (b) reads C B D D E F F E A A B C, as in (a). The seven free indices and six covariance factors give N to the seventh minus sixth power, equal to N.",
  "ribbon-corners": "The corners c1, c2, c3 lie between consecutive half-edges. In (b) the boundary of a single face visits the vertex of color 2 three times, once at each corner.",
  "reduction": "Pruning moves the mark on the upper tree to its root corner. The other two marks stay at the vertices of degree three. Of the nine degree-two vertices in (b), only the marked one survives. Throughout, h equals the number of edges minus vertices, equal to one.",
  "first-path-full": "Cutting the three edges of the first ascent leaves four rooted trees. Each dashed triangle contributes G_3 of z, so the nonempty trees contribute z times G_3 of z to the fourth power.",
  "corner-slots-full": "The three passages for K = 3. Arrows follow the boundary walk. Each triangle contributes G_3 of z. The forced path in (c) reaches color 3, giving the extra factor z.",
  "mark-visits": "For K = 2 the walk 0,1,2,1,0,1,2,1,0 visits the same vertex of color 2 twice. Both choices of mark give the same corner after pruning.",
  "color-path": "For K = 2 each internal vertex contributes two corner factors. Multiplying the seven weights gives the contribution (z1 z2) squared times (f g) to the eighth power to E_11.",
  "leaf-chain": "For K = 2 the walk in (a) takes four steps from A to B and eight back, including the excursion to the right of B. In (b) the two new leaves determine a chain contributing to the coefficient of z1 z2 squared in E_11.",
  "vertex-matrix": "Summing over the endpoint signs in cyclic order gives the same trace in both cases. At the marked corner, B_c squared replaces B_c.",
  "ft-polytope": "For a face with two sides of lengths y1 and y2, the mark accounts for q_r equal to x_r minus y1 minus y2. The darker triangle is the region where y1, y2 and q_r are all at least eta.",
  "matching-insertion": "The solid edges belong to one pairing and the dashed edges to another. In (b) the common pair {5,6} forms a second cycle. In (c) splitting {4,1} lengthens the original cycle from four to six points.",
  "cycle-root-factors": "Identify endpoints with the same letter. In (a) the top boundary goes around the core once, and the bottom boundary has two possible directions. In (b) the top side continues along the bottom side, so one boundary goes around the core twice.",
}

figures = {}
for slug, alt in alts.items():
    figures[slug] = {"src": f"figures/{slug}.svg", "alt": alt}

manifest = {"figures": figures}
out = Path("website/scripts/figure_manifest.json")
out.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
print("wrote", len(figures), "figure entries to", out)
# verify all SVGs exist
missing = [s for s in alts if not Path("website/dist/figures", s + ".svg").is_file()]
print("missing SVGs:", missing)
