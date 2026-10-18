from pathlib import Path
import re,json

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
text=(BASE/'proposed-baseline.tex').read_text(encoding='utf-8')
def replace(old,new):
    global text
    assert text.count(old)==1,(text.count(old),old[:110])
    text=text.replace(old,new)

replace(r'We use the Okounkov contraction in Definition~2.3 of \cite{liu2025edge}, with face marks carried to sides as follows.',
        r'We use the Okounkov contraction in Definition~2.3 of \cite{liu2025edge}, retaining vertices that support face marks.')
replace('In every other case, replace each maximal chain of degree-two vertices by one edge. Its endpoints have degree at least three and may coincide, so loops and multiple edges are allowed. Keep the surface embedding, including its cyclic orders and twists, and the labels and directions of the faces, but forget the colors and internal chain data.',
        'In every other case, carry each face mark to its supporting corner after the trees have been collapsed. Replace each maximal chain whose internal vertices are unmarked and have degree two by one edge. Keep every marked vertex. The endpoints may coincide, so loops and multiple edges are allowed. Keep the embedding, cyclic orders, twists, face labels and directions, and marked corners, but forget the colors and internal chain data.')
start=text.index('Collapse each attached tree to its root corner')
stop=text.index('\\begin{figure}',start)
old_assignment=text[start:stop]
new_assignment=r'''Collapse each attached tree to its root corner, carrying every corner and mark to that root corner. Keep different boundary visits to the same vertex distinct. Marked degree-two vertices remain in the reduced graph; see Figure~\ref{fig:reduction}.

'''
text=text[:start]+new_assignment+text[stop:]
old=re.search(r'\\begin\{definition\}\[Reduced and marked reduced ribbon graphs\].*?\\end\{definition\}',text,re.S).group()
replace(old,r'''\begin{definition}[Marked reduced ribbon graphs]
\label{reduced-diagram-definition}
A \emph{marked reduced ribbon graph} is a pair \((\Gamma,\zeta)\), where \(\Gamma\) is a nonempty connected ribbon graph which is not a cycle, and \(\zeta_r\) marks a corner on the boundary of face \(r\). Every vertex has degree at least two, and every degree-two vertex supports a mark. Different marked corners may have the same supporting vertex. The vertex and edge sets \(V,E\) include these marked vertices and their incident edges.
\end{definition}''')
old=re.search(r'\\begin\{lemma\}\[Size of a reduced graph\].*?\\end\{proof\}',text,re.S).group()
replace(old,r'''\begin{lemma}[Size of a marked reduced graph]
\label{reduced-graph-lemma}
Let \((\Gamma,\zeta)\) be a marked reduced graph with \(s\) faces, and let \(b\) be its number of degree-two vertices. Then \(b\leq s\), \(h=|E|-|V|>0\), and
\[
 1\leq |V|-b\leq2h,\qquad
 h+1\leq |E|-b\leq3h,\qquad
 3h+b-|E|=\sum_{\substack{v\in V\\\deg_\Gamma(v)\geq3}}(\deg_\Gamma(v)-3).
\]
Thus \(|E|=3h+b\) exactly when every vertex of degree at least three has degree three.
\end{lemma}

\begin{proof}
Every degree-two vertex supports a mark, so \(b\leq s\). Since \(\Gamma\) is not a cycle, at least one vertex has degree at least three. The degree sum gives
\[
 \sum_{\deg_\Gamma(v)\geq3}(\deg_\Gamma(v)-2)=2h.
\]
Every summand is at least one, so \(h>0\) and \(1\leq|V|-b\leq2h\). Use \(|E|-b=|V|-b+h\) for the edge bounds. Subtracting \(|V|-b\) from the last sum gives the stated identity, whose summands are nonnegative.
\end{proof}''')

# From this point on, the old local analysis is applied only to the fully
# contracted auxiliary graph and its aggregate fibre, never to a new fibre.
start=text.index(r'\section{Reconstructing a ribbon graph}')
stop=text.index(r'\section{Completing the Wishart comparison}')
part=text[start:stop]
part=part.replace(r'\Gamma', 'S').replace(r'\zeta',r'\eta')
part=part.replace(r'\mathfrak F',r'\widehat{\mathfrak F}')
text=text[:start]+part+text[stop:]

intro_start=text.index(r'Fix \(K\geq1\) and a reduced graph \(S\).')
intro_stop=text.index(r'\subsection{Fuss--Catalan trees',intro_start)
intro=r'''For the coefficient estimates, fully contract a marked reduced graph \((\Gamma,\zeta)\) by also suppressing its marked degree-two vertices. This gives a graph \(S\) of minimum degree three. Send a mark at a suppressed vertex to the side of its chain on which its corner lies; send a mark at a surviving vertex to the side immediately following its corner. Write \((S,\eta)\) for this fully contracted data, and \(V=V(S)\), \(E=E(S)\). A graph \(S\) is \emph{trivalent} if every vertex has degree three.

Define the grouped diagram function by
\begin{equation}
 \widehat{\mathfrak F}_{K,S,\eta}(n)
 :=\sum_{\substack{[(\Gamma,\zeta)]\\
          \text{full contraction of }(\Gamma,\zeta)=(S,\eta)}}
          \mathfrak F_{K,\Gamma,\zeta}(n).
 \label{fully-contracted-diagram-function}
\end{equation}
Suppressing the \(b\) degree-two vertices removes \(b\) edges and \(b\) vertices, so \(h=|E|-|V|\) is unchanged and \(|E|\leq3h\) by Lemma~\ref{reduced-graph-lemma}. At most \(s\) marked vertices were suppressed. Hence each fixed \((S,\eta)\) has only finitely many marked reduced preimages: insert at most \(s\) vertices along its edges and specify the marked corners and their order. Full contraction of an original ribbon graph factors through its marked reduction. Thus \eqref{fully-contracted-diagram-function} counts exactly the original ribbon graphs with fully contracted data \((S,\eta)\).

Fix \(K\geq1\) and \((S,\eta)\). We derive an exact coefficient formula for \(\widehat{\mathfrak F}_{K,S,\eta}(n)\) by restoring trees, degree-two chains and face marks. The reconstruction proceeds from each edge to the whole ribbon graph. Section~\ref{tree-pruning-preimages} counts the trees in each corner. Section~\ref{block-compression-preimages} sums chain lengths, Section~\ref{end-chain-encoding-preimages} supplies their end pieces, and Section~\ref{local-reconstruction-subsection} joins them and restores the original marks.

Use variables \(u,v\) for an edge's two sides. Assign each original corner to the side containing it after full contraction, using the following side for a surviving vertex corner and the root corner for a corner in an attached tree. The variables count the color-\(K\) corners assigned to each side; their total on face \(r\) is \(n_r\).

'''
aux,roadmap=intro.split(r'Fix \(K\geq1\) and \((S,\eta)\).',1)
text=text[:intro_start]+r'Fix \(K\geq1\) and \((S,\eta)\).'+roadmap+text[intro_stop:]
section_start=text.index(r'\section{Reconstructing a ribbon graph}')
text=text[:section_start]+r'''\paragraph{Full contraction.}
\label{fully-contracted-diagram-definition}
'''+aux+text[section_start:]
replace(r'For every marked reduced graph \((S,\eta)\) and \(n\in\mathbb Z_{>0}^s\), the diagram function from Definition~\ref{marked-reduction-fibre-definition} is',
        r'For every fully contracted pair \((S,\eta)\) and \(n\in\mathbb Z_{>0}^s\), the grouped diagram function \eqref{fully-contracted-diagram-function} is')
replace(r'\begin{theorem}[Limit for a fixed ribbon graph]',r'\begin{theorem}[Limit for a fixed fully contracted graph]')
replace(r'The corner-to-side assignment in Section~\ref{pruning-diagram-subsection} covers corners in collapsed trees, in chain interiors and at retained vertices, each exactly once.',
        r'The corner-to-side assignment above covers corners in collapsed trees, in chain interiors and at retained vertices, each exactly once.')
replace(r'Conversely, applying the Okounkov contraction to a ribbon graph in \(\mathscr R_K^{\mathrm{conn}}(n)\) recovers \(S\), its decoration, all full chains and corner restorations, and the chosen marked points.',
        r'Conversely, fully contracting a ribbon graph in \(\mathscr R_K^{\mathrm{conn}}(n)\) recovers \(S\), its decoration, all full chains and corner restorations, and the chosen marked points.')
replace('For \\(h>0\\), contraction and corner assignment give a unique marked reduced class.',
        'For \\(h>0\\), contraction and corner transport give a unique marked reduced class.')

# Aggregate bounds are stated for actual marked diagrams, including their
# degree-two vertices. The proof computes the identical grouped sum over S.
pattern=r'\\sum_\{\\substack\{\[\(S,\\eta\)\]\\\\\|E\(S\)\|-\|V\(S\)\|=h\}\}\s*\\widehat\{\\mathfrak F\}_\{K,S,\\eta\}\(n\)'
def aggregate(_):
    return r'\sum_{\substack{[(\Gamma,\zeta)]\\|E(\Gamma)|-|V(\Gamma)|=h}}'+'\n'+r'\mathfrak F_{K,\Gamma,\zeta}(n)'
text,n=re.subn(pattern,aggregate,text)
assert n==5,n
replace(r'For each marked reduced graph, sum \eqref{one-diagram-bound} over the \(2^{|E|}\) sets \(J\).',
        r'By \eqref{fully-contracted-diagram-function}, the sum over marked reduced graphs equals the grouped sum over \((S,\eta)\). For each such pair, sum \eqref{one-diagram-bound} over the \(2^{|E|}\) sets \(J\).')
replace(r'Fix an integer cutoff \(H\geq1\). By Lemma~\ref{reduced-graph-lemma}, only finitely many marked reduced isomorphism classes satisfy \(0<|E|-|V|<H\). These classes are defined without colors, so the same set indexes both ensembles. For each class, Theorem~\ref{fixed-diagram-limit} gives the same limiting contribution at \(x\) and \(\widehat x\), with zero limit unless the graph is trivalent.',
        r'Fix an integer cutoff \(H\geq1\). Use \eqref{fully-contracted-diagram-function} to group the marked reduced graphs by \((S,\eta)\). Since \(|E(S)|\leq3h\), only finitely many fully contracted classes satisfy \(0<h<H\). These classes are defined without colors, so the same set indexes both ensembles. For each class, Theorem~\ref{fixed-diagram-limit} gives the same limiting contribution at \(x\) and \(\widehat x\), with zero limit unless \(S\) is trivalent.')

captions=json.loads((BASE/'figures/captions.json').read_text(encoding='utf-8'))
for slug in ['reduction','marked-reduced']:
    caption=next(x['caption_tex'] for x in captions if x['slug']==slug)
    pattern=r'(\\paperfigure\{'+slug+r'\}\n\\caption\{).*?(\}\n\\label\{fig:'+slug+r'\})'
    text,count=re.subn(pattern,lambda m:m[1]+caption+m[2],text,flags=re.S)
    assert count==1

# Keep eta available for the existing cutoff and Wick matchings. Side marks
# on S are images of the actual corner marks and use a hat, not a new letter.
for old,new in [
    (r'(S,\eta)',r'(S,\widehat{\zeta})'),
    (r'{K,S,\eta}',r'{K,S,\widehat{\zeta}}'),
    (r'{S,\eta}',r'{S,\widehat{\zeta}}'),
    (r'{\eta_r}',r'{\widehat{\zeta}_r}'),
    (r'\(\eta_r\)',r'\(\widehat{\zeta}_r\)'),
    (r'marked sides \(\eta\)',r'marked sides \(\widehat{\zeta}\)'),
]:
    text=text.replace(old,new)
text=text.replace(r'Fix a marked reduced graph \((S,\widehat{\zeta})\)',
                  r'Fix fully contracted data \((S,\widehat{\zeta})\)')
text=text.replace('only trivalent reduced graphs contribute','only trivalent fully contracted graphs contribute')
text=text.replace('removing attached trees and degree-two chains leaves a ribbon graph of minimum degree three.',
                  'removing attached trees and unmarked degree-two vertices gives a marked reduced graph. Fully contracting its remaining degree-two vertices gives a graph of minimum degree three.')
text=text.replace('We group them by their reductions after removing trees and degree-two chains, keeping the sides assigned to the original marks.',
                  'We group them by their reductions after removing trees and unmarked degree-two vertices, keeping the marked corners.')

(HERE/'new-baseline.tex').write_text(text,encoding='utf-8',newline='')
print('Wrote marked-vertex manuscript; all analysis uses grouped S-fibres.')
