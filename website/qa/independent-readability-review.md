# Independent fresh-reader review

Reviewed file: `final-plain.tex`

SHA-256: `2fda48c9ad0a85409071e09146fb014f8037ec65c1c38d034a9554b41f80f47d`

Scope: a fresh expert reading of Section 2 definitions and reductions; the local objects needed from Section 3; Section 4's opening, main proposition, proof organization, and decorated-edge consequence; affected uses in Section 5. This is a scoped terminology and readability review. It does not certify full mathematical proof closure, the Lean proof boundary, compilation, or graphical layout.

## Findings

No unresolved blocking issue was found within this scope. The final version addresses the user's requested order: the displayed identity for the full edge comes first, Proposition 4.1 estimates the chain matrix, and the later lemma includes the fixed end chains. The proposition no longer asks readers to understand the end-chain normalization before seeing what the matrix itself contributes.

The opening explicitly restricts `G = L M R` to an edge containing a block sequence. It states that direct chains have no matrix factor, and identifies the excluded retained-vertex corners. This is necessary: the displayed identity should not be read as a universal formula for every edge decoration. Both qualifications are visible before the proposition.

The proposition uses only the existing chain matrix, its original color indices, the two coefficient indices, and the critical parameters. Reversed indices, the finite sum `Theta`, and the divided difference are introduced in the calculation that needs them. The forward reference specifying the positive split is acceptable: the proposition asserts existence and estimates, while the following subsection constructs it. The proof order is visible after the statement.

One minor sentence fragment in the proof was found during reading: the phrase introducing the displayed constant identities lacked a predicate. The frozen version uses “The constants satisfy”, which resolves it without changing mathematics. No remaining repair is requested from this review.

## Exact source comparison

Primary source checked directly: Liu–Zou, arXiv:2508.17838v2, [Section 2.1, Definitions 2.1–2.3](https://arxiv.org/html/2508.17838v2#S2.SS1).

The source defines ribbon graphs through embeddings in compact surfaces with disc faces and permits nonorientability. The manuscript adopts the closed-surface specialization appropriate to complete Wick pairings. Its vertex discs and edge strips explain the embedding locally without replacing that definition.

The source places marks at vertices and retains marked degree-two vertices in a diagram. The manuscript instead retains original corner visits and, after reduction, marked sides. It explicitly states this difference and explains why it suppresses all degree-two vertices. The source attribution therefore supports the common terminology and contraction operations without asserting identical marking conventions.

The added notions of colors, matrix arrows, sides, boundary circuits, and corners are defined locally before their later uses. They supply the extra data needed for this product model. The text does not suggest that the source already contains the new colored boundary data or transfer-matrix construction.

## Cross-section readability checks

- Section 2 separates an underlying embedded graph from its original corner marks and subsequent marked-side reduction. Loops have two half-edges, repeated boundary visits remain separate, and twists are retained by strip attachments.
- The names “reduced ribbon graph” and “diagram” are explicitly made synonyms here; the change from the source's marked-vertex convention is explained immediately after the definition.
- Section 3 defines lower and upper turns before using them to define blocks. It identifies ownership of the exterior lower turns, so the three factors in the opening of Section 4 have a recoverable meaning.
- The critical-value paragraph distinguishes finite local factors from a chain-matrix entry that may diverge. The later decorated-edge estimate normalizes by the finite end factors rather than by the full chain entry.
- Section 5 uses the decorated-edge lemma for full-edge estimates and the matching leading asymptotic for the fixed-graph limit. The matrix proposition remains the analytic input, and the local color factors retain their later role.
- The text distinguishes total-side-length bounds and leading asymptotics from the product estimate for the remainder; it does not claim that exact coefficients depend only on the sum of the two indices.

Status: scoped readability and definition-attribution pass complete, with no unresolved requested correction. Coefficient estimates and global proof closure require their separate mathematical reviews.
