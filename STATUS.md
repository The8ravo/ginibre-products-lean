# Ginibre products

The November manuscript uses a transfer matrix on adjacent colors to reconstruct
the chains between retained vertices. The marked corners remain in the diagram.
The private reader, PDF, and TeX download use this author revision.

Theorem 1.1 is available as `GinibreProducts.traceComparisonWithWishart`,
including both uniform moment bounds. It uses the historical trace-comparison
proof. The latest Lean additions establish the edge transfer, the Raney
coefficient at a marked corner, and the leading two-state color sum. The
complete endpoint-assignment proof of reconstruction and the fixed-diagram
limit in the new representation are not closed in Lean. Theorem 1.2 (joint GOE
edge limit and Tracy–Widom law) has no closed Lean proof in this project.

The old main proof's 539 mathematical modules match the historical full build
byte for byte. New and edited Lean files were checked against pinned imports
from the historical build. The full project was not rebuilt for this revision.

- Private reader: https://ginibre-products-paper.zouguangyi2001.chatgpt.site/
- Private source repository: https://github.com/The8ravo/ginibre-products-lean
