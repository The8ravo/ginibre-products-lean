# Independent audit of set and cardinality notation

Reviewed prose candidate: `revised.tex`, SHA-256 `9b8e64758de99d2e548f2fec9f43364c299b6a87a82948bea4871c4e4736ead6`.

Baseline: `audit-baseline-2809.tex`, SHA-256 `2809065584db462ea7ac92ad5f38e9925d9645cebc55c1a0968d58c37b17cb8f`.

Final integrated source: `../final-plain.tex`, SHA-256 `832fdd621234e62c96bfda46269e153e35a624c8de86e96cb84cc24cec56239d`.

## Scope and verdict

This review covers the full-body conversion from scalar graph-size aliases `E,V` to the cardinalities `|E|,|V|`, the shorter reduced-graph definition, and the associated count-proof notation. No unresolved mathematical issue was found within this scope. This is not a new proof audit of the whole main theorem, a Lean build or a visual certification.

The new definition makes `E,V` the edge and vertex sets of the fixed reduced graph. It uses their cardinalities in every numerical role. Later `\deg_S(v)` occurrences are preserved, as requested in the latest author clarification; only the introductory notation sentence was removed. The half-edge definition already defines degree.

## Concrete mathematical checks

- The reduced-graph degree sum remains `sum(deg−2)=2|E|−2|V|=2h`; hence `1≤|V|≤2h`, `h+1≤|E|≤3h`, and `3h−|E|=sum(deg−3)`. Trivalence remains equivalent to `|E|=3h` and yields `|V|=2h`.
- Euler's formula uses `|V|−|E|+s`. The defect definition is now stated next to the topological index as `h=|E|−|V|`. Tree and single-cycle indices are unchanged.
- The side-count lattice has `2|E|` coordinates. The constrained graph integral has `2|E|−s` free coordinates. Multiplying their scaling, the `s` marks and the `|E|` kernels of degree `−3/2` gives exponent `|E|/2`, matching both the Riemann-sum normalization and the subsequent leading coefficient.
- All local-color factors now use `((K+1)^2/2)^{|V|}`, `(K+1)^{|V|}`, and numerical edge factors `C_s^{|E|}` or `C^{|E|}`. The color exponent reduces to `2|E|−|V|−d`, and removal of the `|E|−d` block factors leaves `h=|E|−|V|`.
- The regular-edge subset size is `k=|E|−|J|`. The nonleading graph estimate is `a_N^{−(3h−|E|+|J|)/2}`. Its vanishing criterion, the all-singular exponent `|E|/2`, and the trivalent cancellation are unchanged mathematically.
- The fixed-graph upper bound uses `C_s^{|E|}(p+|E|)^{k/2}` and the proof uses the same numerical `p+|E|` bound. There are `2^{|E|}` subsets `J`.
- A proof-local integer `q` indexes varying edge counts in the global map bound. It is not a set-valued summation variable. The number of vertices is `q−h`, the degree compositions have `q−h` parts summing to `2q`, and the factorial quotient is `(2q)!/(q!(q−h)!)`. Its factorization as `binom(2q,q) q!/(q−h)!` yields the same bound `4^q q^h`. The tail proof sums over `h+1≤q≤3h`.
- The shortened definition no longer repeats inherited face data, but the contraction explicitly keeps its surface embedding, twists, face labels and directions. The isomorphism, decoration and reconstruction rules still preserve those data and the original corner-to-side mark assignment. Their multiplicities and symmetry argument are unchanged.

## Issues found and repaired before the freeze

1. The new count statement allowed every positive integer edge count, but its factorial proof initially used `(q−h)!` without excluding empty classes. The final proof first notes that the count is zero outside `h+1≤q≤3h`, so every factorial and composition in the proof has its proper domain.
2. The shortened definition initially removed the only explicit instruction to forget colors and internal chain data. The final contraction definition restores that short clause. Thus `S` remains the uncolored reduced graph over which all color decorations are summed; the change does not accidentally retain colors as part of its isomorphism class.

Both were local definition/proof-domain issues introduced during shortening. Neither remains unresolved in the frozen candidate.

## Mechanical comparison and independent count check

`audit_cardinality_changes.py` and `independent-cardinality-checks.json` record the exact reviewed hashes. They verify:

- all 137 ordered labels are unchanged;
- the main theorem environment and the full Section 4 body are unchanged;
- all seven expectation-macro occurrences remain unchanged;
- all six later degree-notation formulas agree after the intended cardinality conversion;
- the only remaining bare `E,V` in the body are their set declarations;
- the baseline has 965 parsed body math spans and the candidate 963, with their normalized changes retained in the receipt for inspection.

The changed definitions, moved `h` declaration and local `q` formulas were checked mathematically rather than inferred from string replacement. A separate reviewer checked the global count/dimension interface in `math-count-review.md`, including exact correspondence of 110 mathematical spans in the fixed-limit/fixed-bound region. Its finite factorial checks are supplementary evidence, not a proof of an unbounded statement.

## Final integrated binding

I independently compared the final integrated source at SHA `832fdd621234e62c96bfda46269e153e35a624c8de86e96cb84cc24cec56239d` with the reviewed candidate at SHA `9b8e64758de99d2e548f2fec9f43364c299b6a87a82948bea4871c4e4736ead6`. After line-ending normalization, their document bodies are identical. All ordered labels are identical. The mathematical verdict here therefore applies to the final integrated body. The native-figure prefix changes are covered separately by the figure audit.
