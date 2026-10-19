# Author TeX delta and mathematical interface audit

Input: attachment `89e1cd53-5411-447a-a903-b0dfc08fbb9b/Pasted text.txt`, SHA-256 `823361345096d7e018b049a7743188ffc5b088a503f060ae1c381dbf81a06b19`.

Scope: compare the full new author source with the previous original TeX and canonical manuscript body; independently inspect the changed reconstruction/coefficient/color-sum/fixed-graph passages. This is a delta audit, not a new claim that every analytic step is a single closed Lean theorem.

## Result

No theorem strength, hypothesis, normalization, coefficient formula, graph-integral formula, or asymptotic statement changes. All 136 labels and 37 theorem/lemma/proposition/definition environments are retained. The main theorem source is exactly unchanged (SHA-256 `7a4ba02f0b3dd7a753f3f0a30c8fa8d68d5bdd251870d15aa3bf3c18c67adf72`). The marked-corner coefficient lemma and fixed-marked-graph limit are exactly unchanged.

The new text clarifies existing mathematical interfaces:

- Lines 1831–1856 make the existing `H^J` convention explicit: replace edge factors only, use regular parts on `J`, singular parts elsewhere, retain every marked-corner derivative. Direct chains have singular part zero. This is equivalent to the old prose definition and finite product expansion.
- Lines 1889–1907 distinguish the edge-side counts `m_sigma` from marked-corner counts `q_r`. A marked restoration enters only `q_r`, preventing double counting. The corner-to-following-side bijection is unchanged.
- Lines 1962–1975 spell out the existing power count `(2|E|-|V|-d)-(|E|-d)=h`. At a degree-two mixed-sign vertex, the marked monotone corner supplies the needed `(K+1)^(-1)`. No new estimate is asserted.
- Lines 1865–1871 place the already-proved nonleading exponent `(3h+s-|E|+|J|)/2` earlier as a guide. Since `a_N -> infinity`, `|E| <= 3h+s`, only equality with `J` empty can remain at leading order. Equality forces distinct marked bivalent vertices and all other vertices trivalent, as before.
- Lines 1983–2001 make the side index convention in the integral explicit. Every one of the `2|E|` side coordinates remains; marked restorations remain the residual face lengths.

## Targeted checks

1. Prescribed marked corners remain in the reduced graph. In the decorated series, `z d/dz` acts on its single displayed local corner factor, even when the face variable occurs elsewhere. No derivative of a whole side or face is introduced.
2. The marked upper-turn degree-one atom remains in the uniform coefficient upper bound. The conditions `t in {0,1}`, `1 <= d <= K`, and uniformity in `K,t,d` remain unchanged.
3. The uniform fixed-graph proof still first restricts side and marked-corner counts to at least `eta a_N`, sums the positive local color weights, and only then removes the boundary region. It does not claim a fixed-decoration relative asymptotic uniformly up to the boundary.
4. The local leading mass and normalization still use `|E|=3h+s`, `|V|=2h+s` and the same `(4 pi)^(-s)` residual-corner integral. The two displayed cancellation constants are unchanged.
5. The proof of the edge coefficient lemma now consistently writes the regular kernel in its exterior lower-color coordinates `(M_K^reg)_{i_x i_y}`; this is the same kernel as the earlier reversed-index hatted expression with `a=K-i_x`, `b=K-i_y`.

No new mathematical defect was identified in the revised material. The references to the earlier analytic bounds and hypotheses were checked within the manuscript; external-input verification was not repeated because their source contracts did not change.

## Figure update required

The preamble changes only the `chain-decoration` figure: delete six `x,y` node labels from panels (b),(c). Regenerate Figure 9 from the attachment macro, preserving this change. Other embedded figure bodies are unchanged. The Figure 9 caption is shortened and its numerical worked example `(uv)^3(F_2(u)F_2(v))^10` is moved into the main text. The numerical weight is unchanged (`3+3+2+2=10`).

## Consequences for Lean and pruning

No Lean theorem type needs weakening or strengthening to follow this author delta, and no formerly used mathematical statement disappears. Hence **the TeX delta itself supplies no obsolete Lean interface**. Safe module pruning requires the separate reverse-import and website-target dependency audit.

Do not remove `Main.ActualPositiveCounts` or `Ribbon.MarkedReductionPushforward` simply because the manuscript avoids an auxiliary fully contracted `S`. The current closed main theorem imports `Main.ActualPositiveCounts`, which uses the exact retained-class-to-fully-suppressed regrouping internally. Removing that route before replacing its count-to-limit interface would break the closed theorem.

Keep honest website scope for the new direct graph path: actual retained-corner raw reconstruction/fibre counting is formally proved; `Limits.RetainedGraphIntegral` defines the direct integral and proves positivity/scaling, and explicitly does not assert its integrability or coefficient limit. The unchanged direct individual-graph analytic limit must remain marked as supported components unless a new closed endpoint is supplied.

## Final fresh pass

Re-read the changed definitions and the unchanged dependent pointed-corner and fixed-graph statements after forming these findings. All reported formula changes are presentational or explicit versions of existing definitions; no author text was edited by this audit. Reports and diff files were written only under the review directory.
