# Read-only statement fidelity audit

The final independent comparison found no substantive mismatch between
Theorem 1.1 in `product RMT.tex` (lines 43–87) and the two closed Lean targets.
This review did not edit sources or invoke a compiler.

- `Model/Definitions.lean:21–44` uses independent real N(0,1) coordinates,
  N^(-1/2) scaling, increasing factor order and Q=P P^T, matching manuscript
  lines 43–45. Independence is proved in `Probability/Integrability.lean:19–30`.
- `Definitions.lean:46–66` gives the manuscript's lambda_K, alpha_K,
  edge scale, unnormalized trace and lambda_K^(-n) normalization. The
  expectation is a Gaussian Bochner integral, with integrability at
  `Probability/Integrability.lean:125`.
- `Model/Wishart.lean:13–51` identifies factor count 1 at the same N with
  N^(-1) G G^T and 4^(-m) normalization. `Definitions.lean:54–57` uses
  floor((alpha_1/alpha_K)n_j). `Model/Scales.lean:80–99` proves floor agreement
  and positivity.
- `Definitions.lean:68–87` has every positive sublinear K_N, fixed positive s,
  every 0<epsilon<M, and every positive integer vector in the entire closed
  window. The eventual threshold precedes the power-vector quantifier.
- `Model/WindowSupremum.lean:18–50` enumerates the exact admissible window.
  The empty-window convention is immaterial to the limit because eventual
  nonemptiness is proved in `Model/WindowAsymptotics.lean:45`.
  `Main/TargetEquivalence.lean:21–34` preserves all quantifiers.
- `Main/Theorem.lean:17` and line 22 export those exact closed targets without
  reconstruction-count or asymptotic hypotheses.

The separate kernel audit is `main-closed-target-audit-verified.json`.
The required fresh Desktop compilation remains independently recorded by
`main-completion-verified.json` when that build succeeds.
