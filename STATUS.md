# Ginibre products

`GinibreProducts.traceComparisonWithWishart` proves Theorem 1.1 and its
uniform mixed-moment bounds. The public `mainTheorem` and `mainSupremum`
use the retained endpoint proof in `Main/RetainedEndpointComparison.lean`.

`Ribbon/RetainedEndpointKernel.lean` proves the endpoint coefficient
formula for each actual Wick fibre. Each marked corner keeps its own
grade. `Limits/RetainedEndpointDiagramLimit.lean` proves the uniform
fixed-diagram limit. `Main/RetainedEndpointComparison.lean` proves
the moderate-defect bound. The one-face cycle uses the annular convolution and a factor-uniform
square-root error. The moderate-defect sum is bounded by
`(C / sqrt h)^h`. The tree and high-defect estimates complete the comparison.

The 236-module proof at `df7c087` passed the warning-free incremental build.
The current source removes unused declarations checked against source
references and cached proof dependencies.
The trace comparison, both uniform moment bounds, and the two original closed
formulations retain their statements. The axiom audits list `propext`,
`Classical.choice` and `Quot.sound`. The build checkpoint for the checked commit is
`verification/parallel-checkpoint.json`. The earlier fresh build of the
395-module revision is recorded in `verification/main-completion-verified.json`. The joint singular-value
limit and its Tracy–Widom consequence are proved in the manuscript.

- Private reader: https://ginibre-products-paper.zouguangyi2001.chatgpt.site/
- Private source repository: https://github.com/The8ravo/ginibre-products-lean
