# Ginibre products

`GinibreProducts.traceComparisonWithWishart` proves Theorem 1.1 and its
uniform mixed-moment bounds. The public `mainTheorem` and `mainSupremum`
use the retained endpoint proof in `Main/RetainedEndpointComparison.lean`.

`Ribbon/RetainedEndpointKernel.lean` proves the endpoint coefficient
formula for each actual Wick fibre. Each marked corner keeps its own
grade. `Limits/RetainedEndpointDiagramLimit.lean` proves the uniform
fixed-diagram limit. `Main/RetainedEndpointComparison.lean` proves
the moderate-defect bound. The tree, cycle and high-defect estimates complete
the comparison.

On November 10, 2026, all 395 project and audit modules were rebuilt from
source without warnings. The audits of the trace comparison with both
uniform moment bounds and the two original closed formulations list
`propext`, `Classical.choice` and `Quot.sound`. The build receipt is
`verification/main-completion-verified.json`. The joint singular-value
limit and its Tracy–Widom consequence are proved in the manuscript.

- Private reader: https://ginibre-products-paper.zouguangyi2001.chatgpt.site/
- Private source repository: https://github.com/The8ravo/ginibre-products-lean
