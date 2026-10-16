import GinibreProducts.Main.Theorem

/-!
The final audit requires closed proofs of both original targets. Its two
examples cannot accept a reconstruction-count or comparison hypothesis.
This module is checked only after the complete main proof is certified.
-/

set_option autoImplicit false

example : GinibreProducts.MainTheoremStatement := GinibreProducts.mainTheorem
example : GinibreProducts.MainSupremumStatement := GinibreProducts.mainSupremum

#print axioms GinibreProducts.mainTheorem
#print axioms GinibreProducts.mainSupremum
#print GinibreProducts.MainTheoremStatement
#print GinibreProducts.MainSupremumStatement
#print GinibreProducts.WishartComparisonUniform
#print GinibreProducts.mixedTraceMoment
