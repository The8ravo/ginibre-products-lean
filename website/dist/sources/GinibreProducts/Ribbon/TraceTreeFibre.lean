import GinibreProducts.Ribbon.TraceWeight
import GinibreProducts.Ribbon.TraceOneFaceConnected
import GinibreProducts.Ribbon.TraceContourLetters

/-!
# The exact one-trace tree coefficient as an actual Wick fibre

The connectedness proof on a single labelled face is automatic.  Removing
that redundant proof leaves the original matching, its original color
compatibility, and the defect of its actual incidence graph.
-/

set_option autoImplicit false

noncomputable section

namespace GinibreProducts.Ribbon

open GinibreProducts.TraceExpansion
open GinibreProducts.Probability

/-- Actual one-trace Wick matchings with the tree graph defect. -/
abbrev OneTraceTreeMatching (K n : ℕ) :=
  {M : PerfectMatching (OneTraceSlots K n) //
    WickQuotient.traceColorCompatible K (fun _ : Fin 1 => n) M ∧
      (traceGraph K (fun _ : Fin 1 => n) M).defect = -1}

/-- The single-face connectivity certificate adds no combinatorial choices. -/
def oneTraceConnectedTreeFibreEquiv (K n : ℕ) :
    {M : Cumulants.CompatibleTraceConnectedMatching K (fun _ : Fin 1 => n) //
      (traceGraph K (fun _ : Fin 1 => n) M.1.1).defect = -1} ≃
        OneTraceTreeMatching K n where
  toFun M := ⟨M.1.1.1, M.1.2, M.2⟩
  invFun M := ⟨⟨⟨M.1, traceMatchingConnected_oneFace K n M.1⟩, M.2.1⟩, M.2.2⟩
  left_inv M := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv M := by
    apply Subtype.ext
    rfl

/-- This cardinal is precisely the original connected Wick coefficient. -/
theorem connectedGraphDefectCount_oneTrace_eq_card_treeMatching (K n : ℕ) :
    connectedGraphDefectCount K (fun _ : Fin 1 => n) (-1) =
      Nat.card (OneTraceTreeMatching K n) := by
  classical
  calc
    _ = Fintype.card
        {M : Cumulants.CompatibleTraceConnectedMatching K (fun _ : Fin 1 => n) //
          (traceGraph K (fun _ : Fin 1 => n) M.1.1).defect = -1} :=
      (Fintype.card_subtype _).symm
    _ = _ := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_congr (oneTraceConnectedTreeFibreEquiv K n)

end GinibreProducts.Ribbon
