import GinibreProducts.Estimates.FaceLattice

/-! The literal normalized side-length sum in the moving-fiber lemma. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Estimates
noncomputable section

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

def graphEdgeWeight (m : ℕ) : ℝ := ((m : ℝ) + 1) ^ (-3 / 2 : ℝ)

/-- This is the actual finite side-count sum, retaining the marked-side
counts and the two separate occurrences at every edge. -/
def graphSideSum (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (n : Face → ℕ) : ℝ :=
  ∑ m : LiteralSideCounts d n,
    (∏ f, (m.val ⟨f, none⟩ : ℝ)) *
      ∏ e, graphEdgeWeight (m.val (S.sides (e, false)) + m.val (S.sides (e, true)))

def normalizedGraphSideSum (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (a : ℝ) (n : Face → ℕ) : ℝ :=
  a ^ (-(Fintype.card Edge : ℝ) / 2) * graphSideSum d S n

end
end GinibreProducts.Estimates
