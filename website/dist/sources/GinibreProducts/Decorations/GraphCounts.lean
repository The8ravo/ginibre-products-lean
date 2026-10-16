import GinibreProducts.Decorations.VertexCorners
import GinibreProducts.Ribbon.FlagMultigraph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

/-! Pure counts of actual incidence fibers and partner-orbit edges. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section
attribute [local instance] Classical.propDecidable

section Fibers

variable {Dart : Type*} [Fintype Dart]
    (P : Ribbon.VertexPresentation.Data Dart) [Fintype P.RotationOrbit]

local instance graphCountDartsFintype (v : P.RotationOrbit) :
    Fintype (P.DartsAt v) := Subtype.fintype _

/-- The original darts are partitioned by their actual rotation-orbit fibers. -/
theorem sum_card_dartsAt :
    (∑ v : P.RotationOrbit, Fintype.card (P.DartsAt v)) = Fintype.card Dart := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv P.dartVertex)
  simpa only [Fintype.card_sigma] using h

end Fibers

section FiniteGraph

variable {Dart : Type} [Fintype Dart]
    (P : Ribbon.VertexPresentation.Data Dart) [Fintype P.RotationOrbit]

local instance graphCountFiniteDartsFintype (v : P.RotationOrbit) :
    Fintype (P.DartsAt v) := Subtype.fintype _

omit [Fintype P.RotationOrbit] in
/-- Actual edge orbits satisfy the handshaking identity, also for loops. -/
theorem card_dart_eq_two_mul_pair_card :
    Fintype.card Dart = 2 * Nat.card P.Pair := by
  let G := (P.flagMap).toMultigraph
  have hD : Fintype.card Dart = Fintype.card G.Dart :=
    Fintype.card_congr P.halfedgeEquiv.symm
  have hE : G.edgeCount = Nat.card P.Pair := by
    change Fintype.card G.Edge = Nat.card P.Pair
    rw [Fintype.card_eq_nat_card]
    exact Nat.card_congr (((P.flagMap).edgeEquiv).symm.trans P.edgeEquiv)
  rw [hD, G.card_dart_eq_two_mul_edgeCount, hE]

/-- Degree at least three gives the actual inequality V <= E. -/
theorem rotationOrbit_card_le_pair_card
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v)) :
    Fintype.card P.RotationOrbit ≤ Nat.card P.Pair := by
  have hsum : 3 * Fintype.card P.RotationOrbit ≤ Fintype.card Dart := by
    calc
      _ = ∑ _v : P.RotationOrbit, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ v : P.RotationOrbit, Fintype.card (P.DartsAt v) :=
        Finset.sum_le_sum fun v _ => hdeg v
      _ = Fintype.card Dart := sum_card_dartsAt P
  have hhand := card_dart_eq_two_mul_pair_card P
  omega

end FiniteGraph
end
end GinibreProducts.Decorations
