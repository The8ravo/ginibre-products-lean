import GinibreProducts.Decorations.RetainedColorEnvelope
import GinibreProducts.Ribbon.EndpointColorChoices
import Mathlib.Logic.Equiv.Bool

/-! Color bounds for the allowed endpoint assignments of the retained kernel. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section
attribute [local instance] Classical.propDecidable

open Ribbon.EdgeSubdivisionColors

variable {Dart : Type} [Fintype Dart] [DecidableEq Dart]
    (P : Ribbon.VertexPresentation.Data Dart) [Fintype P.RotationOrbit]

local instance (v : P.RotationOrbit) : Fintype (P.DartsAt v) := Subtype.fintype _

/-- The full color/sign majorant also bounds the allowed endpoint states.
The transfer matrix uses true for an upward step, so the damping uses its
Boolean complement. -/
theorem sum_endpointAssignment_le_colorSum (K : ℕ) (marked : Dart → Bool)
    (weight : EndpointAssignment P K → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hweight : ∀ A, weight A ≤ C *
      retainedGraphSignEnvelope P K marked (fun d => !(A.state d).2)) :
    (∑ A : EndpointAssignment P K, weight A) ≤
      C * (∑ _ : P.RotationOrbit → Fin (K + 1), ∑ sign : Dart → Bool,
        retainedGraphSignEnvelope P K marked sign) := by
  classical
  let encode : EndpointAssignment P K ↪ (P.RotationOrbit → Fin (K + 1)) × (Dart → Bool) :=
    ⟨fun A => (A.colors, fun d => !(A.state d).2), by
      intro A B h
      have hcolors : A.colors = B.colors := congrArg Prod.fst h
      apply EndpointAssignment.ext hcolors
      funext d
      have hsign : (A.state d).2 = (B.state d).2 :=
        Bool.not_inj (congrFun (congrArg Prod.snd h) d)
      have hc : (A.state d).sourceColor = (B.state d).sourceColor :=
        (A.source_eq d).trans ((congrFun hcolors (P.dartVertex d)).trans (B.source_eq d).symm)
      refine Prod.ext ?_ hsign
      cases hdir : (A.state d).2 <;>
        simpa [EdgeState.sourceColor, ← hsign, hdir, Fin.ext_iff] using hc⟩
  calc
    _ ≤ ∑ A : EndpointAssignment P K, C * retainedGraphSignEnvelope P K marked (encode A).2 :=
      Finset.sum_le_sum fun A _ => hweight A
    _ ≤ ∑ b : (P.RotationOrbit → Fin (K + 1)) × (Dart → Bool),
        C * retainedGraphSignEnvelope P K marked b.2 := by
      simpa only [Finset.sum_map] using
        (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map encode) fun b =>
          mul_nonneg hC (retainedGraphSignEnvelope_nonneg P K marked b.2))
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [Finset.mul_sum]

theorem sum_endpointAssignment_le (K : ℕ) (marked : Dart → Bool)
    (hdeg : ∀ v : P.RotationOrbit, 2 ≤ Fintype.card (P.DartsAt v))
    (hmark : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 2 →
      ∃ d : P.DartsAt v, marked d.val = true)
    (weight : EndpointAssignment P K → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hweight : ∀ A, weight A ≤ C *
      retainedGraphSignEnvelope P K marked (fun d => !(A.state d).2)) :
    (∑ A : EndpointAssignment P K, weight A) ≤
      C * ((4 : ℝ) ^ Nat.card P.Pair *
        ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit)) :=
  (sum_endpointAssignment_le_colorSum P K marked weight hC hweight).trans
    (mul_le_mul_of_nonneg_left (summed_retainedGraphSignEnvelope_le P K marked hdeg hmark) hC)

end
end GinibreProducts.Decorations
