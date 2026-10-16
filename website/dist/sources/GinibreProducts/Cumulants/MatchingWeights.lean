import GinibreProducts.Cumulants.MatchingGluing
import Mathlib.Data.Fintype.BigOperators

/-!
# Multiplicative weights of actual matching components

One endpoint, selected by a fixed order on all ambient slots, represents each
matched pair. The same order is used on every subset of faces, so restriction
preserves representatives and the explicit edge product factors over blocks.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Cumulants.PairingComponents

open GinibreProducts.Probability

noncomputable section

variable {ι : Type*} {S : ι → Type*} {t : Finset ι}

/-- Forget that the face of a slot lies in the selected face set. -/
def totalSlot (x : FaceSlots S t) : Sigma S := ⟨x.1.1, x.2⟩

theorem totalSlot_injective : Function.Injective (totalSlot (S := S) (t := t)) := by
  rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ h
  cases h
  rfl

@[simp]
theorem totalSlot_blockEmbedding [DecidableEq ι] (P : Finpartition t)
    (B : P.parts) (x : FaceSlots S B.1) :
    totalSlot (blockEmbedding P B x) = totalSlot x := rfl

variable [∀ i, Fintype (S i)] [LinearOrder (Sigma S)]
    {R : Type*} [CommMonoid R]

/-- Exactly one edge-weight factor per pair, at its smaller ambient endpoint. -/
def matchingWeight (edgeWeight : Sigma S → Sigma S → R)
    (M : PerfectMatching (FaceSlots S t)) : R :=
  ∏ x : FaceSlots S t,
    if totalSlot x < totalSlot (M.partner x) then
      edgeWeight (totalSlot x) (totalSlot (M.partner x)) else 1

/-- Reindex the endpoint product by partition blocks. Since partners are glued
within a block and the ambient order is unchanged, the exact weight factors. -/
theorem matchingWeight_glueMatching [DecidableEq ι] (P : Finpartition t)
    (edgeWeight : Sigma S → Sigma S → R)
    (A : ∀ B : P.parts, PerfectMatching (FaceSlots S B.1)) :
    matchingWeight edgeWeight (glueMatching P A) =
      ∏ B : P.parts, matchingWeight edgeWeight (A B) := by
  classical
  unfold matchingWeight
  calc
    (∏ x : FaceSlots S t,
        if totalSlot x < totalSlot ((glueMatching P A).partner x) then
          edgeWeight (totalSlot x) (totalSlot ((glueMatching P A).partner x)) else 1) =
        ∏ z : Σ B : P.parts, FaceSlots S B.1,
          if totalSlot ((faceSlotsEquiv P).symm z) <
              totalSlot ((glueMatching P A).partner ((faceSlotsEquiv P).symm z)) then
            edgeWeight (totalSlot ((faceSlotsEquiv P).symm z))
              (totalSlot ((glueMatching P A).partner ((faceSlotsEquiv P).symm z))) else 1 := by
      exact (Fintype.prod_equiv (faceSlotsEquiv (S := S) P).symm _ _
        (fun _ => rfl)).symm
    _ = ∏ B : P.parts, ∏ x : FaceSlots S B.1,
        if totalSlot x < totalSlot ((A B).partner x) then
          edgeWeight (totalSlot x) (totalSlot ((A B).partner x)) else 1 := by
      rw [Fintype.prod_sigma]
      apply Fintype.prod_congr
      intro B
      apply Fintype.prod_congr
      intro x
      rw [faceSlotsEquiv_symm_apply, glueMatching_partner_blockEmbedding]
      rfl

/-- The explicit endpoint product agrees with the existing Wick matching
weight when the selected slots inherit their order from ambient slots. -/
theorem matchingWeight_eq_orderedMatchingWeight
    (covariance : Sigma S → Sigma S → ℂ)
    (M : PerfectMatching (FaceSlots S t)) :
    letI : LinearOrder (FaceSlots S t) := LinearOrder.lift' totalSlot totalSlot_injective
    matchingWeight covariance M =
      WickMatching.orderedMatchingWeight covariance totalSlot M := by
  rfl

end

end GinibreProducts.Cumulants.PairingComponents
