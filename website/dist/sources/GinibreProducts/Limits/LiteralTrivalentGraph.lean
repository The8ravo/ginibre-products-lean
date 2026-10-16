import GinibreProducts.Limits.LiteralSingularGraph
import GinibreProducts.Limits.WeightedErrors
import GinibreProducts.Decorations.LeadingGraphMass
import GinibreProducts.Main.TrivalentScaling

/-!
# Summing the genuine literal trivalent graph error

The sum is over the actual finite colors, first directions, and two end
records on every edge.  The leading graph mass is evaluated by its proved
weighted pushforward, before the matrix and factor scales cancel exactly.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section
attribute [local instance] Classical.propDecidable

open Estimates Decorations

variable {Dart Face : Type} [Fintype Dart] [Fintype Face] [DecidableEq Face]
  (P : Ribbon.VertexPresentation.Data Dart)
  [Fintype P.RotationOrbit] [Fintype P.Pair] [DecidableEq P.Pair]
  [Fintype (P.flagMap).Corner] (cornerOwner : P.Pair × Bool ≃ Dart)

local instance literalTrivalentDartsFintype (v : P.RotationOrbit) :
    Fintype (P.DartsAt v) := by classical exact Subtype.fintype _

def literalAllSingularGraphSector (K : ℕ) (d n : Face → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) : ℝ :=
  ∑ δ : MixedGraphDecoration P K (fun _ => false),
    literalSingularGraphSideSum d S
      (fun e => graphLiteralBlock P cornerOwner δ.1 δ.2.1 e (δ.2.2 e)) n

set_option maxHeartbeats 800000 in
/-- The actual color-summed singular graph has a common error measured
against the universal trivalent normalization.  No per-decoration threshold
or cardinality of the growing decoration set appears. -/
theorem literalAllSingularGraphSector_trivalent_error {N K h L M : ℕ}
    (hN : 0 < N) (hK : 0 < K) (hL : 0 < L) (hML : 2 * M ≤ L)
    (hE : Fintype.card P.Pair = 3 * h) (hV : Fintype.card P.RotationOrbit = 2 * h)
    (hcard : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 3)
    (hrot : ∀ z : Dart, P.rotation z ≠ z ∧ P.rotation (P.rotation z) ≠ z)
    (d n : Face → ℕ) (S : SideIncidence (Edge := P.Pair) d)
    {η : ℝ} (hCut : ((L + M : ℕ) : ℝ) ≤ 2 * η * edgeScale N K) :
    |(N : ℝ) ^ (-(h : ℝ)) * literalAllSingularGraphSector P cornerOwner K d n S -
      (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)) * normalizedGraphSideSum d S (edgeScale N K) n| ≤
      (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)) *
        (((1 + ((44 + 6 * (M : ℝ)) / (L : ℝ) +
            25932 * sideFiniteCoefficientConstant ^ 2 * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ))) ^
              Fintype.card P.Pair - 1) * normalizedGraphSideSum d S (edgeScale N K) n +
          (literalSingularCoefficientConstant ^ Fintype.card P.Pair + 1) *
            normalizedGraphBoundarySideSum d S (edgeScale N K) η n) := by
  classical
  let a : ℝ := edgeScale N K
  let α : ℝ := a ^ (-(Fintype.card P.Pair : ℝ) / 2)
  let β : ℝ := a ^ ((Fintype.card P.Pair : ℝ) / 2)
  let c : ℝ := bCoefficientPrefactor K ^ Fintype.card P.Pair
  let I : ℝ := normalizedGraphSideSum d S a n
  let ε : ℝ :=
    ((1 + ((44 + 6 * (M : ℝ)) / (L : ℝ) +
      25932 * sideFiniteCoefficientConstant ^ 2 * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ))) ^
        Fintype.card P.Pair - 1) * I +
      (literalSingularCoefficientConstant ^ Fintype.card P.Pair + 1) *
        normalizedGraphBoundarySideSum d S a η n
  let D := MixedGraphDecoration P K (fun _ => false)
  let edgeData : D → P.Pair → LiteralBlockEdgeData K := fun δ e =>
    graphLiteralBlock P cornerOwner δ.1 δ.2.1 e (δ.2.2 e)
  let W : D → ℝ := fun δ => literalSingularGraphMass (edgeData δ)
  let A : D → ℝ := fun δ => α * literalSingularGraphSideSum d S (edgeData δ) n
  have ha : 0 < a := edgeScale_pos hN hK
  have hInv : β * α = 1 := by
    dsimp [β, α]
    rw [← Real.rpow_add ha,
      show (Fintype.card P.Pair : ℝ) / 2 + -(Fintype.card P.Pair : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  have hWeightSum : (∑ δ : D, W δ) = leadingGraphMass P cornerOwner K := by
    unfold leadingGraphMass
    apply Finset.sum_congr
    · ext δ
      simp only [Finset.mem_univ]
    · intro δ _
      rfl
  have hMass : (N : ℝ) ^ (-(h : ℝ)) * β * c * (∑ δ : D, W δ) =
      (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)) := by
    rw [hWeightSum]
    rw [leadingGraphMass_trivalent P cornerOwner hK hcard hrot, hV]
    dsimp [β, c]
    rw [hE]
    push_cast
    simpa only [a] using trivalent_dimensional_cancellation_rpow hN hK h
  have hApprox (δ : D) : |A δ - c * W δ * I| ≤ ε * c * W δ := by
    have hEdge := literalSingularGraphSideSum_error d S hK hL hML (edgeData δ) n ha hCut
    have hLeft : A δ - c * W δ * I =
        a ^ (-(Fintype.card P.Pair : ℝ) / 2) *
            literalSingularGraphSideSum d S (edgeData δ) n -
          (literalSingularGraphMass (edgeData δ) * bCoefficientPrefactor K ^ Fintype.card P.Pair) *
            normalizedGraphSideSum d S a n := by
      dsimp [A, c, W, I, α]
      ring
    rw [hLeft]
    exact hEdge.trans_eq (by dsimp [c, W, I, ε]; ring)
  have hAggregate := abs_mul_sum_sub_of_mass_identity Finset.univ A W
    ((N : ℝ) ^ (-(h : ℝ)) * β) c I ε
    ((8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)))
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.rpow_nonneg ha.le _))
    hMass (fun δ _ => hApprox δ)
  have hA : β * (∑ δ : D, A δ) = literalAllSingularGraphSector P cornerOwner K d n S := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro δ _
    change β * (α * literalSingularGraphSideSum d S (edgeData δ) n) = _
    rw [← mul_assoc, hInv, one_mul]
  have hRewrite : ((N : ℝ) ^ (-(h : ℝ)) * β) * (∑ δ : D, A δ) =
      (N : ℝ) ^ (-(h : ℝ)) * literalAllSingularGraphSector P cornerOwner K d n S := by
    rw [mul_assoc, hA]
  rw [hRewrite] at hAggregate
  exact hAggregate.trans_eq (by dsimp [I, ε, a]; ring)

end
end GinibreProducts.Limits
