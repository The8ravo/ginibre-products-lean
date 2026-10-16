import GinibreProducts.Limits.LiteralSingularEdge
import GinibreProducts.Estimates.GraphLatticeBoundary

/-!
# Uniform weighted errors for the actual literal singular graph product

Every edge factor contains its two actual prefixes, their assigned retained
corners, and the genuine singular chain term.  The error is measured against
the product of those literal critical masses, before summing decorations.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section
attribute [local instance] Classical.propDecidable

open Estimates Decorations

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

def literalSingularGraphMass {K : ℕ} (D : Edge → LiteralBlockEdgeData K) : ℝ :=
  ∏ e, (D e).multiplierAmplitude

def literalSingularGraphSideSum (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {K : ℕ} (D : Edge → LiteralBlockEdgeData K) (n : Face → ℕ) : ℝ :=
  ∑ m : LiteralSideCounts d n,
    (∏ f, (m.val ⟨f, none⟩ : ℝ)) *
      ∏ e, bivariateWeightedTerm (rho K)
        ((D e).multiplierSeries * bivariateFussPsi K)
        (m.val (S.sides (e, false)), m.val (S.sides (e, true)))

omit [DecidableEq Edge] in
/-- The full literal finite graph has one common relative error modulus
after its exact leading amplitude has been factored out.  The threshold and
the modulus contain no decoration or factor-count parameter. -/
theorem literalSingularGraphSideSum_error (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {K L M : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hML : 2 * M ≤ L)
    (D : Edge → LiteralBlockEdgeData K) (n : Face → ℕ)
    {a η : ℝ} (ha : 0 < a) (hCut : ((L + M : ℕ) : ℝ) ≤ 2 * η * a) :
    |a ^ (-(Fintype.card Edge : ℝ) / 2) * literalSingularGraphSideSum d S D n -
      (literalSingularGraphMass D * bCoefficientPrefactor K ^ Fintype.card Edge) *
        normalizedGraphSideSum d S a n| ≤
    (literalSingularGraphMass D * bCoefficientPrefactor K ^ Fintype.card Edge) *
      (((1 + ((44 + 6 * (M : ℝ)) / (L : ℝ) +
          25932 * sideFiniteCoefficientConstant ^ 2 * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ))) ^
            Fintype.card Edge - 1) * normalizedGraphSideSum d S a n +
        (literalSingularCoefficientConstant ^ Fintype.card Edge + 1) *
          normalizedGraphBoundarySideSum d S a η n) := by
  classical
  let ε : ℝ := (44 + 6 * (M : ℝ)) / (L : ℝ) +
    25932 * sideFiniteCoefficientConstant ^ 2 * ((M : ℝ) + 1) ^ (-1 / 2 : ℝ)
  let δ : ℝ := (1 + ε) ^ Fintype.card Edge - 1
  let C : ℝ := literalSingularCoefficientConstant ^ Fintype.card Edge + 1
  let B : ℝ := literalSingularGraphMass D * bCoefficientPrefactor K ^ Fintype.card Edge
  let α : ℝ := a ^ (-(Fintype.card Edge : ℝ) / 2)
  let mark : LiteralSideCounts d n → ℝ := fun m => ∏ f, (m.val ⟨f, none⟩ : ℝ)
  let count : LiteralSideCounts d n → Edge → ℕ := fun m e =>
    m.val (S.sides (e, false)) + m.val (S.sides (e, true))
  let P : LiteralSideCounts d n → ℝ := fun m =>
    ∏ e, bivariateWeightedTerm (rho K) ((D e).multiplierSeries * bivariateFussPsi K)
      (m.val (S.sides (e, false)), m.val (S.sides (e, true)))
  let W : LiteralSideCounts d n → ℝ := fun m => ∏ e, sideWeight (count m e)
  let bad : LiteralSideCounts d n → Prop := fun m =>
    ∃ σ : FaceSide d, (m.val σ : ℝ) / a ≤ 2 * η
  have hMass (e : Edge) : 0 ≤ (D e).multiplierAmplitude := (D e).multiplierAmplitude_nonneg hK
  have hB : 0 ≤ B := mul_nonneg (Finset.prod_nonneg (fun e _ => hMass e))
    (pow_nonneg (bCoefficientPrefactor_pos hK).le _)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hδ : 0 ≤ δ := by
    have h : 1 ≤ (1 + ε) ^ Fintype.card Edge := one_le_pow₀ (by linarith)
    dsimp [δ]
    linarith
  have hMark (m : LiteralSideCounts d n) : 0 ≤ mark m :=
    Finset.prod_nonneg (fun f _ => Nat.cast_nonneg _)
  have hW (m : LiteralSideCounts d n) : 0 ≤ W m :=
    Finset.prod_nonneg (fun e _ => sideWeight_nonneg _)
  have hFactor (m : LiteralSideCounts d n) (e : Edge) :
      0 ≤ bivariateWeightedTerm (rho K) ((D e).multiplierSeries * bivariateFussPsi K)
        (m.val (S.sides (e, false)), m.val (S.sides (e, true))) := by
    rw [Decorations.bivariateWeightedTerm_mul_range]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg ((D e).multiplierSeries_weightedTerm_nonneg hK i j)
      (normalizedPsiCoefficient_nonneg hK _ _)
  have hP (m : LiteralSideCounts d n) : 0 ≤ P m := Finset.prod_nonneg (fun e _ => hFactor m e)
  have hLeading (m : LiteralSideCounts d n) :
      (∏ e, (D e).multiplierAmplitude * bCoefficientPrefactor K * sideWeight (count m e)) = B * W m := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      B, literalSingularGraphMass, W]
  have hUpper (m : LiteralSideCounts d n) :
      P m ≤ literalSingularCoefficientConstant ^ Fintype.card Edge * B * W m := by
    calc
      _ ≤ ∏ e, literalSingularCoefficientConstant * (D e).multiplierAmplitude *
          bCoefficientPrefactor K * sideWeight (count m e) := by
        apply Finset.prod_le_prod (fun e _ => hFactor m e)
        intro e _
        exact literal_singular_edge_coefficient_bound hK (D e) _ _
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          B, literalSingularGraphMass, W]
        ring
  have hPoint (m : LiteralSideCounts d n) :
      |P m - B * W m| ≤ B * (δ * W m + C * (if bad m then W m else 0)) := by
    by_cases hm : bad m
    · rw [if_pos hm]
      have hAbs : |P m - B * W m| ≤ C * B * W m := by
        calc
          _ ≤ |P m| + |B * W m| := by
            simpa only [sub_zero, zero_sub, abs_neg] using
              (abs_sub_le (P m) 0 (B * W m))
          _ = P m + B * W m := by
            rw [abs_of_nonneg (hP m), abs_of_nonneg (mul_nonneg hB (hW m))]
          _ ≤ literalSingularCoefficientConstant ^ Fintype.card Edge * B * W m + B * W m :=
            add_le_add (hUpper m) le_rfl
          _ = _ := by dsimp [C]; ring
      nlinarith [mul_nonneg hB (mul_nonneg hδ (hW m))]
    · rw [if_neg hm, mul_zero, add_zero]
      have hSide (σ : FaceSide d) : L + M ≤ m.val σ := by
        have h := lt_of_not_ge (fun hσ => hm ⟨σ, hσ⟩)
        have hReal : ((L + M : ℕ) : ℝ) < (m.val σ : ℝ) :=
          hCut.trans_lt ((lt_div_iff₀ ha).mp h)
        exact_mod_cast hReal.le
      have hLocal (e : Edge) :
          |bivariateWeightedTerm (rho K) ((D e).multiplierSeries * bivariateFussPsi K)
            (m.val (S.sides (e, false)), m.val (S.sides (e, true))) -
              (D e).multiplierAmplitude * bCoefficientPrefactor K * sideWeight (count m e)| ≤
          ε * ((D e).multiplierAmplitude * bCoefficientPrefactor K * sideWeight (count m e)) := by
        have h := literal_singular_edge_coefficient_error hK hL hML
          (hSide (S.sides (e, false))) (hSide (S.sides (e, true))) (D e)
        exact h.trans_eq (by dsimp [ε]; ring)
      have h := abs_prod_sub_prod_le_relative Finset.univ
        (fun e => bivariateWeightedTerm (rho K) ((D e).multiplierSeries * bivariateFussPsi K)
          (m.val (S.sides (e, false)), m.val (S.sides (e, true))))
        (fun e => (D e).multiplierAmplitude * bCoefficientPrefactor K * sideWeight (count m e))
        hε (fun e _ => hFactor m e)
        (fun e _ => mul_nonneg (mul_nonneg (hMass e) (bCoefficientPrefactor_pos hK).le) (sideWeight_nonneg _))
        (fun e _ => hLocal e)
      rw [hLeading m, Finset.card_univ] at h
      exact h.trans_eq (by dsimp [δ]; ring)
  have hWeighted (m : LiteralSideCounts d n) :
      |mark m * P m - B * (mark m * W m)| ≤
        B * (δ * (mark m * W m) + C * (if bad m then mark m * W m else 0)) := by
    have h := mul_le_mul_of_nonneg_left (hPoint m) (hMark m)
    have hEq : mark m * P m - B * (mark m * W m) = mark m * (P m - B * W m) := by ring
    rw [hEq, abs_mul, abs_of_nonneg (hMark m)]
    exact h.trans_eq (by split_ifs <;> ring)
  have hSum : |(∑ m, mark m * P m) - B * (∑ m, mark m * W m)| ≤
      B * (δ * (∑ m, mark m * W m) + C * (∑ m, if bad m then mark m * W m else 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ m, |mark m * P m - B * (mark m * W m)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m, B * (δ * (mark m * W m) + C * (if bad m then mark m * W m else 0)) :=
        Finset.sum_le_sum (fun m _ => hWeighted m)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hScaled := mul_le_mul_of_nonneg_left hSum (Real.rpow_nonneg ha.le (-(Fintype.card Edge : ℝ) / 2))
  have hAbs : |α * (∑ m, mark m * P m) - B * (α * (∑ m, mark m * W m))| =
      α * |(∑ m, mark m * P m) - B * (∑ m, mark m * W m)| := by
    calc
      _ = |α * ((∑ m, mark m * P m) - B * (∑ m, mark m * W m))| := by congr 1; ring
      _ = _ := by rw [abs_mul, abs_of_nonneg (show 0 ≤ α from Real.rpow_nonneg ha.le _)]
  rw [← hAbs] at hScaled
  change |α * (∑ m, mark m * P m) - B * (α * (∑ m, mark m * W m))| ≤
    B * (δ * (α * (∑ m, mark m * W m)) +
      C * (α * (∑ m, if bad m then mark m * W m else 0)))
  exact hScaled.trans_eq (by ring)

end
end GinibreProducts.Limits
