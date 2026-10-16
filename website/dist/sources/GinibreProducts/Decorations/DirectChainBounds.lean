import GinibreProducts.Decorations.DirectCodeMass
import GinibreProducts.Decorations.DirectCornerCounts
import GinibreProducts.Decorations.CriticalTreeBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Critical color sums of actual direct chains with fixed endpoint colors.
The finite code map is proved injective from reconstruction of every word;
the weights are the literal two-side corner products. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section
attribute [local instance] Classical.propDecidable
open Ribbon.ColorChain Ribbon.CornerFactors

/-- Actual positive-length direct words with prescribed endpoint colors
and the two first-step signs, both read outwards. -/
abbrev DirectChainData (K : ℕ) (x y : Fin (K + 1)) (a b : Bool) :=
  {q : DirectWords K // q.val.2 0 = x ∧
    q.val.2 (Fin.last q.val.1) = y ∧ q.HasEndSigns a b}

instance directChainDataFintype (K : ℕ) (x y : Fin (K + 1)) (a b : Bool) :
    Fintype (DirectChainData K x y a b) := Fintype.ofFinite _

/-- The actual turning code satisfies the endpoint restrictions forced
by each outward decreasing step. -/
def directChainCode {K : ℕ} {x y : Fin (K + 1)} {a b : Bool}
    (q : DirectChainData K x y a b) : CompatibleCode K x y a b :=
  ⟨q.val.turningCode, by
    constructor
    · intro ha
      subst a
      apply Fin.ext
      have hp := DirectTurningCode.firstPeak_eq_start_of_initial_down
        q.val.property.1 q.val.turningCode_realizes q.property.2.2.1
        (by simpa using q.property.2.2.2.1)
      exact hp.trans (by
        simpa only [Word.extend_zero] using congrArg Fin.val q.property.1)
    · intro hb
      subst b
      apply Fin.ext
      have hp := DirectTurningCode.lastPeak_eq_end_of_final_up
        q.val.property.1 q.val.turningCode_realizes q.property.2.2.1
        (by simpa using q.property.2.2.2.2)
      exact hp.trans (by
        simpa only [Word.extend_last] using congrArg Fin.val q.property.2.1)⟩

theorem directChainCode_injective {K : ℕ} {x y : Fin (K + 1)} {a b : Bool} :
    Function.Injective (directChainCode (K := K) (x := x) (y := y) (a := a) (b := b)) := by
  intro q r h
  apply Subtype.ext
  apply DirectWords.eq_of_turningCode_eq
  · exact q.property.1.trans r.property.1.symm
  · exact q.property.2.1.trans r.property.2.1.symm
  · exact congrArg Subtype.val h

/-- The upper turns counted in the finite code are actual interior turns
of the word, with separate occurrences retained. -/
theorem minimalUpperCount_le_actual {K : ℕ} {q : DirectWords K} {a b : Bool}
    (hs : q.HasEndSigns a b) :
    minimalUpperCount a b q.turningCode ≤ upperCount (directWordCorners q) := by
  cases hc : q.turningCode with
  | noLower p =>
      cases a <;> cases b
      · change 1 ≤ upperCount (directWordCorners q)
        exact (directWordCorners_upperCount_noLower_false_false hs hc).ge
      · simp only [minimalUpperCount, Bool.false_or, ↓reduceIte]
        exact Nat.zero_le _
      · simp only [minimalUpperCount, Bool.true_or, ↓reduceIte]
        exact Nat.zero_le _
      · simp only [minimalUpperCount, Bool.true_or, ↓reduceIte]
        exact Nat.zero_le _
  | oneLower p l r =>
      simpa only [minimalUpperCount] using
        (directWordCorners_upperCount_oneLower hs hc).ge

theorem directWordCriticalMass_nonneg {K : ℕ} (hK : 0 < K) (q : DirectWords K) :
    0 ≤ directWordCriticalMass q := by
  rw [directWordCriticalMass_eq_counts]
  exact mul_nonneg (pow_nonneg (rho_pos hK).le _) (pow_nonneg (tau_pos hK).le _)

/-- The critical tree factors are bounded uniformly because their actual
exposed-slot count is linear in the color range. -/
theorem directWordCriticalMass_le_code {K : ℕ} (hK : 0 < K)
    {q : DirectWords K} {a b : Bool} (hs : q.HasEndSigns a b) :
    directWordCriticalMass q ≤
      Real.exp 32 * rho K ^ (2 * minimalUpperCount a b q.turningCode) := by
  have hr0 : 0 ≤ rho K := (rho_pos hK).le
  have hr1 : rho K ≤ 1 := by
    apply (rho_le_color_inv hK).trans
    apply (div_le_one (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mpr
    exact le_add_of_nonneg_left (Nat.cast_nonneg K)
  have hu := minimalUpperCount_le_actual hs
  have hr := pow_le_pow_of_le_one hr0 hr1 (Nat.mul_le_mul_left 2 hu)
  have he := directWordCorners_exposedCount_le q
  have ht : tau K ^ (2 * exposedCount K (directWordCorners q)) ≤ Real.exp 32 := by
    have hexp : 2 * exposedCount K (directWordCorners q) ≤ 16 * (K + 1) := by omega
    simpa only [Nat.cast_ofNat, show (2 : ℝ) * 16 = 32 by norm_num] using
      tau_pow_le_exp_two_mul (C := 16) hK hexp
  rw [directWordCriticalMass_eq_counts]
  calc
    _ ≤ rho K ^ (2 * minimalUpperCount a b q.turningCode) * Real.exp 32 :=
      mul_le_mul hr ht (pow_nonneg (tau_pos hK).le _) (pow_nonneg hr0 _)
    _ = _ := mul_comm _ _

def directChainCriticalMass (K : ℕ) (x y : Fin (K + 1)) (a b : Bool) : ℝ :=
  ∑ q : DirectChainData K x y a b, directWordCriticalMass q.val

theorem directChainCriticalMass_nonneg {K : ℕ} (hK : 0 < K)
    (x y : Fin (K + 1)) (a b : Bool) :
    0 ≤ directChainCriticalMass K x y a b :=
  Finset.sum_nonneg fun q _ => directWordCriticalMass_nonneg hK q.val

/-- Actual direct chains inject into the enumerated compatible turning
codes, so their literal critical weights satisfy the same color powers. -/
theorem directChainCriticalMass_le_codeMass {K : ℕ} (hK : 0 < K)
    (x y : Fin (K + 1)) (a b : Bool) :
    directChainCriticalMass K x y a b ≤
      Real.exp 32 * directCodeMass K x y a b := by
  let f : CompatibleCode K x y a b → ℝ :=
    fun code => rho K ^ (2 * minimalUpperCount a b code.val)
  have hsum :
      (∑ q : DirectChainData K x y a b, f (directChainCode q)) ≤
        ∑ code : CompatibleCode K x y a b, f code := by
    calc
      _ = ∑ code ∈ Finset.univ.image directChainCode, f code := by
        symm
        apply Finset.sum_image
        intro q _ r _ h
        exact directChainCode_injective h
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg
        (fun code => pow_nonneg (rho_pos hK).le _)
  calc
    directChainCriticalMass K x y a b ≤
        ∑ q : DirectChainData K x y a b, Real.exp 32 * f (directChainCode q) := by
      apply Finset.sum_le_sum
      intro q _
      exact directWordCriticalMass_le_code hK q.property.2.2
    _ = Real.exp 32 * ∑ q : DirectChainData K x y a b, f (directChainCode q) := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp 32 * ∑ code : CompatibleCode K x y a b, f code :=
      mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = Real.exp 32 * directCodeMass K x y a b := rfl

/-- The four direct-chain color powers are derived from the actual words:
two outward minuses cost K+1, mixed signs cost one, and two pluses cost
the inverse of K+1, with one absolute multiplicative constant. -/
theorem directChainCriticalMass_bound {K : ℕ} (hK : 0 < K)
    (x y : Fin (K + 1)) (a b : Bool) :
    directChainCriticalMass K x y a b ≤ Real.exp 32 * directCodeBound K a b := by
  exact (directChainCriticalMass_le_codeMass hK x y a b).trans
    (mul_le_mul_of_nonneg_left (directCodeMass_bound hK x y a b) (Real.exp_pos _).le)

end
end GinibreProducts.Decorations
