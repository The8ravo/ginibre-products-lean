import GinibreProducts.Estimates.SingularFaceBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a fixed positive number of singular sides, the uniform marked-face
bound gives the power envelope required for the fixed-graph boundary
estimate.  This theorem is deliberately existential in its constant, since
the moving-graph tail uses the sharper explicit uniform bound instead. -/

set_option autoImplicit false

namespace GinibreProducts
noncomputable section

private lemma singularFaceConvolution_at_zero (singular : ℕ) :
    singularFaceConvolution singular 0 = 1 := by
  induction singular with
  | zero => simp
  | succ singular ih =>
    simp [singularFaceConvolution_succ, ih, singularSideWeight]

private lemma faceGrowthTarget_le_fixed_power (singular n : ℕ) :
    let c : ℝ := (singular : ℝ) / 4
    faceGrowthTarget singular n ≤
      Real.sqrt (c + 1) * (Real.exp 1) ^ c *
        (((n : ℝ) + 1) ^ c) := by
  dsimp only
  let c : ℝ := (singular : ℝ) / 4
  let a : ℝ := c + 1
  let x : ℝ := n
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : 1 ≤ a := by dsimp [a]; linarith
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hfrac : x / a ≤ x := by
    apply (div_le_iff₀ ha).2
    have h := mul_le_mul_of_nonneg_left ha1 hx
    simpa only [mul_one] using h
  have hbase : Real.exp 1 * (1 + x / a) ≤
      Real.exp 1 * (x + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg 1)
  have hpow : (Real.exp 1 * (1 + x / a)) ^ c ≤
      (Real.exp 1 * (x + 1)) ^ c :=
    Real.rpow_le_rpow (by positivity) hbase hc
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg a)
  change faceGrowthTarget singular n ≤
    Real.sqrt a * (Real.exp 1) ^ c * (x + 1) ^ c
  calc
    faceGrowthTarget singular n =
        Real.sqrt a * (Real.exp 1 * (1 + x / a)) ^ c := by
          rfl
    _ ≤ Real.sqrt a * (Real.exp 1 * (x + 1)) ^ c := hmul
    _ = Real.sqrt a * (Real.exp 1) ^ c * (x + 1) ^ c := by
      rw [Real.mul_rpow (Real.exp_nonneg 1) (by positivity : 0 ≤ x + 1)]
      ring

/-- Fixed positive singular-side count: a true uniform-in-length power bound.
The constant may depend on `singular`, as required for one fixed graph. -/
theorem singularFaceConvolution_fixed_bound (singular : ℕ)
    (hs : 1 ≤ singular) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      singularFaceConvolution singular n ≤
        C * fractionalWeight ((singular : ℝ) / 4 - 1) n := by
  let c : ℝ := (singular : ℝ) / 4
  let a : ℝ := c + 1
  let B : ℝ := (1024 : ℝ) ^ singular * Real.sqrt a * (Real.exp 1) ^ c
  let C : ℝ := 1 + 2 * B
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ha : 0 < a := by dsimp [a]; linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro n
  change singularFaceConvolution singular n ≤
    C * (((n : ℝ) + 1) ^ (c - 1))
  by_cases hn : n = 0
  · subst n
    rw [singularFaceConvolution_at_zero]
    have hC1 : 1 ≤ C := by dsimp [C]; linarith
    simpa using hC1
  · have hnNat : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnR : (0 : ℝ) < (n : ℝ) := by
      have hnPos : 0 < n := hnNat
      exact_mod_cast hnPos
    have htwo : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnNat
      linarith
    have hbase : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hweight : 0 ≤ (((n : ℝ) + 1) ^ (c - 1)) :=
      Real.rpow_nonneg hbase.le _
    have hpower : (((n : ℝ) + 1) ^ c) =
        ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ (c - 1)) := by
      rw [Real.rpow_sub_one hbase.ne' c]
      field_simp [hbase.ne']
      <;> ring
    have hmarked := nat_mul_mixedFaceConvolution_le singular 0 n
    simp only [mixedFaceConvolution_zero_regular, Nat.add_zero] at hmarked
    have hface := faceGrowthTarget_le_fixed_power singular n
    change faceGrowthTarget singular n ≤
      Real.sqrt a * (Real.exp 1) ^ c * (((n : ℝ) + 1) ^ c) at hface
    have hmarked' : (n : ℝ) * singularFaceConvolution singular n ≤
        B * (((n : ℝ) + 1) ^ c) := by
      calc
        _ ≤ (1024 : ℝ) ^ singular * faceGrowthTarget singular n := hmarked
        _ ≤ (1024 : ℝ) ^ singular *
            (Real.sqrt a * (Real.exp 1) ^ c * (((n : ℝ) + 1) ^ c)) :=
          mul_le_mul_of_nonneg_left hface (by positivity)
        _ = B * (((n : ℝ) + 1) ^ c) := by dsimp [B]; ring
    have hscale : B * (((n : ℝ) + 1) ^ c) ≤
        (n : ℝ) * (2 * B * (((n : ℝ) + 1) ^ (c - 1))) := by
      rw [hpower]
      have h := mul_le_mul_of_nonneg_right htwo (mul_nonneg hB hweight)
      calc
        B * (((n : ℝ) + 1) * (((n : ℝ) + 1) ^ (c - 1))) =
            ((n : ℝ) + 1) * (B * (((n : ℝ) + 1) ^ (c - 1))) := by ring
        _ ≤ (2 * (n : ℝ)) * (B * (((n : ℝ) + 1) ^ (c - 1))) := h
        _ = (n : ℝ) * (2 * B * (((n : ℝ) + 1) ^ (c - 1))) := by ring
    have hraw : singularFaceConvolution singular n ≤
        2 * B * (((n : ℝ) + 1) ^ (c - 1)) :=
      le_of_mul_le_mul_left (hmarked'.trans hscale) hnR
    calc
      singularFaceConvolution singular n ≤
          2 * B * (((n : ℝ) + 1) ^ (c - 1)) := hraw
      _ ≤ C * (((n : ℝ) + 1) ^ (c - 1)) :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hweight

end
end GinibreProducts
