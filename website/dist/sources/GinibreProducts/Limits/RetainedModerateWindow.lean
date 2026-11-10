import GinibreProducts.Limits.RetainedModerateBound
import GinibreProducts.Estimates.ModerateBinomial

/-! Apply the scalar moderate bound to the marked-diagram moving window. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits

open Estimates

/-- Each face has its own marked half-power factor. Only singular strip
sides increase its remaining exponent. -/
theorem retainedFaceExponents_le {s E h : ℕ} (singularSides : Fin s → ℕ)
    (hsides : ∑ r, singularSides r ≤ 2 * E) (hE : E ≤ 3 * h + s) :
    (∑ r, ((singularSides r : ℝ) / 4 + 1 / 2)) ≤ 3 / 2 * (h : ℝ) + s := by
  have hsidesR : (∑ r, (singularSides r : ℝ)) ≤ 2 * (E : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hsides
  have hER : (E : ℝ) ≤ 3 * (h : ℝ) + s := by exact_mod_cast hE
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Normalize a mode after its color sum and its face convolution have been
estimated separately. The face constant depends only on the number of
actual sides and marks and is absorbed into a constant per edge. -/
theorem normalizedMode_le_of_faceEnvelope {N K s E h : ℕ} (hE : 0 < E)
    {A U : ℝ} (hA : 0 ≤ A) (B : Fin s → ℝ) (hB : ∀ r, 0 ≤ B r)
    (hU : U ≤ A ^ E * ((K : ℝ) + 1) ^ h * (44 : ℝ) ^ (2 * E + s) * ∏ r, B r) :
    (N : ℝ) ^ (-(h : ℤ)) * U ≤
      (A * (44 : ℝ) ^ (2 + s)) ^ E * (((K : ℝ) + 1) / (N : ℝ)) ^ h * ∏ r, B r := by
  have hcount : 2 * E + s ≤ (2 + s) * E := by
    rw [add_mul]
    exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left s hE) _
  have hfac : (44 : ℝ) ^ (2 * E + s) ≤ ((44 : ℝ) ^ (2 + s)) ^ E := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hcount
  have hprod : 0 ≤ ∏ r, B r := Finset.prod_nonneg (fun r _ => hB r)
  calc
    _ ≤ (N : ℝ) ^ (-(h : ℤ)) *
          (A ^ E * ((K : ℝ) + 1) ^ h * (44 : ℝ) ^ (2 * E + s) * ∏ r, B r) :=
      mul_le_mul_of_nonneg_left hU (zpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ (N : ℝ) ^ (-(h : ℤ)) *
          (A ^ E * ((K : ℝ) + 1) ^ h * ((44 : ℝ) ^ (2 + s)) ^ E * ∏ r, B r) := by
      gcongr
    _ = _ := by
      rw [zpow_neg, zpow_natCast, mul_pow, div_pow, div_eq_mul_inv]
      ring

/-- The mode sum on one retained diagram has one constant for all sizes,
dimensions, factors and powers in the given window. -/
theorem retainedModerateDiagram_of_windowEnvelope {s : ℕ} (hs : 0 < s)
    {ε M A : ℝ} (hε : 0 < ε) (hM : 0 < M) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N K E h : ℕ}, 0 < N → 0 < K → 0 < h → E ≤ 3 * h + s →
      ∀ (n : Fin s → ℕ), powerWindow N K ε M n → h ≤ 6 * ∑ r, n r →
      ∀ {J : Type} [Fintype J], Fintype.card J ≤ 2 ^ E →
      ∀ (c : J → Fin s → ℝ) (a : J → ℝ),
      (∀ j r, 0 < c j r) → (∀ j, ∑ r, c j r ≤ 3 / 2 * (h : ℝ) + s) →
      (∀ j, a j ≤ A ^ E * (((K : ℝ) + 1) / (N : ℝ)) ^ h *
        ∏ r, Ring.multichoose (c j r) (n r)) →
      (∑ j, a j) ≤ (C * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h := by
  let δ : ℝ := ε / ((s : ℝ) * M)
  let D : ℝ := 4 * ((s : ℝ) * M) ^ (3 / 2 : ℝ)
  let C₀ : ℝ := A ^ (3 + s) * D * max 1 (δ⁻¹ ^ s) * Real.exp (5 / 2 + s) *
    (7 : ℝ) ^ (3 / 2 + (s : ℝ))
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨(2 : ℝ) ^ (3 + s) * C₀, by positivity, ?_⟩
  intro N K E h hN hK hh hsize n hn hmoderate J _ hJ c a hc hsum ha
  let p : ℕ := ∑ r, n r
  let t : ℝ := (p : ℝ) / ((p : ℝ) + h)
  have hp : 0 < p := by change h ≤ 6 * p at hmoderate; omega
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t < 1 := (div_lt_one (add_pos hpR hhR)).2 (by linarith)
  obtain ⟨hlower, hratio⟩ := retainedModeratePerimeter hN hK hs hε hM n hn
  apply retainedModerateModes_le hh hsize hJ a hC₀
  intro j
  exact retainedModerateMode_le hh hmoderate hsize n rfl (c j)
    (fun r => Ring.multichoose (c j r) (n r)) hδ hA hD (by positivity)
    hlower (hc j) (hsum j) (fun r => multichoose_nonneg (hc j r).le (n r))
    (fun r => multichoose_le_eval (hc j r) ht ht₁ (hn r).1)
    hratio (ha j)

end GinibreProducts.Limits
