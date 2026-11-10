import GinibreProducts.Model.ScaleComparison
import GinibreProducts.Tails.ModerateTail
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-! Scalar estimates for the retained-diagram sum in the moderate range. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits

noncomputable section

private theorem cutoff_pow_le {p h : ℕ} (hp : 0 < p) (hh : 0 < h) :
    ((((p : ℝ) / ((p : ℝ) + h)) ^ p)⁻¹) ≤ Real.exp (h : ℝ) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have hinv : ((p : ℝ) / ((p : ℝ) + h))⁻¹ = 1 + (h : ℝ) / p := by
    field_simp [hpR.ne', (add_pos hpR hhR).ne']
  have hx : 0 < 1 + (h : ℝ) / p := by positivity
  rw [← inv_pow, hinv, ← Real.rpow_natCast, Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (1 + (h : ℝ) / p - 1) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hx) hpR.le
    _ = _ := by field_simp [hpR.ne']; exact add_sub_cancel_left _ _

private theorem moderate_face_product {s p h : ℕ} (hp : 0 < p) (hh : 0 < h)
    (hmoderate : h ≤ 6 * p)
    (n : Fin s → ℕ) (hn : (∑ r, n r) = p) (c B : Fin s → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hnlower : ∀ r, δ * (p : ℝ) ≤ n r)
    (hc : ∀ r, 0 < c r) (hcsum : ∑ r, c r ≤ 3 / 2 * (h : ℝ) + s)
    (hB : ∀ r, 0 ≤ B r)
    (hcoeff : ∀ r, B r ≤ c r / (n r : ℝ) *
      ((((p : ℝ) / ((p : ℝ) + h)) ^ n r)⁻¹) *
      (1 - (p : ℝ) / ((p : ℝ) + h)) ^ (-c r)) :
    (∏ r, B r) ≤ (((δ * (p : ℝ))⁻¹) ^ s * Real.exp (5 / 2 * (h : ℝ) + s)) *
      (7 * (p : ℝ) / h) ^ (3 / 2 * (h : ℝ) + s) := by
  let t : ℝ := (p : ℝ) / ((p : ℝ) + h)
  let q : ℝ := 3 / 2 * (h : ℝ) + s
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have hcut : (h : ℝ) ≤ 6 * p := by exact_mod_cast hmoderate
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hrest : 0 < 1 - t := sub_pos.mpr ht₁
  have hrestInv : (1 - t)⁻¹ = 1 + (p : ℝ) / h := by
    dsimp [t]
    rw [one_sub_div (add_pos hpR hhR).ne', add_sub_cancel_left, inv_div, add_div,
      div_self hhR.ne']
    ring
  have hbase : (1 - t)⁻¹ ≤ 7 * (p : ℝ) / h := by
    rw [hrestInv]
    apply (le_div_iff₀ hhR).2
    rw [add_mul, one_mul, div_mul_cancel₀ _ hhR.ne']
    linarith
  have hbaseOne : 1 ≤ 7 * (p : ℝ) / h :=
    (le_div_iff₀ hhR).2 (by linarith)
  have hcutExp : (t ^ p)⁻¹ ≤ Real.exp (h : ℝ) := cutoff_pow_le hp hh
  have hdeg : 0 ≤ ∑ r, c r := Finset.sum_nonneg (fun r _ => (hc r).le)
  have hdegree : (1 - t)⁻¹ ^ (∑ r, c r) ≤ (7 * (p : ℝ) / h) ^ q :=
    (Real.rpow_le_rpow (by positivity) hbase hdeg).trans
      (Real.rpow_le_rpow_of_exponent_le hbaseOne hcsum)
  have hlocal (r : Fin s) : c r / (n r : ℝ) ≤ (δ * (p : ℝ))⁻¹ * Real.exp (c r) := by
    have hInv : (n r : ℝ)⁻¹ ≤ (δ * (p : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (hnlower r)
    have hExp : c r ≤ Real.exp (c r) := by
      linarith [Real.add_one_le_exp (c r)]
    rw [div_eq_mul_inv, mul_comm ((δ * (p : ℝ))⁻¹)]
    exact mul_le_mul hExp hInv (by positivity) (Real.exp_nonneg _)
  calc
    (∏ r, B r) ≤ ∏ r, ((δ * (p : ℝ))⁻¹ * Real.exp (c r)) *
        (t ^ n r)⁻¹ * (1 - t)⁻¹ ^ c r := by
      apply Finset.prod_le_prod (fun r _ => hB r)
      intro r _
      rw [← Real.rpow_neg_eq_inv_rpow]
      exact (hcoeff r).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hlocal r) (by positivity))
        (Real.rpow_nonneg hrest.le _)
    _ = ((δ * (p : ℝ))⁻¹ ^ s * Real.exp (∑ r, c r)) *
        (t ^ p)⁻¹ * ((1 - t)⁻¹ ^ (∑ r, c r)) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
        ← Real.rpow_sum_of_pos (inv_pos.mpr hrest)]
      rw [Finset.prod_pow_eq_pow_sum, hn, ← mul_pow, inv_pow]
    _ ≤ (((δ * (p : ℝ))⁻¹ ^ s * Real.exp q) * Real.exp (h : ℝ)) *
        (7 * (p : ℝ) / h) ^ q := by
      gcongr
    _ = _ := by
      have hexp : Real.exp q * Real.exp (h : ℝ) =
          Real.exp (5 / 2 * (h : ℝ) + s) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [q]
        ring
      rw [mul_assoc ((δ * (p : ℝ))⁻¹ ^ s), hexp]

/-- A single regular/singular mode has the manuscript's bound once each face
coefficient is dominated by its generalized binomial generating function. -/
theorem retainedModerateMode_le {s E h p : ℕ} (hh : 0 < h) (hmoderate : h ≤ 6 * p)
    (hsize : E ≤ 3 * h + s)
    (n : Fin s → ℕ) (hn : (∑ r, n r) = p) (c B : Fin s → ℝ)
    {δ A D R W : ℝ} (hδ : 0 < δ) (hA : 1 ≤ A) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hnlower : ∀ r, δ * (p : ℝ) ≤ n r)
    (hc : ∀ r, 0 < c r) (hcsum : ∑ r, c r ≤ 3 / 2 * (h : ℝ) + s)
    (hB : ∀ r, 0 ≤ B r)
    (hcoeff : ∀ r, B r ≤ c r / (n r : ℝ) *
      ((((p : ℝ) / ((p : ℝ) + h)) ^ n r)⁻¹) *
      (1 - (p : ℝ) / ((p : ℝ) + h)) ^ (-c r))
    (hscale : R ≤ D * (p : ℝ) ^ (-3 / 2 : ℝ))
    (hW : W ≤ A ^ E * R ^ h * ∏ r, B r) :
    W ≤ ((A ^ (3 + s) * D * max 1 (δ⁻¹ ^ s) * Real.exp (5 / 2 + s) *
      (7 : ℝ) ^ (3 / 2 + (s : ℝ))) * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h := by
  have hp : 0 < p := by omega
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have hOne : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hδPow : δ⁻¹ ^ s ≤ (max 1 (δ⁻¹ ^ s)) ^ h := by
    calc
      _ ≤ max 1 (δ⁻¹ ^ s) := le_max_right _ _
      _ = (max 1 (δ⁻¹ ^ s)) ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) hh
  have hE : E ≤ (3 + s) * h := by
    rw [add_mul]
    have hs : s ≤ s * h := by
      simpa using Nat.mul_le_mul_left s (show 1 ≤ h from hh)
    omega
  have hApow := pow_le_pow_right₀ hA hE
  have hProd := moderate_face_product hp hh hmoderate n hn c B hδ hnlower hc hcsum hB hcoeff
  let q : ℝ := 3 / 2 * (h : ℝ) + s
  let e : ℝ := 5 / 2 * (h : ℝ) + s
  have hEpow : Real.exp e ≤ Real.exp (5 / 2 + s) ^ h := by
    rw [← Real.rpow_natCast, ← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    dsimp [e]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (sub_nonneg.mpr hOne)]
  have hSeven : (7 : ℝ) ^ q ≤ ((7 : ℝ) ^ (3 / 2 + (s : ℝ))) ^ h := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp [q]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (sub_nonneg.mpr hOne)]
  have hHPow : (h : ℝ) ^ (-q) ≤ ((h : ℝ) ^ (-3 / 2 : ℝ)) ^ h := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hhR.le]
    apply Real.rpow_le_rpow_of_exponent_le hOne
    dsimp [q]
    linarith [Nat.cast_nonneg (α := ℝ) s]
  have hPPow : ((p : ℝ) ^ (-3 / 2 : ℝ)) ^ h * (p : ℝ)⁻¹ ^ s *
      (p : ℝ) ^ q = 1 := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ (-3 / 2 : ℝ)) h, ← Real.rpow_mul hpR.le,
      ← Real.rpow_natCast ((p : ℝ)⁻¹) s, ← Real.rpow_neg_eq_inv_rpow,
      ← Real.rpow_add hpR, ← Real.rpow_add hpR]
    convert Real.rpow_zero (p : ℝ) using 2
    dsimp [q]
    ring
  calc
    W ≤ A ^ E * (D * (p : ℝ) ^ (-3 / 2 : ℝ)) ^ h *
        (((δ * (p : ℝ))⁻¹ ^ s * Real.exp e) * (7 * (p : ℝ) / h) ^ q) := by
      apply hW.trans
      gcongr
      exact Finset.prod_nonneg (fun r _ => hB r)
    _ = A ^ E * D ^ h * δ⁻¹ ^ s * Real.exp e * (7 : ℝ) ^ q * (h : ℝ) ^ (-q) := by
      rw [Real.div_rpow (by positivity) hhR.le, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 7)
        hpR.le, div_eq_mul_inv ((7 : ℝ) ^ q * (p : ℝ) ^ q) ((h : ℝ) ^ q),
        ← Real.rpow_neg hhR.le, mul_inv, mul_pow, mul_pow]
      calc
        _ = (A ^ E * D ^ h * δ⁻¹ ^ s * Real.exp e * (7 : ℝ) ^ q * (h : ℝ) ^ (-q)) *
            (((p : ℝ) ^ (-3 / 2 : ℝ)) ^ h * (p : ℝ)⁻¹ ^ s * (p : ℝ) ^ q) := by ring
        _ = _ := by rw [hPPow, mul_one]
    _ ≤ (A ^ (3 + s)) ^ h * D ^ h * (max 1 (δ⁻¹ ^ s)) ^ h *
        Real.exp (5 / 2 + s) ^ h * ((7 : ℝ) ^ (3 / 2 + (s : ℝ))) ^ h *
        ((h : ℝ) ^ (-3 / 2 : ℝ)) ^ h := by
      rw [← pow_mul]
      gcongr
    _ = _ := by simp only [mul_pow]

/-- The moving window gives common perimeter constants for the cutoff
argument, uniformly in the dimension and factor count. -/
theorem retainedModeratePerimeter {N K s : ℕ} (hN : 0 < N) (hK : 0 < K)
    (hs : 0 < s) {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (n : Fin s → ℕ) (hn : powerWindow N K ε M n) :
    let p : ℕ := ∑ r, n r
    (∀ r, (ε / ((s : ℝ) * M)) * (p : ℝ) ≤ (n r : ℝ)) ∧
      (((K : ℝ) + 1) / (N : ℝ)) ≤
        (4 * ((s : ℝ) * M) ^ (3 / 2 : ℝ)) * (p : ℝ) ^ (-3 / 2 : ℝ) := by
  dsimp only
  let p : ℕ := ∑ r, n r
  let b : ℝ := (s : ℝ) * M
  have hb : 0 < b := mul_pos (by exact_mod_cast hs) hM
  have ha := edgeScale_pos hN hK
  have hp : 0 < p := by
    let r : Fin s := ⟨0, hs⟩
    exact (hn r).1.trans_le (Finset.single_le_sum (fun r _ => Nat.zero_le (n r))
      (Finset.mem_univ r))
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hupper : (p : ℝ) ≤ b * edgeScale N K := by
    dsimp [p, b]
    rw [Nat.cast_sum, mul_assoc]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_le_sum (s := Finset.univ) (fun r _ => (div_le_iff₀ ha).mp (hn r).2.2)
  constructor
  · intro r
    have h1 : (p : ℝ) / b ≤ edgeScale N K :=
      (div_le_iff₀ hb).mpr (by simpa only [mul_comm] using hupper)
    calc
      _ = ε * ((p : ℝ) / b) := by dsimp [p, b]; ring
      _ ≤ ε * edgeScale N K := mul_le_mul_of_nonneg_left h1 hε.le
      _ ≤ _ := (le_div_iff₀ ha).mp (hn r).2.1
  · calc
      _ ≤ 4 * edgeScale N K ^ (-3 / 2 : ℝ) := (factorRatio_edgeScale_bounds hN hK).2
      _ ≤ 4 * ((p : ℝ) / b) ^ (-3 / 2 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
        exact (div_le_iff₀ hb).mpr (by simpa only [mul_comm] using hupper)
      _ = _ := by
        rw [Real.div_rpow hpR.le hb.le, div_eq_mul_inv, ← Real.rpow_neg hb.le, neg_div,
          neg_neg]
        ring

/-- Summing a graph-uniform bound over all choices of regular edges changes
only the base of its exponential constant. -/
theorem retainedModerateModes_le {J : Type*} [Fintype J] {s E h : ℕ}
    (hh : 0 < h) (hsize : E ≤ 3 * h + s)
    (hcard : Fintype.card J ≤ 2 ^ E) (a : J → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ j, a j ≤ (C * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h) :
    (∑ j, a j) ≤ (((2 : ℝ) ^ (3 + s) * C) * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h := by
  have hE : E ≤ (3 + s) * h := by
    rw [add_mul]
    have hs : s ≤ s * h := by
      simpa using Nat.mul_le_mul_left s (show 1 ≤ h from hh)
    omega
  have hcardR : (Fintype.card J : ℝ) ≤ (2 : ℝ) ^ E := by exact_mod_cast hcard
  calc
    _ ≤ (Fintype.card J : ℝ) * (C * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun j _ => ha j)
    _ ≤ (2 : ℝ) ^ ((3 + s) * h) * (C * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h :=
      mul_le_mul_of_nonneg_right
        (hcardR.trans (pow_le_pow_right₀ (by norm_num) hE)) (by positivity)
    _ = _ := by rw [pow_mul, ← mul_pow, ← mul_assoc]

/-- The retained-map cardinality bound and per-map estimate give the
numerical summable majorant on the actual positive-defect sum. -/
theorem retainedModerateDiagramSum_le {Γ : Type*} [Fintype Γ] {s h : ℕ}
    (hh : 0 < h) {A : ℕ} (hcard : Fintype.card Γ ≤ (A * h) ^ h)
    (a : Γ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ q, a q ≤ (C * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h) :
    (∑ q, a q) ≤ Tails.moderateMajorant (2 * (A : ℝ) * C) s h := by
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have hOne : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hcardR : (Fintype.card Γ : ℝ) ≤ ((A : ℝ) * h) ^ h := by exact_mod_cast hcard
  have hPower : (h : ℝ) * (h : ℝ) ^ (-3 / 2 : ℝ) = (h : ℝ) ^ (-1 / 2 : ℝ) := by
    calc
      _ = (h : ℝ) ^ (1 : ℝ) * (h : ℝ) ^ (-3 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hhR]; norm_num
  have hShift : (h : ℝ) ^ (-1 / 2 : ℝ) ≤
      2 * ((h : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
    calc
      _ ≤ (((h : ℝ) + 1) / 2) ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * ((h : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_div, neg_neg, mul_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = _ := Real.rpow_one _
  have hExp : -1 / 2 * (h : ℝ) ≤ -(h : ℝ) / 2 + 3 * (s : ℝ) / 2 + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) s]
  calc
    _ ≤ (Fintype.card Γ : ℝ) * (C * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun q _ => ha q)
    _ ≤ ((A : ℝ) * h) ^ h * (C * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h :=
      mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = ((A : ℝ) * C * ((h : ℝ) ^ (-1 / 2 : ℝ))) ^ h := by
      rw [← mul_pow, ← hPower]
      congr 1
      ring
    _ ≤ ((A : ℝ) * C * (2 * ((h : ℝ) + 1) ^ (-1 / 2 : ℝ))) ^ h :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hShift (by positivity)) h
    _ = (2 * (A : ℝ) * C) ^ h *
        ((h : ℝ) + 1) ^ (-1 / 2 * (h : ℝ)) := by
      rw [Real.rpow_mul (by positivity), Real.rpow_natCast, ← mul_pow]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hExp) (by positivity)

end
end GinibreProducts.Limits
