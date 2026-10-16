import GinibreProducts.Series.FussCoefficients
import GinibreProducts.Estimates.Stirling
import GinibreProducts.Model.ScaleAsymptotics

/-!
# The analytic one-face tree term

The manuscript's tree count is the Fuss--Catalan coefficient.  This file
first establishes its exact real-valued formula, then derives a pointwise
Stirling estimate uniform in the number of factors.  The identification of
this coefficient with a class of actual Wick gluings belongs to the later
graph reconstruction proof.
-/

set_option autoImplicit false

open Filter Topology PowerSeries

namespace GinibreProducts
noncomputable section

/-- The explicit one-face tree count from the manuscript, viewed in `ℝ`. -/
def oneFaceTreeCoefficient (K n : ℕ) : ℝ :=
  (((K + 1) * n).choose n : ℝ) / (K * n + 1 : ℕ)

/-- The normalized one-face tree term at dimension `N`. -/
def oneFaceTreeTerm (N K n : ℕ) : ℝ :=
  (N : ℝ) * (lambda K)⁻¹ ^ n * oneFaceTreeCoefficient K n

/-- The leading Stirling factor before the exact critical-scale identity. -/
def oneFaceTreeLeading (N K n : ℕ) : ℝ :=
  (N : ℝ) * Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n)) /
    ((K : ℝ) * n)

/-- The explicit coefficient is the coefficient of the recursively constructed
Fuss--Catalan series, after extending scalars to `ℝ`. -/
theorem oneFaceTreeCoefficient_eq_fussCatalan (K n : ℕ) :
    oneFaceTreeCoefficient K n = (fussCatalanCoefficient K n : ℝ) := by
  have hd : ((K * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold oneFaceTreeCoefficient
  apply (div_eq_iff hd).mpr
  have h := congrArg (fun m : ℕ => (m : ℝ))
    (fussCatalanCoefficient_weighted K n)
  push_cast at h ⊢
  nlinarith

lemma oneFaceTreeCoefficient_pos {K n : ℕ} (hn : 0 < n) :
    0 < oneFaceTreeCoefficient K n := by
  unfold oneFaceTreeCoefficient
  apply div_pos
  · exact_mod_cast (Nat.choose_pos (by nlinarith : n ≤ (K + 1) * n))
  · positivity

lemma oneFaceTreeTerm_eq_stirling {N K n : ℕ}
    (hK : 0 < K) (hn : 0 < n) :
    oneFaceTreeTerm N K n =
      (N : ℝ) * Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n)) /
        ((K * n + 1 : ℕ) : ℝ) * binomialStirlingCorrection K n := by
  have hLam : lambda K ≠ 0 := (lambda_pos hK).ne'
  unfold oneFaceTreeTerm oneFaceTreeCoefficient
  rw [choose_eq_stirlingMain_mul_correction hK hn,
    binomialStirlingMain_eq hK hn]
  have hcancel : (lambda K)⁻¹ ^ n * lambda K ^ n = 1 := by
    rw [inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero n hLam)
  calc
    (N : ℝ) * (lambda K)⁻¹ ^ n *
        (lambda K ^ n * Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n)) *
          binomialStirlingCorrection K n / ((K * n + 1 : ℕ) : ℝ)) =
      (N : ℝ) * ((lambda K)⁻¹ ^ n * lambda K ^ n) *
        Real.sqrt (((K : ℝ) + 1) / (2 * Real.pi * K * n)) /
          ((K * n + 1 : ℕ) : ℝ) * binomialStirlingCorrection K n := by ring
    _ = _ := by rw [hcancel]; ring

lemma oneFaceTreeLeading_nonneg (N K n : ℕ) :
    0 ≤ oneFaceTreeLeading N K n := by
  unfold oneFaceTreeLeading
  positivity

/-- A pointwise relative bound whose constant is independent of `K` and `N`.
The two terms are the Stirling correction and the exact `Kn+1` denominator. -/
theorem oneFaceTreeTerm_pointwise_bound {N K n : ℕ}
    (hK : 0 < K) (hn : 0 < n) :
    |oneFaceTreeTerm N K n - oneFaceTreeLeading N K n| ≤
      oneFaceTreeLeading N K n *
        (1 / (((K * n + 1 : ℕ) : ℝ)) + 1 / (3 * (n : ℝ))) := by
  let A : ℝ := (K : ℝ) * n
  let q : ℝ := binomialStirlingCorrection K n
  let c : ℝ := A / (A + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hA1 : 0 < A + 1 := by positivity
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by
    dsimp [c]
    exact (div_le_one hA1).mpr (by linarith)
  have hden : (((K * n + 1 : ℕ) : ℝ)) = A + 1 := by
    dsimp [A]
    push_cast
    ring
  have hq : |q - 1| ≤ 1 / (3 * (n : ℝ)) := by
    exact binomialStirlingCorrection_error hK hn
  have hcsub : |c - 1| = 1 / (A + 1) := by
    rw [abs_of_nonpos (by linarith : c - 1 ≤ 0)]
    dsimp [c]
    field_simp [hA1.ne']
    <;> ring
  have hratio : |c * q - 1| ≤ 1 / (A + 1) + 1 / (3 * (n : ℝ)) := by
    have hmul : c * |q - 1| ≤ 1 / (3 * (n : ℝ)) := by
      calc
        c * |q - 1| ≤ c * (1 / (3 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hq hc0
        _ ≤ 1 / (3 * (n : ℝ)) := by
          have hnonneg : 0 ≤ (1 : ℝ) / (3 * (n : ℝ)) := by positivity
          nlinarith
    calc
      |c * q - 1| = |c * (q - 1) + (c - 1)| := by ring
      _ ≤ |c * (q - 1)| + |c - 1| := abs_add_le _ _
      _ = c * |q - 1| + 1 / (A + 1) := by
        rw [abs_mul, abs_of_nonneg hc0, hcsub]
      _ ≤ _ := by linarith
  have hterm : oneFaceTreeTerm N K n = oneFaceTreeLeading N K n * c * q := by
    rw [oneFaceTreeTerm_eq_stirling hK hn]
    unfold oneFaceTreeLeading
    dsimp [c, A, q]
    rw [hden]
    field_simp [hA.ne', hA1.ne']
    <;> ring
  rw [hterm]
  have hL := oneFaceTreeLeading_nonneg N K n
  have hfact : oneFaceTreeLeading N K n * c * q - oneFaceTreeLeading N K n =
      oneFaceTreeLeading N K n * (c * q - 1) := by ring
  rw [hfact, abs_mul, abs_of_nonneg hL, hden]
  exact mul_le_mul_of_nonneg_left hratio hL

end
end GinibreProducts
