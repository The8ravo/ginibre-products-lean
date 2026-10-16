import GinibreProducts.Series.CycleLog
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact exceptional cycle coefficients

These are the finite binomial expressions in the one- and two-face
propositions.  They are defined independently of the geometric Wick gluing
count, so that arithmetic identities and the signed-map reconstruction can
be checked separately.
-/

namespace GinibreProducts

noncomputable section

/-- The coefficient of `t^(n-2)` in
`K(K+1)(1+t)^((K+1)n-1)/(2(1-Kt))`, expressed as a finite sum.
The coefficient is zero for `n<2`. -/
def oneFaceCycleCoefficient (K n : ℕ) : ℚ :=
  (K : ℚ) * (K + 1 : ℚ) / 2 *
    ∑ j ∈ Finset.range (n - 1),
      (K : ℚ) ^ j * (Nat.choose ((K + 1) * n - 1) (n - 2 - j) : ℚ)

@[simp] theorem oneFaceCycleCoefficient_zero (K : ℕ) :
    oneFaceCycleCoefficient K 0 = 0 := by
  simp [oneFaceCycleCoefficient]

@[simp] theorem oneFaceCycleCoefficient_one (K : ℕ) :
    oneFaceCycleCoefficient K 1 = 0 := by
  simp [oneFaceCycleCoefficient]

@[simp] theorem oneFaceCycleCoefficient_two (K : ℕ) :
    oneFaceCycleCoefficient K 2 = (K : ℚ) * (K + 1 : ℚ) / 2 := by
  simp [oneFaceCycleCoefficient]

theorem oneFaceCycleCoefficient_nonneg (K n : ℕ) :
    0 ≤ oneFaceCycleCoefficient K n := by
  unfold oneFaceCycleCoefficient
  positivity

/-- Each summand is supported on `1≤ℓ≤min(n₁,K n₂)`.
The explicit cutoff is necessary because natural subtraction saturates to zero. -/
def twoFaceCycleCoefficient (K n₁ n₂ : ℕ) : ℚ :=
  2 * ∑ ℓ ∈ Finset.Icc 1 (min n₁ (K * n₂)),
    (ℓ : ℚ) *
      (Nat.choose ((K + 1) * n₁) (n₁ - ℓ) : ℚ) *
      (Nat.choose ((K + 1) * n₂) (n₂ + ℓ) : ℚ)

@[simp] theorem twoFaceCycleCoefficient_zero_left (K n₂ : ℕ) :
    twoFaceCycleCoefficient K 0 n₂ = 0 := by
  simp [twoFaceCycleCoefficient]

@[simp] theorem twoFaceCycleCoefficient_zero_right (K n₁ : ℕ) :
    twoFaceCycleCoefficient K n₁ 0 = 0 := by
  simp [twoFaceCycleCoefficient]

@[simp] theorem twoFaceCycleCoefficient_zero_factors (n₁ n₂ : ℕ) :
    twoFaceCycleCoefficient 0 n₁ n₂ = 0 := by
  simp [twoFaceCycleCoefficient]

theorem twoFaceCycleCoefficient_nonneg (K n₁ n₂ : ℕ) :
    0 ≤ twoFaceCycleCoefficient K n₁ n₂ := by
  unfold twoFaceCycleCoefficient
  positivity

/-- The closed form obtained by telescoping the binomial ratio recurrence. -/
def twoFaceCycleClosedForm (K n₁ n₂ : ℕ) : ℚ :=
  2 * (K : ℚ) * (n₁ : ℚ) * (n₂ : ℚ) /
      ((K + 1 : ℚ) * ((n₁ + n₂ : ℕ) : ℚ)) *
    (Nat.choose ((K + 1) * n₁) n₁ : ℚ) *
    (Nat.choose ((K + 1) * n₂) n₂ : ℚ)

/-- For one factor, the first nonzero one-face cycle coefficient is one. -/
example : oneFaceCycleCoefficient 1 2 = 1 := by norm_num [oneFaceCycleCoefficient]

/-- The two orientations give exactly two `K=1` annular gluings at `(1,1)`. -/
example : twoFaceCycleCoefficient 1 1 1 = 2 := by norm_num [twoFaceCycleCoefficient]

/-- The corresponding `K=2` count is six. -/
example : twoFaceCycleCoefficient 2 1 1 = 6 := by norm_num [twoFaceCycleCoefficient]

end
end GinibreProducts
