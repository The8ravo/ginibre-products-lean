import GinibreProducts.Ribbon.DirectEnumeration
import GinibreProducts.Series.ChainCriticalMass
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite critical mass of direct turning-colour codes

The endpoint restrictions here are the actual restrictions forced by an
outward decreasing step.  A direct word supplies such a code through
`DirectWords.turningCode`; no factorization of its colour choices is assumed.
The two constructors are enumerated explicitly to prove the finite mass
bounds used after the word has been injected into its turning code.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations

noncomputable section
attribute [local instance] Classical.propDecidable
open Ribbon.ColorChain

/-- A decreasing outward step forces the corresponding peak colour to be
the fixed endpoint colour.  At the terminal end this is an upward step in
the original word order. -/
def codeCompatible {K : ℕ} (x y : Fin (K + 1)) (a b : Bool)
    (code : DirectTurningCode K) : Prop :=
  (a = true → code.firstPeak = x) ∧
    (b = true → code.lastPeak = y)

/-- The finite turning codes satisfying the two actual endpoint constraints. -/
abbrev CompatibleCode (K : ℕ) (x y : Fin (K + 1)) (a b : Bool) :=
  {code : DirectTurningCode K // codeCompatible x y a b code}

instance compatibleCodeFintype (K : ℕ) (x y : Fin (K + 1)) (a b : Bool) :
    Fintype (CompatibleCode K x y a b) := Fintype.ofFinite _

/-- Upper turns forced by the endpoint directions and the presence of a
lower turn.  The direction arguments precede the turning code. -/
def minimalUpperCount {K : ℕ} (a b : Bool) : DirectTurningCode K → ℕ
  | .noLower _ => if a || b then 0 else 1
  | .oneLower _ _ _ => (if a then 0 else 1) + (if b then 0 else 1)

/-- The finite colour-code sum, with one critical factor on each side of
every forced upper turn. -/
def directCodeMass (K : ℕ) (x y : Fin (K + 1)) (a b : Bool) : ℝ :=
  ∑ code : CompatibleCode K x y a b,
    rho K ^ (2 * minimalUpperCount a b code.val)

theorem directCodeMass_nonneg {K : ℕ} (hK : 0 < K)
    (x y : Fin (K + 1)) (a b : Bool) : 0 ≤ directCodeMass K x y a b := by
  exact Finset.sum_nonneg fun _ _ => pow_nonneg (rho_pos hK).le _

private def turningColorEquiv (K : ℕ) :
    (Fin (K + 1) ⊕ (Fin (K + 1) × Fin (K + 1) × Fin (K + 1))) ≃
      DirectTurningCode K where
  toFun := fun q => match q with
    | .inl p => .noLower p
    | .inr (p, l, q) => .oneLower p l q
  invFun := fun q => match q with
    | .noLower p => .inl p
    | .oneLower p l q => .inr (p, l, q)
  left_inv := by rintro (p | ⟨p, l, q⟩) <;> rfl
  right_inv := by intro code; cases code <;> rfl

private theorem sum_turningCode (K : ℕ) (f : DirectTurningCode K → ℝ) :
    (∑ code, f code) = (∑ p, f (.noLower p)) +
      ∑ p, ∑ l, ∑ q, f (.oneLower p l q) := by
  rw [← (turningColorEquiv K).sum_comp f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, turningColorEquiv,
    Equiv.coe_fn_mk]

/-- The subtype sum is literally the compatible part of the sum over all
turning codes. -/
theorem directCodeMass_eq_sum_ite (K : ℕ) (x y : Fin (K + 1)) (a b : Bool) :
    directCodeMass K x y a b =
      ∑ code : DirectTurningCode K,
        if codeCompatible x y a b code then
          rho K ^ (2 * minimalUpperCount a b code) else 0 := by
  unfold directCodeMass
  calc
    _ = ∑ code ∈ Finset.univ.filter (codeCompatible x y a b),
        rho K ^ (2 * minimalUpperCount a b code) :=
      (Finset.sum_subtype _ (fun _ => by simp) _).symm
    _ = _ := by rw [Finset.sum_filter]

/-- With both ends decreasing, the no-lower-turn alternative has at most
one code, and the one-lower-turn alternative has exactly `K + 1` codes. -/
theorem directCodeMass_minus_minus_eq (K : ℕ) (x y : Fin (K + 1)) :
    directCodeMass K x y true true =
      (if x = y then (1 : ℝ) else 0) + ((K : ℝ) + 1) := by
  rw [directCodeMass_eq_sum_ite, sum_turningCode]
  simp [codeCompatible, minimalUpperCount, DirectTurningCode.firstPeak,
    DirectTurningCode.lastPeak, ite_and]

/-- One fixed peak, one free peak, and a free lower colour give the literal
mixed-direction enumeration. -/
theorem directCodeMass_minus_plus_eq (K : ℕ) (x y : Fin (K + 1)) :
    directCodeMass K x y true false =
      1 + ((K : ℝ) + 1) ^ 2 * rho K ^ 2 := by
  rw [directCodeMass_eq_sum_ite, sum_turningCode]
  simp [codeCompatible, minimalUpperCount, DirectTurningCode.firstPeak,
    DirectTurningCode.lastPeak] <;> ring

theorem directCodeMass_plus_minus_eq (K : ℕ) (x y : Fin (K + 1)) :
    directCodeMass K x y false true =
      1 + ((K : ℝ) + 1) ^ 2 * rho K ^ 2 := by
  rw [directCodeMass_eq_sum_ite, sum_turningCode]
  simp [codeCompatible, minimalUpperCount, DirectTurningCode.firstPeak,
    DirectTurningCode.lastPeak] <;> ring

/-- If both ends increase outward, the two constructors have `K + 1` and
`(K + 1)^3` unrestricted colour codes, respectively. -/
theorem directCodeMass_plus_plus_eq (K : ℕ) (x y : Fin (K + 1)) :
    directCodeMass K x y false false =
      ((K : ℝ) + 1) * rho K ^ 2 + ((K : ℝ) + 1) ^ 3 * rho K ^ 4 := by
  rw [directCodeMass_eq_sum_ite, sum_turningCode]
  simp [codeCompatible, minimalUpperCount, DirectTurningCode.firstPeak,
    DirectTurningCode.lastPeak] <;> ring

/-- The critical point is no larger than the inverse number of colours. -/
theorem rho_le_color_inv {K : ℕ} (hK : 0 < K) :
    rho K ≤ 1 / ((K : ℝ) + 1) := by
  calc
    rho K = rho K * 1 := (mul_one _).symm
    _ ≤ rho K * tau K ^ K :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_tau hK)) (rho_pos hK).le
    _ = _ := rho_mul_tau_pow_K hK

private theorem color_mul_rho_le_one {K : ℕ} (hK : 0 < K) :
    ((K : ℝ) + 1) * rho K ≤ 1 := by
  have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have h := (le_div_iff₀ hpos).mp (rho_le_color_inv hK)
  simpa only [mul_comm] using h

private theorem color_rho_pow_le_one {K : ℕ} (hK : 0 < K) (n : ℕ) :
    ((K : ℝ) + 1) ^ n * rho K ^ n ≤ 1 := by
  calc
    _ = (((K : ℝ) + 1) * rho K) ^ n := (mul_pow _ _ _).symm
    _ ≤ (1 : ℝ) ^ n := pow_le_pow_left₀
      (mul_nonneg (by positivity) (rho_pos hK).le) (color_mul_rho_le_one hK) n
    _ = _ := one_pow _

theorem directCodeMass_minus_minus_bound {K : ℕ} (_hK : 0 < K)
    (x y : Fin (K + 1)) :
    directCodeMass K x y true true ≤ 2 * ((K : ℝ) + 1) := by
  rw [directCodeMass_minus_minus_eq]
  have h : (if x = y then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  linarith

theorem directCodeMass_minus_plus_bound {K : ℕ} (hK : 0 < K)
    (x y : Fin (K + 1)) : directCodeMass K x y true false ≤ 2 := by
  rw [directCodeMass_minus_plus_eq]
  linarith [color_rho_pow_le_one hK 2]

theorem directCodeMass_plus_minus_bound {K : ℕ} (hK : 0 < K)
    (x y : Fin (K + 1)) : directCodeMass K x y false true ≤ 2 := by
  rw [directCodeMass_plus_minus_eq]
  linarith [color_rho_pow_le_one hK 2]

theorem directCodeMass_plus_plus_bound {K : ℕ} (hK : 0 < K)
    (x y : Fin (K + 1)) :
    directCodeMass K x y false false ≤ 2 / ((K : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  apply (le_div_iff₀ hpos).mpr
  calc
    directCodeMass K x y false false * ((K : ℝ) + 1) =
        ((K : ℝ) + 1) ^ 2 * rho K ^ 2 +
          ((K : ℝ) + 1) ^ 4 * rho K ^ 4 := by
      rw [directCodeMass_plus_plus_eq]
      ring
    _ ≤ 1 + 1 := add_le_add (color_rho_pow_le_one hK 2)
      (color_rho_pow_le_one hK 4)
    _ = 2 := by norm_num

/-- The four bounds in the order of outward endpoint directions. -/
def directCodeBound (K : ℕ) (a b : Bool) : ℝ :=
  if a then (if b then 2 * ((K : ℝ) + 1) else 2)
  else (if b then 2 else 2 / ((K : ℝ) + 1))

theorem directCodeMass_bound {K : ℕ} (hK : 0 < K)
    (x y : Fin (K + 1)) (a b : Bool) :
    directCodeMass K x y a b ≤ directCodeBound K a b := by
  cases a <;> cases b
  · exact directCodeMass_plus_plus_bound hK x y
  · exact directCodeMass_plus_minus_bound hK x y
  · exact directCodeMass_minus_plus_bound hK x y
  · exact directCodeMass_minus_minus_bound hK x y

end
end GinibreProducts.Decorations
