import GinibreProducts.Series.Theta
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The tridiagonal chain operator

This file treats the polynomial tridiagonal operator in the chain-matrix
calculation. Index `a` is zero-based and corresponds to the reversed
one-based index `a+1`; its actual lower color is `K-a-1`. The Green numerator is polynomial and requires no
inverse of `f-g`, `f`, or `g`.
-/

namespace GinibreProducts

noncomputable section

section FormalGeometric

variable {A : Type*} [Ring A]

/-- The formal geometric series is defined by a finite sum at each coefficient. -/
def coefficientwiseGeometric (a : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => PowerSeries.coeff n (∑ k ∈ Finset.range (n + 1), a ^ k)

/-- The coefficientwise finite construction agrees with the unit inverse. This
holds for noncommutative coefficient rings, including matrix rings. -/
theorem coefficientwiseGeometric_eq_invOfUnit (a : PowerSeries A)
    (ha : PowerSeries.constantCoeff a = 0) :
    coefficientwiseGeometric a = PowerSeries.invOfUnit (1 - a) (1 : Aˣ) := by
  let b := PowerSeries.invOfUnit (1 - a) (1 : Aˣ)
  have hc : PowerSeries.constantCoeff (1 - a) = (1 : A) := by simp [ha]
  have hi : b * (1 - a) = 1 := PowerSeries.invOfUnit_mul (1 - a) (1 : Aˣ) hc
  apply PowerSeries.ext
  intro n
  simp only [coefficientwiseGeometric, PowerSeries.coeff_mk]
  have hf : b * (1 - a ^ (n + 1)) = ∑ k ∈ Finset.range (n + 1), a ^ k := by
    rw [← mul_neg_geom_sum, ← mul_assoc, hi, one_mul]
  have hp : (n : ℕ∞) < (a ^ (n + 1)).order := by
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n)
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero (n + 1) ha)
  rw [← hf, PowerSeries.coeff_mul_one_sub_of_lt_order n hp]

theorem coefficientwiseGeometric_mul (a : PowerSeries A)
    (ha : PowerSeries.constantCoeff a = 0) :
    coefficientwiseGeometric a * (1 - a) = 1 := by
  rw [coefficientwiseGeometric_eq_invOfUnit a ha]
  exact PowerSeries.invOfUnit_mul (1 - a) (1 : Aˣ) (by simp [ha])

theorem mul_coefficientwiseGeometric (a : PowerSeries A)
    (ha : PowerSeries.constantCoeff a = 0) :
    (1 - a) * coefficientwiseGeometric a = 1 := by
  rw [coefficientwiseGeometric_eq_invOfUnit a ha]
  exact PowerSeries.mul_invOfUnit (1 - a) (1 : Aˣ) (by simp [ha])

/-- The block-chain sum, before any tridiagonal calculation. -/
def formalBlockChain (B D : PowerSeries A) : PowerSeries A :=
  B * coefficientwiseGeometric (D * B)

theorem formalBlockChain_fixedPoint (B D : PowerSeries A)
    (hB : PowerSeries.constantCoeff B = 0) :
    formalBlockChain B D = B + B * D * formalBlockChain B D := by
  have hz : PowerSeries.constantCoeff (D * B) = 0 := by simp [hB]
  have hi := mul_coefficientwiseGeometric (D * B) hz
  have hg : coefficientwiseGeometric (D * B) =
      1 + D * B * coefficientwiseGeometric (D * B) := by
    rw [sub_mul, one_mul] at hi
    exact sub_eq_iff_eq_add.mp hi
  unfold formalBlockChain
  calc
    B * coefficientwiseGeometric (D * B) =
        B * (1 + D * B * coefficientwiseGeometric (D * B)) := congrArg (B * ·) hg
    _ = _ := by noncomm_ring

/-- The coefficientwise chain construction is the unique formal fixed point. -/
theorem formalBlockChain_unique (B D M : PowerSeries A)
    (hB : PowerSeries.constantCoeff B = 0)
    (hM : M = B + B * D * M) : M = formalBlockChain B D := by
  have hz : PowerSeries.constantCoeff (B * D) = 0 := by simp [hB]
  let G := coefficientwiseGeometric (B * D)
  have hi : G * (1 - B * D) = 1 := coefficientwiseGeometric_mul (B * D) hz
  have cancel (X : PowerSeries A) (hX : X = B + B * D * X) : X = G * B := by
    have he : (1 - B * D) * X = B := by
      rw [sub_mul, one_mul]
      exact sub_eq_iff_eq_add.mpr hX
    calc
      X = (G * (1 - B * D)) * X := by rw [hi, one_mul]
      _ = G * B := by rw [mul_assoc, he]
  exact (cancel M hM).trans (cancel _ (formalBlockChain_fixedPoint B D hB)).symm

end FormalGeometric

section MatrixSeries

variable {A : Type*} [Ring A] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Moving the power-series coefficient index past the two matrix indices.
This lets the noncommutative coefficientwise geometric construction apply to
matrices whose entries are formal power series. -/
def matrixPowerSeriesEquiv :
    PowerSeries (Matrix ι ι A) ≃+* Matrix ι ι (PowerSeries A) where
  toFun F i j := PowerSeries.mk fun n => (PowerSeries.coeff n F) i j
  invFun M := PowerSeries.mk fun n i j => PowerSeries.coeff n (M i j)
  left_inv F := by
    apply PowerSeries.ext
    intro n
    ext i j
    simp
  right_inv M := by
    ext i j n
    simp
  map_add' F G := by
    ext i j n
    simp
  map_mul' F G := by
    ext i j n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Matrix.mul_apply,
      map_sum, Matrix.sum_apply]
    rw [Finset.sum_comm]

/-- The actual matrix chain defined by finite geometric sums coefficient by
coefficient, before the explicit Green formula is used. -/
def matrixFormalBlockChain (B D : Matrix ι ι (PowerSeries A)) :
    Matrix ι ι (PowerSeries A) :=
  matrixPowerSeriesEquiv
    (formalBlockChain (matrixPowerSeriesEquiv.symm B) (matrixPowerSeriesEquiv.symm D))

theorem matrixFormalBlockChain_fixedPoint (B D : Matrix ι ι (PowerSeries A))
    (hB : ∀ i j, PowerSeries.constantCoeff (B i j) = 0) :
    matrixFormalBlockChain B D = B + B * D * matrixFormalBlockChain B D := by
  have hz : PowerSeries.constantCoeff (matrixPowerSeriesEquiv.symm B) = 0 := by
    ext i j
    change PowerSeries.coeff 0 (B i j) = 0
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hB i j
  have h := congrArg (matrixPowerSeriesEquiv (A := A) (ι := ι))
    (formalBlockChain_fixedPoint (matrixPowerSeriesEquiv.symm B)
      (matrixPowerSeriesEquiv.symm D) hz)
  simpa only [map_add, map_mul, RingEquiv.apply_symm_apply, matrixFormalBlockChain] using h

theorem matrixFormalBlockChain_unique (B D M : Matrix ι ι (PowerSeries A))
    (hB : ∀ i j, PowerSeries.constantCoeff (B i j) = 0)
    (hM : M = B + B * D * M) : M = matrixFormalBlockChain B D := by
  have hz : PowerSeries.constantCoeff (matrixPowerSeriesEquiv.symm B) = 0 := by
    ext i j
    change PowerSeries.coeff 0 (B i j) = 0
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hB i j
  have hm := congrArg (matrixPowerSeriesEquiv (A := A) (ι := ι)).symm hM
  simp only [map_add, map_mul] at hm
  have h := congrArg (matrixPowerSeriesEquiv (A := A) (ι := ι))
    (formalBlockChain_unique (matrixPowerSeriesEquiv.symm B)
      (matrixPowerSeriesEquiv.symm D) (matrixPowerSeriesEquiv.symm M) hz hm)
  simpa only [RingEquiv.apply_symm_apply, matrixFormalBlockChain] using h

end MatrixSeries

variable {R : Type*} [CommRing R]

/-- The last diagonal entry incorporates the terminal boundary correction. -/
def chainDiagonal (K a : ℕ) (f g : R) : R :=
  if a + 1 = K then f + g - f * g else f + g

/-- The tridiagonal operator displayed as `H` in the manuscript. -/
def chainTridiagonal (K : ℕ) (f g : R) : Matrix (Fin K) (Fin K) R :=
  fun i j => (if i = j then chainDiagonal K i.val f g else 0) -
    (if j.val + 1 = i.val then f * g else 0) -
    (if i.val + 1 = j.val then 1 else 0)

/-- The polynomial numerator in the Green formula. -/
def chainGreenEntry (K a b : ℕ) (f g : R) : R :=
  if a ≤ b then
    thetaLower (a + 1) f g * chainContinuant (K - b - 1) f g
  else
    (f * g) ^ (a - b) * thetaLower (b + 1) f g *
      chainContinuant (K - a - 1) f g

def chainGreenNumerator (K : ℕ) (f g : R) : Matrix (Fin K) (Fin K) R :=
  fun a b => chainGreenEntry K a.val b.val f g

@[simp] theorem chainGreenEntry_of_le (K a b : ℕ) (f g : R) (h : a ≤ b) :
    chainGreenEntry K a b f g =
      thetaLower (a + 1) f g * chainContinuant (K - b - 1) f g := by
  simp [chainGreenEntry, h]

theorem chainGreenEntry_of_gt (K a b : ℕ) (f g : R) (h : b < a) :
    chainGreenEntry K a b f g =
      (f * g) ^ (a - b) * thetaLower (b + 1) f g *
        chainContinuant (K - a - 1) f g := by
  simp [chainGreenEntry, Nat.not_le.mpr h]

/-- At an upper off-diagonal entry the homogeneous row equation is the
three-term recurrence for `thetaLower`. -/
theorem chainGreen_row_above (K a b : ℕ) (f g : R)
    (hab : a < b) (hb : b < K) :
    chainDiagonal K a f g * chainGreenEntry K a b f g -
      (if a = 0 then 0 else f * g * chainGreenEntry K (a - 1) b f g) -
      chainGreenEntry K (a + 1) b f g = 0 := by
  have hlast : a + 1 ≠ K := by omega
  have hle : a ≤ b := by omega
  have hprev : a - 1 ≤ b := by omega
  have hnext : a + 1 ≤ b := by omega
  simp only [chainDiagonal, hlast, if_false, chainGreenEntry_of_le K a b f g hle,
    chainGreenEntry_of_le K (a - 1) b f g hprev,
    chainGreenEntry_of_le K (a + 1) b f g hnext]
  by_cases ha : a = 0
  · subst a
    simp
  · rw [if_neg ha, show a - 1 + 1 = a by omega,
      show a + 1 + 1 = a + 2 by omega, thetaLower_recurrence]
    ring

/-- A lower off-diagonal entry satisfies the reversed continuant recurrence. -/
theorem chainGreen_row_below (K a b : ℕ) (f g : R)
    (hba : b < a) (ha : a < K) :
    chainDiagonal K a f g * chainGreenEntry K a b f g -
      f * g * chainGreenEntry K (a - 1) b f g -
      (if a + 1 < K then chainGreenEntry K (a + 1) b f g else 0) = 0 := by
  have hprev : b ≤ a - 1 := by omega
  have hprevEntry : chainGreenEntry K (a - 1) b f g =
      (f * g) ^ (a - b - 1) * thetaLower (b + 1) f g *
        chainContinuant (K - a) f g := by
    by_cases heq : a - 1 = b
    · rw [heq, chainGreenEntry_of_le K b b f g le_rfl]
      have he : a = b + 1 := by omega
      subst a
      simp only [show b + 1 - b - 1 = 0 by omega, pow_zero, one_mul]
      rw [show K - b - 1 = K - (b + 1) by omega]
    · rw [chainGreenEntry_of_gt K (a - 1) b f g (by omega)]
      rw [show a - 1 - b = a - b - 1 by omega,
        show K - (a - 1) - 1 = K - a by omega]
  rw [chainGreenEntry_of_gt K a b f g hba, hprevEntry]
  have hpow : (f * g) ^ (a - b) = f * g * (f * g) ^ (a - b - 1) := by
    calc
      (f * g) ^ (a - b) = (f * g) ^ ((a - b - 1) + 1) := by congr 1; omega
      _ = _ := by rw [pow_succ']
  by_cases hlast : a + 1 = K
  · simp only [chainDiagonal, hlast, if_true, Nat.lt_irrefl, if_false]
    rw [show K - a - 1 = 0 by omega, show K - a = 1 by omega,
      chainContinuant_zero, chainContinuant_one, hpow]
    ring
  · have hnext : b < a + 1 := by omega
    simp only [chainDiagonal, hlast, if_false, show a + 1 < K by omega, if_true]
    rw [chainGreenEntry_of_gt K (a + 1) b f g hnext,
      show a + 1 - b = (a - b) + 1 by omega, pow_succ']
    have hc : chainContinuant (K - a) f g =
        (f + g) * chainContinuant (K - a - 1) f g -
          f * g * chainContinuant (K - (a + 1) - 1) f g := by
      have h₀ : K - (a + 1) - 1 + 2 = K - a := by omega
      have h₁ : K - (a + 1) - 1 + 1 = K - a - 1 := by omega
      simpa only [h₀, h₁] using
        chainContinuant_recurrence f g (K - (a + 1) - 1)
    rw [hc]
    simp only [hpow]
    ring

/-- At a diagonal entry the addition identity gives the full continuant. -/
theorem chainGreen_row_diagonal (K a : ℕ) (f g : R) (ha : a < K) :
    chainDiagonal K a f g * chainGreenEntry K a a f g -
      (if a = 0 then 0 else f * g * chainGreenEntry K (a - 1) a f g) -
      (if a + 1 < K then chainGreenEntry K (a + 1) a f g else 0) =
      chainContinuant K f g := by
  have hprev :
      (if a = 0 then 0 else f * g * chainGreenEntry K (a - 1) a f g) =
        f * g * thetaLower a f g * chainContinuant (K - a - 1) f g := by
    by_cases hz : a = 0
    · simp [hz]
    · rw [if_neg hz, chainGreenEntry_of_le K (a - 1) a f g (by omega),
        show a - 1 + 1 = a by omega]
      ring
  rw [hprev, chainGreenEntry_of_le K a a f g le_rfl]
  by_cases hlast : a + 1 = K
  · simp only [chainDiagonal, hlast, if_true, Nat.lt_irrefl, if_false,
      show K - a - 1 = 0 by omega, chainContinuant_zero, mul_one, sub_zero]
    rw [← hlast, chainContinuant, show a + 1 + 1 = a + 2 by omega,
      thetaLower_recurrence]
    ring
  · have hnext : a + 1 < K := by omega
    simp only [chainDiagonal, hlast, if_false, hnext, if_true]
    rw [chainGreenEntry_of_gt K (a + 1) a f g (by omega),
      show a + 1 - a = 1 by omega, pow_one]
    have hadd := chainContinuant_add f g (K - a - 2) (a + 1)
    have htheta := thetaLower_recurrence f g a
    have hk : a + 1 + (K - a - 2) + 1 = K := by omega
    rw [hk] at hadd
    rw [show K - a - 2 + 1 = K - a - 1 by omega,
      show a + 1 + 1 = a + 2 by omega] at hadd
    rw [show K - (a + 1) - 1 = K - a - 2 by omega]
    linear_combination -hadd - chainContinuant (K - a - 1) f g * htheta

/-- The complete polynomial row equation, including both boundary rows. -/
theorem chainGreen_row (K a b : ℕ) (f g : R) (ha : a < K) (hb : b < K) :
    chainDiagonal K a f g * chainGreenEntry K a b f g -
      (if a = 0 then 0 else f * g * chainGreenEntry K (a - 1) b f g) -
      (if a + 1 < K then chainGreenEntry K (a + 1) b f g else 0) =
      if a = b then chainContinuant K f g else 0 := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [if_neg (Nat.ne_of_lt hab), if_pos (show a + 1 < K by omega)]
    exact chainGreen_row_above K a b f g hab hb
  · rw [if_pos rfl]
    exact chainGreen_row_diagonal K a f g ha
  · rw [if_neg (Nat.ne_of_gt hba), if_neg (show a ≠ 0 by omega)]
    exact chainGreen_row_below K a b f g hba ha

/-- Multiplication by the tridiagonal matrix has precisely three row terms. -/
theorem chainTridiagonal_mul_apply (K : ℕ) (f g : R)
    (X : Matrix (Fin K) (Fin K) R) (i j : Fin K) :
    (chainTridiagonal K f g * X) i j =
      chainDiagonal K i.val f g * X i j -
        (if i.val = 0 then 0 else
          f * g * X ⟨i.val - 1, by omega⟩ j) -
        (if h : i.val + 1 < K then X ⟨i.val + 1, h⟩ j else 0) := by
  classical
  have hd : (∑ k : Fin K, (if i = k then chainDiagonal K i.val f g else 0) *
      X k j) = chainDiagonal K i.val f g * X i j := by
    simp
  have hl : (∑ k : Fin K, (if k.val + 1 = i.val then f * g else 0) * X k j) =
      (if i.val = 0 then 0 else f * g * X ⟨i.val - 1, by omega⟩ j) := by
    by_cases hz : i.val = 0
    · simp [hz]
    · rw [if_neg hz]
      let p : Fin K := ⟨i.val - 1, by omega⟩
      have he (k : Fin K) : k.val + 1 = i.val ↔ k = p := by
        constructor
        · intro h
          apply Fin.ext
          dsimp [p]
          omega
        · intro h
          subst k
          dsimp [p]
          omega
      simp_rw [he, ite_mul, zero_mul]
      simp [p]
  have hu : (∑ k : Fin K, (if i.val + 1 = k.val then (1 : R) else 0) * X k j) =
      (if h : i.val + 1 < K then X ⟨i.val + 1, h⟩ j else 0) := by
    by_cases hn : i.val + 1 < K
    · rw [dif_pos hn]
      let p : Fin K := ⟨i.val + 1, hn⟩
      have he (k : Fin K) : i.val + 1 = k.val ↔ k = p := by
        constructor
        · intro h
          exact Fin.ext h.symm
        · intro h
          subst k
          rfl
      simp_rw [he, ite_mul, one_mul, zero_mul]
      simp [p]
    · rw [dif_neg hn]
      apply Finset.sum_eq_zero
      intro k hk
      have he : i.val + 1 ≠ k.val := by omega
      simp [he]
  simp only [Matrix.mul_apply, chainTridiagonal, sub_mul,
    Finset.sum_sub_distrib]
  rw [hd, hl, hu]

/-- The polynomial Green numerator solves the operator equation exactly. -/
theorem chainTridiagonal_mul_greenNumerator (K : ℕ) (f g : R) :
    chainTridiagonal K f g * chainGreenNumerator K f g =
      chainContinuant K f g • (1 : Matrix (Fin K) (Fin K) R) := by
  classical
  ext i j
  rw [chainTridiagonal_mul_apply]
  have h := chainGreen_row K i.val j.val f g i.isLt j.isLt
  simpa only [chainGreenNumerator, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Fin.ext_iff, dite_eq_ite] using h

/-- Any scalar inverse of the continuant gives an actual matrix inverse. -/
theorem chainTridiagonal_mul_greenInverse (K : ℕ) (f g r : R)
    (hr : r * chainContinuant K f g = 1) :
    chainTridiagonal K f g * (r • chainGreenNumerator K f g) = 1 := by
  rw [Matrix.mul_smul, chainTridiagonal_mul_greenNumerator, smul_smul, hr, one_smul]

theorem chainTridiagonal_inverse (K : ℕ) (f g r : R)
    (hr : r * chainContinuant K f g = 1) :
    (chainTridiagonal K f g)⁻¹ = r • chainGreenNumerator K f g := by
  exact Matrix.inv_eq_right_inv (chainTridiagonal_mul_greenInverse K f g r hr)

/-- Reversed block entries, with scalar variables `q=uv` and `p=fg`. -/
def chainBlockEntry (a b : ℕ) (q p : R) : R :=
  q * p ^ (max a b + 1) * thetaLower (min a b + 1) p 1

def chainBlockMatrix (K : ℕ) (q p : R) : Matrix (Fin K) (Fin K) R :=
  fun a b => chainBlockEntry a.val b.val q p

def chainScaleMatrix (K : ℕ) (q p : R) : Matrix (Fin K) (Fin K) R :=
  Matrix.diagonal fun a => q * p ^ (a.val + 1)

def chainTurningMatrix (K : ℕ) (p : R) : Matrix (Fin K) (Fin K) R :=
  Matrix.diagonal fun a => p ^ (K - a.val)

@[simp] theorem chainBlockEntry_zero (b : ℕ) (q p : R) :
    chainBlockEntry 0 b q p = q * p ^ (b + 1) := by
  simp [chainBlockEntry]

/-- Consecutive weighted differences turn the block kernel into a step function. -/
theorem chainBlockEntry_difference (a b : ℕ) (q p : R) :
    chainBlockEntry (a + 1) b q p - p * chainBlockEntry a b q p =
      if a < b then q * p ^ (b + 1) else 0 := by
  by_cases hab : a < b
  · have hle : a ≤ b := by omega
    have hn : a + 1 ≤ b := by omega
    simp only [chainBlockEntry, max_eq_right hle, min_eq_left hle,
      max_eq_right hn, min_eq_left hn, if_pos hab]
    rw [thetaLower_succ_left]
    simp only [one_pow]
    ring
  · have hle : b ≤ a := by omega
    have hn : b ≤ a + 1 := by omega
    simp only [chainBlockEntry, max_eq_left hle, min_eq_right hle,
      max_eq_left hn, min_eq_right hn, if_neg hab]
    rw [show a + 1 + 1 = (a + 1) + 1 by rfl, pow_succ]
    ring

theorem chainBlockEntry_backward_difference (a b : ℕ) (q p : R) :
    chainBlockEntry a b q p -
      (if a = 0 then 0 else p * chainBlockEntry (a - 1) b q p) =
      if a ≤ b then q * p ^ (b + 1) else 0 := by
  by_cases hz : a = 0
  · simp [hz]
  · rw [if_neg hz]
    have h := chainBlockEntry_difference (a - 1) b q p
    simpa only [show a - 1 + 1 = a by omega,
      show a - 1 < b ↔ a ≤ b by omega] using h

/-- The block kernel is the Green kernel for the elementary difference operator. -/
theorem chainBlock_row (K a b : ℕ) (q p : R) (ha : a < K) (hb : b < K) :
    (if a + 1 = K then (1 : R) else p + 1) * chainBlockEntry a b q p -
      (if a = 0 then 0 else p * chainBlockEntry (a - 1) b q p) -
      (if a + 1 < K then chainBlockEntry (a + 1) b q p else 0) =
      if a = b then q * p ^ (a + 1) else 0 := by
  have hprev := chainBlockEntry_backward_difference a b q p
  have hnext := chainBlockEntry_difference a b q p
  by_cases hlast : a + 1 = K
  · simp only [hlast, if_true, Nat.lt_irrefl, if_false, one_mul, sub_zero]
    rw [hprev]
    by_cases heq : a = b
    · simp [heq, ← hlast]
    · have hnot : ¬ a ≤ b := by omega
      simp [hnot, heq]
  · have hlt : a + 1 < K := by omega
    simp only [hlast, if_false, hlt, if_true]
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [if_pos (Nat.le_of_lt hab)] at hprev
      rw [if_pos hab] at hnext
      rw [if_neg (Nat.ne_of_lt hab)]
      linear_combination hprev - hnext
    · rw [if_pos le_rfl] at hprev
      rw [if_neg (Nat.lt_irrefl a)] at hnext
      rw [if_pos rfl]
      linear_combination hprev - hnext
    · rw [if_neg (Nat.not_le.mpr hba)] at hprev
      rw [if_neg (Nat.not_lt.mpr (Nat.le_of_lt hba))] at hnext
      rw [if_neg (Nat.ne_of_gt hba)]
      linear_combination hprev - hnext

/-- The two diagonal block factors multiply to a scalar matrix. -/
theorem chainScale_mul_turning (K : ℕ) (q p : R) :
    chainScaleMatrix K q p * chainTurningMatrix K p =
      (q * p ^ (K + 1)) • (1 : Matrix (Fin K) (Fin K) R) := by
  classical
  rw [chainScaleMatrix, chainTurningMatrix, Matrix.diagonal_mul_diagonal]
  ext a b
  have he : (a.val + 1) + (K - a.val) = K + 1 := by omega
  have hp : (q * p ^ (a.val + 1)) * p ^ (K - a.val) = q * p ^ (K + 1) := by
    rw [mul_assoc, ← pow_add, he]
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, hp]

/-- The finite block kernel gives the chain operator identity without inverting
the block matrix or the monomial `q`. -/
theorem chainTridiagonal_mul_block (K : ℕ) (f g q : R)
    (hq : q * (f * g) ^ (K + 1) = f * g - (f + g) + 1) :
    chainTridiagonal K f g * chainBlockMatrix K q (f * g) =
      chainScaleMatrix K q (f * g) *
        (1 - chainTurningMatrix K (f * g) * chainBlockMatrix K q (f * g)) := by
  classical
  rw [Matrix.mul_sub, mul_one, ← mul_assoc, chainScale_mul_turning,
    Matrix.smul_mul, one_mul]
  ext a b
  rw [chainTridiagonal_mul_apply]
  have h := chainBlock_row K a.val b.val q (f * g) a.isLt b.isLt
  have hd : chainDiagonal K a.val f g =
      (if a.val + 1 = K then 1 else f * g + 1) - q * (f * g) ^ (K + 1) := by
    rw [hq]
    unfold chainDiagonal
    split_ifs <;> ring
  simp only [Matrix.sub_apply, chainBlockMatrix, chainScaleMatrix,
    Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul] at *
  rw [hd]
  have he : a = b ↔ a.val = b.val := Fin.ext_iff
  simp only [he, dite_eq_ite]
  linear_combination h

/-- The tree equations supply exactly the scalar identity in the block bridge. -/
theorem chainBlock_scalar_of_tree_equations (K : ℕ) (f g u v : R)
    (hf : u * f ^ (K + 1) = f - 1)
    (hg : v * g ^ (K + 1) = g - 1) :
    (u * v) * (f * g) ^ (K + 1) = f * g - (f + g) + 1 := by
  rw [mul_pow]
  calc
    (u * v) * (f ^ (K + 1) * g ^ (K + 1)) =
        (u * f ^ (K + 1)) * (v * g ^ (K + 1)) := by ring
    _ = (f - 1) * (g - 1) := by rw [hf, hg]
    _ = _ := by ring

/-- A chain fixed point solves the tridiagonal equation. The proof uses the
block identity and the fixed-point equation, with no matrix fraction field. -/
theorem chainTridiagonal_mul_fixedPoint (K : ℕ) (f g q : R)
    (hq : q * (f * g) ^ (K + 1) = f * g - (f + g) + 1)
    (M : Matrix (Fin K) (Fin K) R)
    (hM : M = chainBlockMatrix K q (f * g) +
      chainBlockMatrix K q (f * g) * chainTurningMatrix K (f * g) * M) :
    chainTridiagonal K f g * M = chainScaleMatrix K q (f * g) := by
  let H := chainTridiagonal K f g
  let B := chainBlockMatrix K q (f * g)
  let D := chainTurningMatrix K (f * g)
  let L := chainScaleMatrix K q (f * g)
  have hB : H * B = L * (1 - D * B) := chainTridiagonal_mul_block K f g q hq
  have hm : M = B + B * D * M := hM
  have h : H * M = L + L * D * (M - (B + B * D * M)) := by
    calc
      H * M = H * (B + B * D * M) := congrArg (fun X => H * X) hm
      _ = H * B + (H * B) * D * M := by noncomm_ring
      _ = L + L * D * (M - (B + B * D * M)) := by rw [hB]; noncomm_ring
  rw [← hm, sub_self, mul_zero, add_zero] at h
  exact h

/-- The Green formula identifies every solution of the actual chain
fixed-point equation once the continuant has a scalar inverse. -/
theorem chainFixedPoint_greenFormula (K : ℕ) (f g q r : R)
    (hq : q * (f * g) ^ (K + 1) = f * g - (f + g) + 1)
    (hr : r * chainContinuant K f g = 1)
    (M : Matrix (Fin K) (Fin K) R)
    (hM : M = chainBlockMatrix K q (f * g) +
      chainBlockMatrix K q (f * g) * chainTurningMatrix K (f * g) * M) :
    M = (r • chainGreenNumerator K f g) * chainScaleMatrix K q (f * g) := by
  have hi := chainTridiagonal_mul_greenInverse K f g r hr
  have hl : (r • chainGreenNumerator K f g) * chainTridiagonal K f g = 1 :=
    mul_eq_one_comm.mp hi
  have hm := chainTridiagonal_mul_fixedPoint K f g q hq M hM
  calc
    M = ((r • chainGreenNumerator K f g) * chainTridiagonal K f g) * M := by
      rw [hl, one_mul]
    _ = (r • chainGreenNumerator K f g) * chainScaleMatrix K q (f * g) := by
      rw [mul_assoc, hm]

/-- Entry form of the polynomial Green formula, in the reversed color indices. -/
theorem chainGreenFormula_entry (K : ℕ) (f g q r : R) (a b : Fin K) :
    ((r • chainGreenNumerator K f g) * chainScaleMatrix K q (f * g)) a b =
      q * (f * g) ^ (max a.val b.val + 1) *
        thetaLower (min a.val b.val + 1) f g *
          chainContinuant (K - max a.val b.val - 1) f g * r := by
  classical
  rw [chainScaleMatrix, Matrix.mul_diagonal]
  simp only [Matrix.smul_apply, smul_eq_mul, chainGreenNumerator]
  by_cases hab : a.val ≤ b.val
  · rw [chainGreenEntry_of_le K a.val b.val f g hab,
      max_eq_right hab, min_eq_left hab]
    ring
  · have hba : b.val < a.val := Nat.not_le.mp hab
    rw [chainGreenEntry_of_gt K a.val b.val f g hba,
      max_eq_left (Nat.le_of_lt hba), min_eq_right (Nat.le_of_lt hba)]
    have hp : (f * g) ^ (a.val - b.val) * (f * g) ^ (b.val + 1) =
        (f * g) ^ (a.val + 1) := by
      rw [← pow_add, show a.val - b.val + (b.val + 1) = a.val + 1 by omega]
    linear_combination r * q * thetaLower (b.val + 1) f g *
      chainContinuant (K - a.val - 1) f g * hp

/-- The apparent asymmetry of the tridiagonal inverse cancels against the
right diagonal factor, as required for the original block chain. -/
theorem chainGreenFormula_symmetric (K : ℕ) (f g q r : R) (a b : Fin K) :
    ((r • chainGreenNumerator K f g) * chainScaleMatrix K q (f * g)) a b =
      ((r • chainGreenNumerator K f g) * chainScaleMatrix K q (f * g)) b a := by
  rw [chainGreenFormula_entry, chainGreenFormula_entry, max_comm, min_comm]

@[simp] theorem chainTridiagonal_one (f g : R) :
    chainTridiagonal 1 f g 0 0 = f + g - f * g := by
  simp [chainTridiagonal, chainDiagonal]

@[simp] theorem chainGreenNumerator_one (f g : R) :
    chainGreenNumerator 1 f g 0 0 = 1 := by
  simp [chainGreenNumerator, chainGreenEntry]

@[simp] theorem chainGreenFormula_one (f g q r : R) :
    ((r • chainGreenNumerator 1 f g) * chainScaleMatrix 1 q (f * g)) 0 0 =
      q * f * g * r := by
  rw [chainGreenFormula_entry]
  simp
  ring

private theorem chain_det_firstColumn_sparse {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hz : ∀ i : Fin n, M i.succ 0 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [hz]

private theorem chain_det_firstRow_two {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (hz : ∀ j : Fin n, M 0 j.succ.succ = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det -
      M 0 1 * (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [hz, Fin.succ_zero_eq_one, sub_eq_add_neg]

/-- Deleting the initial row and column preserves the terminal boundary. -/
theorem chainTridiagonal_principal_shift (n : ℕ) (f g : R) :
    (chainTridiagonal (n + 1) f g).submatrix Fin.succ Fin.succ =
      chainTridiagonal n f g := by
  ext i j
  have hd : (i.val + 1) + 1 = n + 1 ↔ i.val + 1 = n := by omega
  have hl : (j.val + 1) + 1 = i.val + 1 ↔ j.val + 1 = i.val := by omega
  have hu : (i.val + 1) + 1 = j.val + 1 ↔ i.val + 1 = j.val := by omega
  simp only [Matrix.submatrix_apply, chainTridiagonal, chainDiagonal,
    Fin.succ_inj, Fin.val_succ, hd, hl, hu]

/-- The exact determinant recurrence, proved by the two sparse expansions. -/
theorem chainTridiagonal_det_recurrence (n : ℕ) (f g : R) :
    (chainTridiagonal (n + 2) f g).det =
      (f + g) * (chainTridiagonal (n + 1) f g).det -
        f * g * (chainTridiagonal n f g).det := by
  let H := chainTridiagonal (n + 2) f g
  let M := H.submatrix Fin.succ (1 : Fin (n + 2)).succAbove
  have hrow (j : Fin n) : H 0 j.succ.succ = 0 := by
    have hm : (0 : Fin (n + 2)) ≠ j.succ.succ := by simp [Fin.ext_iff]
    have hl : j.succ.succ.val + 1 ≠ (0 : Fin (n + 2)).val := by simp
    have hu : (0 : Fin (n + 2)).val + 1 ≠ j.succ.succ.val := by simp
    simp only [H, chainTridiagonal, hm, hl, hu, if_false, sub_self]
  have hcol (i : Fin n) : M i.succ 0 = 0 := by
    have hm : i.succ.succ ≠ (0 : Fin (n + 2)) := by simp [Fin.ext_iff]
    have hl : (0 : Fin (n + 2)).val + 1 ≠ i.succ.succ.val := by simp
    have hu : i.succ.succ.val + 1 ≠ (0 : Fin (n + 2)).val := by simp
    simp only [M, H, Matrix.submatrix_apply, Fin.one_succAbove_zero,
      chainTridiagonal, hm, hl, hu, if_false, sub_self]
  have hminor : M.submatrix Fin.succ Fin.succ = chainTridiagonal n f g := by
    have he : M.submatrix Fin.succ Fin.succ =
        (H.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ := by
      ext i j
      simp [M, Matrix.submatrix_apply]
    rw [he]
    change ((chainTridiagonal (n + 2) f g).submatrix Fin.succ Fin.succ).submatrix
      Fin.succ Fin.succ = _
    rw [chainTridiagonal_principal_shift (n + 1) f g,
      chainTridiagonal_principal_shift n f g]
  have h00 : H 0 0 = f + g := by
    simp [H, chainTridiagonal, chainDiagonal]
  have h01 : H 0 1 = -1 := by
    simp [H, chainTridiagonal]
  have hm00 : M 0 0 = -(f * g) := by
    simp [M, H, Matrix.submatrix_apply, chainTridiagonal]
  have he := chain_det_firstRow_two H hrow
  rw [h00, h01, show H.submatrix Fin.succ Fin.succ =
    chainTridiagonal (n + 1) f g from chainTridiagonal_principal_shift (n + 1) f g,
    chain_det_firstColumn_sparse M hcol, hm00, hminor] at he
  exact he.trans (by ring)

/-- The full tridiagonal determinant is the continuant polynomial. -/
theorem chainTridiagonal_det (K : ℕ) (f g : R) :
    (chainTridiagonal K f g).det = chainContinuant K f g := by
  induction K using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    rw [chainTridiagonal_det_recurrence, h₀, h₁, chainContinuant_recurrence]

/-- The elementary difference operator has determinant one and sends the block
matrix to the diagonal scale matrix. No scalar nonzero hypothesis is needed. -/
theorem chainTridiagonal_one_mul_block (K : ℕ) (q p : R) :
    chainTridiagonal K 1 p * chainBlockMatrix K q p = chainScaleMatrix K q p := by
  classical
  ext a b
  rw [chainTridiagonal_mul_apply]
  have h := chainBlock_row K a.val b.val q p a.isLt b.isLt
  have hd : chainDiagonal K a.val (1 : R) p =
      if a.val + 1 = K then 1 else p + 1 := by
    unfold chainDiagonal
    split_ifs <;> ring
  simpa only [chainBlockMatrix, chainScaleMatrix, Matrix.diagonal_apply,
    hd, one_mul, Fin.ext_iff, dite_eq_ite] using h

theorem chainBlock_det (K : ℕ) (q p : R) :
    (chainBlockMatrix K q p).det = (chainScaleMatrix K q p).det := by
  have h := congrArg Matrix.det (chainTridiagonal_one_mul_block K q p)
  simpa only [Matrix.det_mul, chainTridiagonal_det, chainContinuant_one_left, one_mul]
    using h

/-- Determinant of the resolvent denominator. Nonzero hypotheses here are only
the algebraic cancellation of the block determinant; they hold for the genuine
two-variable formal series. -/
theorem chainResolvent_det [IsDomain R] (K : ℕ) (f g q : R)
    (hq : q * (f * g) ^ (K + 1) = f * g - (f + g) + 1)
    (hq₀ : q ≠ 0) (hp₀ : f * g ≠ 0) :
    (1 - chainTurningMatrix K (f * g) * chainBlockMatrix K q (f * g)).det =
      chainContinuant K f g := by
  have hL : (chainScaleMatrix K q (f * g)).det ≠ 0 := by
    rw [chainScaleMatrix, Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    exact mul_ne_zero hq₀ (pow_ne_zero _ hp₀)
  have h := congrArg Matrix.det (chainTridiagonal_mul_block K f g q hq)
  rw [Matrix.det_mul, Matrix.det_mul, chainTridiagonal_det, chainBlock_det] at h
  apply mul_left_cancel₀ hL
  exact h.symm.trans (mul_comm _ _)

/-- Polynomial form of the manuscript's determinant quotient, with no division
by the generally nonunit series `f-g`. -/
theorem chainResolvent_det_difference [IsDomain R] (K : ℕ) (f g u v : R)
    (hf : u * f ^ (K + 1) = f - 1)
    (hg : v * g ^ (K + 1) = g - 1)
    (huv : u * v ≠ 0) (hfg : f * g ≠ 0) :
    (f - g) *
      (1 - chainTurningMatrix K (f * g) * chainBlockMatrix K (u * v) (f * g)).det =
      f ^ (K + 1) * g ^ (K + 1) * (u - v) := by
  rw [chainResolvent_det K f g (u * v)
    (chainBlock_scalar_of_tree_equations K f g u v hf hg) huv hfg]
  exact sub_mul_chainContinuant_of_tree_equation f g K u v hf hg

section ActualFormalChain

variable {A : Type*} [CommRing A]

/-- The coefficientwise geometric construction agrees with the matrix
resolvent. The invertibility is proved from the vanishing constant block. -/
theorem matrixFormalBlockChain_eq_mul_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B D : Matrix ι ι (PowerSeries A))
    (hB : ∀ i j, PowerSeries.constantCoeff (B i j) = 0) :
    matrixFormalBlockChain B D = B * (1 - D * B)⁻¹ := by
  let e := matrixPowerSeriesEquiv (A := A) (ι := ι)
  let B' := e.symm B
  let D' := e.symm D
  let G := e (coefficientwiseGeometric (D' * B'))
  have hzB : PowerSeries.constantCoeff B' = 0 := by
    ext i j
    change PowerSeries.coeff 0 (B i j) = 0
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hB i j
  have hz : PowerSeries.constantCoeff (D' * B') = 0 := by simp [hzB]
  have hi : (1 - D * B) * G = 1 := by
    have h := congrArg e (mul_coefficientwiseGeometric (D' * B') hz)
    simpa only [map_mul, map_sub, map_one, B', D', RingEquiv.apply_symm_apply] using h
  have hinv : (1 - D * B)⁻¹ = G := Matrix.inv_eq_right_inv hi
  rw [hinv]
  change e (B' * coefficientwiseGeometric (D' * B')) = B * G
  rw [map_mul]
  exact congrArg (fun X => X * G) (e.apply_symm_apply B)

/-- The formal block chain is constructed by coefficientwise finite geometric
sums, independently of the explicit Green formula. -/
def chainFormalMatrix (K : ℕ) (f g u v : PowerSeries A) :
    Matrix (Fin K) (Fin K) (PowerSeries A) :=
  matrixFormalBlockChain (chainBlockMatrix K (u * v) (f * g))
    (chainTurningMatrix K (f * g))

/-- The unit inverse used in the Green formula. Its validity follows from
the constant coefficient, with no inverse of `u`, `v`, or `f-g`. -/
def chainFormalContinuantInverse (K : ℕ) (f g : PowerSeries A) : PowerSeries A :=
  PowerSeries.invOfUnit (chainContinuant K f g) (1 : Aˣ)

/-- The explicit Green formula for the actual coefficientwise chain. The tree
equations and zero constant coefficient of the first variable are the only
inputs; no desired chain identity is assumed. -/
theorem chainFormalMatrix_greenFormula (K : ℕ) (f g u v : PowerSeries A)
    (hu : PowerSeries.constantCoeff u = 0)
    (hf : u * f ^ (K + 1) = f - 1)
    (hg : v * g ^ (K + 1) = g - 1) :
    chainFormalMatrix K f g u v =
      (chainFormalContinuantInverse K f g • chainGreenNumerator K f g) *
        chainScaleMatrix K (u * v) (f * g) := by
  have hf₀ : PowerSeries.constantCoeff f = 1 := by
    have h := congrArg PowerSeries.constantCoeff hf
    simp only [map_mul, map_pow, map_sub, map_one, hu, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  have hc : PowerSeries.constantCoeff (chainContinuant K f g) = (1 : A) :=
    chainContinuant_map_eq_one_of_left f g K PowerSeries.constantCoeff hf₀
  have hi : chainFormalContinuantInverse K f g * chainContinuant K f g = 1 :=
    PowerSeries.invOfUnit_mul _ _ hc
  have hB : ∀ a b : Fin K,
      PowerSeries.constantCoeff (chainBlockMatrix K (u * v) (f * g) a b) = 0 := by
    intro a b
    simp [chainBlockMatrix, chainBlockEntry, map_mul, hu]
  exact chainFixedPoint_greenFormula K f g (u * v) (chainFormalContinuantInverse K f g)
    (chainBlock_scalar_of_tree_equations K f g u v hf hg) hi
    (chainFormalMatrix K f g u v)
    (matrixFormalBlockChain_fixedPoint _ _ hB)

/-- Entry formula for the actual coefficientwise formal chain, including `K=1`. -/
theorem chainFormalMatrix_entry (K : ℕ) (f g u v : PowerSeries A)
    (hu : PowerSeries.constantCoeff u = 0)
    (hf : u * f ^ (K + 1) = f - 1)
    (hg : v * g ^ (K + 1) = g - 1) (a b : Fin K) :
    chainFormalMatrix K f g u v a b =
      (u * v) * (f * g) ^ (max a.val b.val + 1) *
        thetaLower (min a.val b.val + 1) f g *
          chainContinuant (K - max a.val b.val - 1) f g *
            chainFormalContinuantInverse K f g := by
  rw [chainFormalMatrix_greenFormula K f g u v hu hf hg]
  exact chainGreenFormula_entry K f g (u * v) (chainFormalContinuantInverse K f g) a b

end ActualFormalChain

end

end GinibreProducts
