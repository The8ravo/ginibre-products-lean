import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Finite divided-difference polynomials

`thetaLower n f g` is the polynomial called `Theta_(n-1)` in the manuscript.
The shifted index includes the boundary value `thetaLower 0 = 0` without
introducing a negative natural-number index.  Every identity is polynomial;
in particular no division by `f-g` is used.
-/

namespace GinibreProducts

open Finset

variable {R : Type*}

/-- The finite sum defining the two-variable divided difference of a power. -/
def thetaLower [Semiring R] (n : ℕ) (f g : R) : R :=
  ∑ j ∈ range n, f ^ (n - 1 - j) * g ^ j

section CommSemiring
variable [CommSemiring R] (f g : R) (n : ℕ)

@[simp] theorem thetaLower_zero : thetaLower 0 f g = 0 := by
  simp [thetaLower]

@[simp] theorem thetaLower_one : thetaLower 1 f g = 1 := by
  simp [thetaLower]

theorem thetaLower_geom :
    thetaLower n f g = ∑ j ∈ range n, g ^ j * f ^ (n - 1 - j) := by
  simp only [thetaLower, mul_comm]

theorem thetaLower_map {S : Type*} [CommSemiring S] (φ : R →+* S) :
    φ (thetaLower n f g) = thetaLower n (φ f) (φ g) := by
  simp [thetaLower, map_sum]

theorem thetaLower_symm : thetaLower n f g = thetaLower n g f := by
  simp only [thetaLower_geom]
  exact geom_sum₂_comm g f n

theorem thetaLower_one_right_eq_geom :
    thetaLower n f 1 = ∑ j ∈ range n, f ^ j := by
  rw [thetaLower_symm]
  simp [thetaLower]

/-- First-order recurrence with the new pure power at the left endpoint. -/
theorem thetaLower_succ_left :
    thetaLower (n + 1) f g = g ^ n + f * thetaLower n f g := by
  rw [thetaLower_geom, Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  rw [add_comm, thetaLower_geom, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [show n - j = n - 1 - j + 1 by omega, pow_succ]
  ring

/-- The symmetric first-order recurrence. -/
theorem thetaLower_succ_right :
    thetaLower (n + 1) f g = f ^ n + g * thetaLower n f g := by
  rw [thetaLower_symm, thetaLower_succ_left, thetaLower_symm g f n]

@[simp] theorem thetaLower_two : thetaLower 2 f g = f + g := by
  simp [thetaLower_succ_right]

theorem thetaLower_self : thetaLower n f f = n * f ^ (n - 1) := by
  simpa only [thetaLower_geom] using geom_sum₂_self f n

@[simp] theorem thetaLower_one_one : thetaLower n (1 : R) 1 = n := by
  simp [thetaLower_self]

end CommSemiring

section CommRing
variable [CommRing R] (f g : R) (n : ℕ)

/-- Polynomial form of `(f^n-g^n)/(f-g)`, valid also when `f=g`. -/
theorem sub_mul_thetaLower :
    (f - g) * thetaLower n f g = f ^ n - g ^ n := by
  rw [thetaLower_geom, mul_comm]
  have h := geom_sum₂_mul g f n
  linear_combination -h

theorem thetaLower_mul_sub :
    thetaLower n f g * (f - g) = f ^ n - g ^ n := by
  rw [mul_comm, sub_mul_thetaLower]

/-- The continuant recurrence of the constant tridiagonal part. -/
theorem thetaLower_recurrence :
    thetaLower (n + 2) f g =
      (f + g) * thetaLower (n + 1) f g - f * g * thetaLower n f g := by
  rw [show n + 2 = (n + 1) + 1 by omega, thetaLower_succ_left,
    thetaLower_succ_left f g n, pow_succ]
  ring

/-- The determinant polynomial for a trailing block with its modified last entry. -/
def chainContinuant (n : ℕ) (f g : R) : R :=
  thetaLower (n + 1) f g - f * g * thetaLower n f g

@[simp] theorem chainContinuant_zero : chainContinuant 0 f g = 1 := by
  simp [chainContinuant]

@[simp] theorem chainContinuant_one : chainContinuant 1 f g = f + g - f * g := by
  simp [chainContinuant]

theorem chainContinuant_map {S : Type*} [CommRing S] (φ : R →+* S) :
    φ (chainContinuant n f g) = chainContinuant n (φ f) (φ g) := by
  simp only [chainContinuant, map_sub, map_mul, thetaLower_map]

@[simp] theorem chainContinuant_one_one : chainContinuant n (1 : R) 1 = 1 := by
  simp [chainContinuant, Nat.cast_add]

@[simp] theorem chainContinuant_one_left (g : R) (n : ℕ) :
    chainContinuant n 1 g = 1 := by
  rw [chainContinuant, thetaLower_succ_right]
  simp

@[simp] theorem chainContinuant_one_right (f : R) (n : ℕ) :
    chainContinuant n f 1 = 1 := by
  rw [chainContinuant, thetaLower_succ_left]
  simp

/-- The diagonal continuant used in the one-variable cycle generating series. -/
theorem chainContinuant_self :
    chainContinuant n f f = f ^ n * (((n + 1 : ℕ) : R) - (n : R) * f) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [chainContinuant, thetaLower_self, Nat.add_sub_cancel, Nat.succ_sub_one,
      Nat.cast_add, Nat.cast_succ, Nat.cast_one, pow_succ]
    ring

theorem chainContinuant_map_eq_one_of_left {S : Type*} [CommRing S]
    (φ : R →+* S) (hf : φ f = 1) : φ (chainContinuant n f g) = 1 := by
  rw [chainContinuant_map, hf, chainContinuant_one_left]

/-- In particular the constant-coefficient homomorphism maps the continuant to
one whenever both tree series have constant coefficient one. -/
theorem chainContinuant_map_eq_one {S : Type*} [CommRing S] (φ : R →+* S)
    (hf : φ f = 1) (hg : φ g = 1) : φ (chainContinuant n f g) = 1 := by
  rw [chainContinuant_map, hf, hg, chainContinuant_one_one]

theorem chainContinuant_recurrence :
    chainContinuant (n + 2) f g =
      (f + g) * chainContinuant (n + 1) f g - f * g * chainContinuant n f g := by
  simp only [chainContinuant]
  rw [show n + 2 + 1 = (n + 1) + 2 by omega,
    thetaLower_recurrence f g (n + 1), thetaLower_recurrence f g n]
  ring

/-- The addition identity needed at the diagonal of the tridiagonal Green matrix. -/
theorem chainContinuant_add (m : ℕ) :
    chainContinuant (m + n + 1) f g =
      thetaLower (m + 1) f g * chainContinuant (n + 1) f g -
        f * g * thetaLower m f g * chainContinuant n f g := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simpa only [show 1 + 1 = 2 from rfl, thetaLower_two, thetaLower_one, mul_one,
      show 1 + n + 1 = n + 2 by omega] using chainContinuant_recurrence f g n
  | more m h₀ h₁ =>
    have ht₂ : thetaLower (m + 1 + 1) f g =
        (f + g) * thetaLower (m + 1) f g - f * g * thetaLower m f g := by
      simpa only [Nat.add_assoc] using thetaLower_recurrence f g m
    have ht₃ : thetaLower (m + 2 + 1) f g =
        (f + g) * thetaLower (m + 1 + 1) f g - f * g * thetaLower (m + 1) f g := by
      simpa only [Nat.add_assoc] using thetaLower_recurrence f g (m + 1)
    rw [show m + 2 + n + 1 = (m + n + 1) + 2 by omega,
      chainContinuant_recurrence, show m + n + 1 + 1 = m + 1 + n + 1 by omega,
      h₁, h₀]
    simp only [ht₃, ht₂]
    ring

/-- Divided-difference identity for the determinant polynomial. -/
theorem sub_mul_chainContinuant :
    (f - g) * chainContinuant n f g =
      f ^ (n + 1) * (1 - g) + g ^ (n + 1) * (f - 1) := by
  simp only [chainContinuant]
  have h₁ := sub_mul_thetaLower f g (n + 1)
  have h₀ := sub_mul_thetaLower f g n
  rw [pow_succ, pow_succ] at h₁ ⊢
  linear_combination h₁ - f * g * h₀

/-- Tree equations turn the determinant numerator into the two-variable difference. -/
theorem sub_mul_chainContinuant_of_tree_equation (u v : R)
    (hf : u * f ^ (n + 1) = f - 1)
    (hg : v * g ^ (n + 1) = g - 1) :
    (f - g) * chainContinuant n f g =
      f ^ (n + 1) * g ^ (n + 1) * (u - v) := by
  rw [sub_mul_chainContinuant]
  linear_combination -g ^ (n + 1) * hf + f ^ (n + 1) * hg

end CommRing

end GinibreProducts
