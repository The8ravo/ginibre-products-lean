/- Adapted from the generic Gaussian-coordinate proofs in
GaussianIRMFormalization/GaussianWick.lean (Guangyi Zou, August 2026).
The Hermitian specialization is omitted. The finite Measure.pi law matches
the real Ginibre model here. Every result below has a proof. -/

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Probability.Distributions.Gaussian.Real

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace GinibreProducts.Probability

noncomputable section

/-! # Finite complex-valued Wick formula from real Gaussian coordinates

This file proves Wick's formula rather than placing it in a structure field.
The random variables are linear forms in a finite family of independent
standard real Gaussian coordinates. Complex coefficients provide an auxiliary
algebraic interface; the real polynomial specialization at the end is used
for the real matrices in this project.

We use mathlib's Gaussian law, moment-generating function, and finite moments
and develop the required Wick theorem here. We first prove the
one-dimensional moment recurrence, then Gaussian integration by parts for
multivariate polynomials, and finally the full finite recursive pairing
formula.  The last section identifies that algebraic moment functional with
an actual integral over the canonical product Gaussian probability space.
-/

/-! ## One-dimensional Gaussian moments -/

private def standardGaussianMGF (t : ℝ) : ℝ := Real.exp (t ^ 2 / 2)

private theorem deriv_standardGaussianMGF :
    deriv standardGaussianMGF = fun t : ℝ => t * standardGaussianMGF t := by
  funext t
  change deriv (fun s : ℝ => Real.exp (s ^ 2 / 2)) t =
    t * Real.exp (t ^ 2 / 2)
  rw [_root_.deriv_exp (by fun_prop)]
  simp only [deriv_div_const, differentiableAt_fun_id, Nat.cast_ofNat,
    deriv_fun_pow, Nat.add_one_sub_one, pow_one, deriv_id'', mul_one]
  ring

private theorem iteratedDeriv_standardGaussianMGF_recurrence (n : ℕ) :
    iteratedDeriv (n + 2) standardGaussianMGF 0 =
      (n + 1 : ℝ) * iteratedDeriv n standardGaussianMGF 0 := by
  rw [show n + 2 = (n + 1) + 1 by omega, iteratedDeriv_succ']
  rw [deriv_standardGaussianMGF]
  change iteratedDeriv (n + 1) (id * standardGaussianMGF) 0 = _
  rw [iteratedDeriv_mul (n := n + 1) (by fun_prop)
    (by unfold standardGaussianMGF; fun_prop)]
  rw [Finset.sum_eq_single 1]
  · simp [iteratedDeriv_id]
  · intro b hb hb1
    simp [iteratedDeriv_id, hb1]
  · simp

/-- The standard real Gaussian moments satisfy the integration-by-parts
recurrence `m_(n+2) = (n+1) m_n`. -/
theorem integral_pow_standardGaussian_recurrence (n : ℕ) :
    (∫ x : ℝ, x ^ (n + 2) ∂gaussianReal 0 1) =
      (n + 1 : ℝ) * ∫ x : ℝ, x ^ n ∂gaussianReal 0 1 := by
  have hm (m : ℕ) :
      iteratedDeriv m (mgf (fun x : ℝ => x) (gaussianReal 0 1)) 0 =
        ∫ x : ℝ, x ^ m ∂gaussianReal 0 1 := by
    simpa using iteratedDeriv_mgf_zero
      (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) m
  rw [← hm (n + 2), ← hm n, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
  rw [show (fun t : ℝ => Real.exp (t ^ 2 / 2)) = standardGaussianMGF by rfl]
  exact iteratedDeriv_standardGaussianMGF_recurrence n

/-- The complexification of the standard real Gaussian moment sequence. -/
def standardRealMoment (n : ℕ) : ℂ :=
  ((∫ x : ℝ, x ^ n ∂gaussianReal 0 1 : ℝ) : ℂ)

@[simp] theorem standardRealMoment_zero : standardRealMoment 0 = 1 := by
  simp [standardRealMoment]

@[simp] theorem standardRealMoment_one : standardRealMoment 1 = 0 := by
  simp [standardRealMoment]

theorem standardRealMoment_add_two (n : ℕ) :
    standardRealMoment (n + 2) = (n + 1 : ℂ) * standardRealMoment n := by
  simp only [standardRealMoment, integral_pow_standardGaussian_recurrence]
  push_cast
  rfl

theorem standardRealMoment_succ (n : ℕ) :
    standardRealMoment (n + 1) = (n : ℂ) * standardRealMoment (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
      simpa [Nat.succ_eq_add_one, Nat.add_assoc] using
        standardRealMoment_add_two n

/-! ## Algebraic moment functional and integration by parts -/

/-- Algebraic expectation of a multivariate polynomial under independent
standard real Gaussians. -/
def gaussianPolynomialMoment {Coord : Type*} [Fintype Coord]
    (P : MvPolynomial Coord ℂ) : ℂ :=
  (AddMonoidAlgebra.coeff P).sum fun s a =>
    a * ∏ c : Coord, standardRealMoment (s c)

@[simp] theorem gaussianPolynomialMoment_zero
    {Coord : Type*} [Fintype Coord] :
    gaussianPolynomialMoment (0 : MvPolynomial Coord ℂ) = 0 := by
  simp [gaussianPolynomialMoment]

@[simp] theorem gaussianPolynomialMoment_add
    {Coord : Type*} [Fintype Coord] (P Q : MvPolynomial Coord ℂ) :
    gaussianPolynomialMoment (P + Q) =
      gaussianPolynomialMoment P + gaussianPolynomialMoment Q := by
  classical
  simp [gaussianPolynomialMoment, Finsupp.sum_add_index, add_mul]

@[simp] theorem gaussianPolynomialMoment_monomial
    {Coord : Type*} [Fintype Coord] (s : Coord →₀ ℕ) (a : ℂ) :
    gaussianPolynomialMoment (MvPolynomial.monomial s a) =
      a * ∏ c : Coord, standardRealMoment (s c) := by
  classical
  simp [gaussianPolynomialMoment]

@[simp] theorem gaussianPolynomialMoment_C
    {Coord : Type*} [Fintype Coord] (a : ℂ) :
    gaussianPolynomialMoment (MvPolynomial.C a : MvPolynomial Coord ℂ) = a := by
  classical
  rw [MvPolynomial.C_apply, gaussianPolynomialMoment_monomial]
  simp

@[simp] theorem gaussianPolynomialMoment_one
    {Coord : Type*} [Fintype Coord] :
    gaussianPolynomialMoment (1 : MvPolynomial Coord ℂ) = 1 := by
  rw [← MvPolynomial.C_1, gaussianPolynomialMoment_C]

@[simp] theorem gaussianPolynomialMoment_smul
    {Coord : Type*} [Fintype Coord] (a : ℂ)
    (P : MvPolynomial Coord ℂ) :
    gaussianPolynomialMoment (a • P) = a * gaussianPolynomialMoment P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [smul_add, hP, hQ, mul_add]
  | monomial s b => simp [MvPolynomial.smul_monomial, mul_assoc]

@[simp] theorem gaussianPolynomialMoment_C_mul
    {Coord : Type*} [Fintype Coord] (a : ℂ)
    (P : MvPolynomial Coord ℂ) :
    gaussianPolynomialMoment (MvPolynomial.C a * P) =
      a * gaussianPolynomialMoment P := by
  rw [← MvPolynomial.smul_eq_C_mul]
  exact gaussianPolynomialMoment_smul a P

@[simp] theorem gaussianPolynomialMoment_finset_sum
    {Coord A : Type*} [Fintype Coord] (s : Finset A)
    (P : A → MvPolynomial Coord ℂ) :
    gaussianPolynomialMoment (∑ x ∈ s, P x) =
      ∑ x ∈ s, gaussianPolynomialMoment (P x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert, ha, ih]

private theorem prod_standardRealMoment_add_single
    {Coord : Type*} [Fintype Coord] (i : Coord) (s : Coord →₀ ℕ) :
    (∏ c : Coord,
      standardRealMoment (((Finsupp.single i 1 : Coord →₀ ℕ) + s) c)) =
      (s i : ℂ) * ∏ c : Coord,
        standardRealMoment ((s - (Finsupp.single i 1 : Coord →₀ ℕ)) c) := by
  classical
  have hleft := Finset.mul_prod_erase (Finset.univ : Finset Coord)
    (fun c => standardRealMoment
      (((Finsupp.single i 1 : Coord →₀ ℕ) + s) c))
    (Finset.mem_univ i)
  have hright := Finset.mul_prod_erase (Finset.univ : Finset Coord)
    (fun c => standardRealMoment
      ((s - (Finsupp.single i 1 : Coord →₀ ℕ)) c))
    (Finset.mem_univ i)
  rw [← hleft, ← hright]
  have hoff (c : Coord) (hc : c ∈ (Finset.univ : Finset Coord).erase i) :
      c ≠ i := (Finset.mem_erase.mp hc).1
  have hprodLeft :
      (∏ c ∈ (Finset.univ : Finset Coord).erase i,
        standardRealMoment
          (((Finsupp.single i 1 : Coord →₀ ℕ) + s) c)) =
      ∏ c ∈ (Finset.univ : Finset Coord).erase i,
        standardRealMoment (s c) := by
    apply Finset.prod_congr rfl
    intro c hc
    simp [(hoff c hc).symm]
  have hprodRight :
      (∏ c ∈ (Finset.univ : Finset Coord).erase i,
        standardRealMoment
          ((s - (Finsupp.single i 1 : Coord →₀ ℕ)) c)) =
      ∏ c ∈ (Finset.univ : Finset Coord).erase i,
        standardRealMoment (s c) := by
    apply Finset.prod_congr rfl
    intro c hc
    simp [(hoff c hc).symm]
  rw [hprodLeft, hprodRight]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same]
  rw [show 1 + s i = s i + 1 by omega, standardRealMoment_succ]
  have hi : (s - (Finsupp.single i 1 : Coord →₀ ℕ)) i = s i - 1 := by
    simp
  rw [hi]
  ring

/-- Gaussian integration by parts for one coordinate at the algebraic
moment-functional level. -/
theorem gaussianPolynomialMoment_X_mul
    {Coord : Type*} [Fintype Coord] (i : Coord)
    (P : MvPolynomial Coord ℂ) :
    gaussianPolynomialMoment (MvPolynomial.X i * P) =
      gaussianPolynomialMoment (MvPolynomial.pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [mul_add, hP, hQ]
  | monomial s a =>
      simp only [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
        gaussianPolynomialMoment_monomial, MvPolynomial.pderiv_monomial]
      rw [prod_standardRealMoment_add_single]
      ring

@[simp] theorem gaussianPolynomialMoment_X
    {Coord : Type*} [Fintype Coord] (i : Coord) :
    gaussianPolynomialMoment (MvPolynomial.X i : MvPolynomial Coord ℂ) = 0 := by
  simpa using gaussianPolynomialMoment_X_mul
    (Coord := Coord) i (1 : MvPolynomial Coord ℂ)

/-! ## Linear forms and the recursive pairing sum -/

/-- A complex-valued linear form, represented as a polynomial in real
Gaussian coordinates. -/
def gaussianLinearPolynomial {Coord : Type*} [Fintype Coord]
    (a : Coord → ℂ) : MvPolynomial Coord ℂ :=
  ∑ i : Coord, MvPolynomial.C (a i) * MvPolynomial.X i

/-- The bilinear (not sesquilinear) covariance of two coefficient vectors.
It equals `E[(Σ a_i X_i)(Σ b_i X_i)]`. -/
def gaussianBilinearCovariance {Coord : Type*} [Fintype Coord]
    (a b : Coord → ℂ) : ℂ :=
  ∑ i : Coord, a i * b i

/-- Directional derivative associated with a coefficient vector. -/
def gaussianDirectionalDeriv {Coord : Type*} [Fintype Coord]
    (a : Coord → ℂ) (P : MvPolynomial Coord ℂ) :
    MvPolynomial Coord ℂ :=
  ∑ i : Coord, MvPolynomial.C (a i) * MvPolynomial.pderiv i P

/-- Integration by parts for a complex-valued linear form. -/
theorem gaussianPolynomialMoment_linear_mul
    {Coord : Type*} [Fintype Coord] (a : Coord → ℂ)
    (P : MvPolynomial Coord ℂ) :
    gaussianPolynomialMoment (gaussianLinearPolynomial a * P) =
      gaussianPolynomialMoment (gaussianDirectionalDeriv a P) := by
  classical
  unfold gaussianLinearPolynomial gaussianDirectionalDeriv
  rw [Finset.sum_mul, gaussianPolynomialMoment_finset_sum,
    gaussianPolynomialMoment_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, gaussianPolynomialMoment_C_mul,
    gaussianPolynomialMoment_X_mul, gaussianPolynomialMoment_C_mul]

@[simp] theorem gaussianDirectionalDeriv_one
    {Coord : Type*} [Fintype Coord] (a : Coord → ℂ) :
    gaussianDirectionalDeriv a 1 = 0 := by
  simp [gaussianDirectionalDeriv]

private theorem sum_C_mul_pi_single
    {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
    (b : Coord → ℂ) (x : Coord) :
    (∑ y : Coord,
        MvPolynomial.C (b y) *
          ((Pi.single x (1 : MvPolynomial Coord ℂ) :
              Coord → MvPolynomial Coord ℂ) y)) =
      MvPolynomial.C (b x) := by
  classical
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    simp [hyx]
  · simp

@[simp] theorem gaussianDirectionalDeriv_linear
    {Coord : Type*} [Fintype Coord] (a b : Coord → ℂ) :
    gaussianDirectionalDeriv a (gaussianLinearPolynomial b) =
      MvPolynomial.C (gaussianBilinearCovariance a b) := by
  classical
  unfold gaussianDirectionalDeriv gaussianLinearPolynomial
  simp only [map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]
  simp_rw [sum_C_mul_pi_single]
  simp [gaussianBilinearCovariance]

theorem gaussianDirectionalDeriv_mul
    {Coord : Type*} [Fintype Coord] (a : Coord → ℂ)
    (P Q : MvPolynomial Coord ℂ) :
    gaussianDirectionalDeriv a (P * Q) =
      P * gaussianDirectionalDeriv a Q +
        Q * gaussianDirectionalDeriv a P := by
  classical
  unfold gaussianDirectionalDeriv
  simp only [Derivation.leibniz, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gaussianDirectionalDeriv_finset_prod
    {Coord A : Type*} [Fintype Coord] [DecidableEq A]
    (a : Coord → ℂ) (s : Finset A)
    (P : A → MvPolynomial Coord ℂ) :
    gaussianDirectionalDeriv a (∏ x ∈ s, P x) =
      ∑ x ∈ s,
        gaussianDirectionalDeriv a (P x) *
          ∏ y ∈ s.erase x, P y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, gaussianDirectionalDeriv_mul, ih]
      rw [Finset.sum_insert hx]
      simp only [Finset.erase_insert, hx, not_false_eq_true]
      rw [Finset.mul_sum]
      rw [add_comm (∑ y ∈ s,
        P x * (gaussianDirectionalDeriv a (P y) *
          ∏ z ∈ s.erase y, P z))]
      apply congrArg₂ (fun u v => u + v)
      · ring
      · apply Finset.sum_congr rfl
        intro y hy
        have hyx : y ≠ x := fun h => hx (h ▸ hy)
        rw [Finset.erase_insert_of_ne hyx.symm, Finset.prod_insert]
        · ring
        · intro hmem
          exact hx (Finset.erase_subset _ _ hmem)

theorem gaussianDirectionalDeriv_fintype_prod
    {Coord A : Type*} [Fintype Coord] [Fintype A] [DecidableEq A]
    (a : Coord → ℂ) (P : A → MvPolynomial Coord ℂ) :
    gaussianDirectionalDeriv a (∏ x : A, P x) =
      ∑ x : A,
        gaussianDirectionalDeriv a (P x) *
          ∏ y ∈ (Finset.univ : Finset A).erase x, P y := by
  simpa using gaussianDirectionalDeriv_finset_prod a Finset.univ P

/-- The standard `swap` parametrization enumerates all elements of
`Fin (n+1)` except the selected element `r`. -/
theorem prod_swap_zero_succ_eq_prod_erase
    {M : Type*} [CommMonoid M] (n : ℕ) (r : Fin (n + 1))
    (P : Fin (n + 1) → M) :
    (∏ x : Fin n, P (Equiv.swap 0 r x.succ)) =
      ∏ y ∈ (Finset.univ : Finset (Fin (n + 1))).erase r, P y := by
  classical
  apply Finset.prod_bij (fun x _ => Equiv.swap 0 r x.succ)
  · intro x _
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h
    have hh := congrArg (Equiv.swap 0 r) h
    have hx0 : x.succ = 0 := by
      rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at hh
      exact hh
    exact Fin.succ_ne_zero x hx0
  · intro x _ y _ hxy
    exact Fin.succ_injective _ ((Equiv.swap 0 r).injective hxy)
  · intro y hy
    have hyr : y ≠ r := (Finset.mem_erase.mp hy).1
    have hz0 : Equiv.swap 0 r y ≠ 0 := by
      intro h
      have hh := congrArg (Equiv.swap 0 r) h
      exact hyr (by simpa using hh)
    let x : Fin n := (Equiv.swap 0 r y).pred hz0
    refine ⟨x, Finset.mem_univ _, ?_⟩
    dsimp [x]
    rw [Fin.succ_pred]
    exact Equiv.swap_apply_self 0 r y
  · intro x _
    rfl

/-- Recursive enumeration of all pair contractions.  At a nonempty list of
slots it pairs slot `0` with one of the other slots, deletes the chosen two
slots, and recurses.  Consequently odd orders evaluate to zero without a
separate parity convention. -/
def recursiveWickSum {A : Type*} (covariance : A → A → ℂ) :
    (n : ℕ) → (Fin n → A) → ℂ
  | 0, _ => 1
  | 1, _ => 0
  | n + 2, f =>
      ∑ r : Fin (n + 1), covariance (f 0) (f r.succ) *
        recursiveWickSum covariance n
          (fun x => f (Fin.succ (Equiv.swap 0 r x.succ)))

@[simp] theorem recursiveWickSum_zero
    {A : Type*} (covariance : A → A → ℂ) (f : Fin 0 → A) :
    recursiveWickSum covariance 0 f = 1 := rfl

@[simp] theorem recursiveWickSum_one
    {A : Type*} (covariance : A → A → ℂ) (f : Fin 1 → A) :
    recursiveWickSum covariance 1 f = 0 := rfl

@[simp] theorem recursiveWickSum_add_two
    {A : Type*} (covariance : A → A → ℂ) (n : ℕ)
    (f : Fin (n + 2) → A) :
    recursiveWickSum covariance (n + 2) f =
      ∑ r : Fin (n + 1), covariance (f 0) (f r.succ) *
        recursiveWickSum covariance n
          (fun x => f (Fin.succ (Equiv.swap 0 r x.succ))) := rfl

/-- Wick sums are functorial under a covariance-preserving map.  This lets a
matrix-entry model identify its coefficient covariance with the paper's
directed-edge covariance kernel once, before invoking the analytic theorem. -/
theorem recursiveWickSum_map
    {A B : Type*} (covA : A → A → ℂ) (covB : B → B → ℂ)
    (g : A → B) (hcov : ∀ x y, covB (g x) (g y) = covA x y) :
    ∀ (n : ℕ) (f : Fin n → A),
      recursiveWickSum covB n (fun t => g (f t)) =
        recursiveWickSum covA n f
  | 0, f => rfl
  | 1, f => rfl
  | n + 2, f => by
      rw [recursiveWickSum_add_two, recursiveWickSum_add_two]
      apply Finset.sum_congr rfl
      intro r _
      rw [hcov, recursiveWickSum_map covA covB g hcov n]

/-- A recursive Wick sum with an odd number of slots vanishes. -/
theorem recursiveWickSum_eq_zero_of_odd
    {A : Type*} (covariance : A → A → ℂ) :
    ∀ (n : ℕ) (f : Fin n → A), Odd n →
      recursiveWickSum covariance n f = 0
  | 0, _, hodd => by simp at hodd
  | 1, _ , _ => rfl
  | n + 2, f, hodd => by
      rw [recursiveWickSum_add_two]
      apply Finset.sum_eq_zero
      intro r _
      have hodd' : Odd n := by
        rcases hodd with ⟨k, hk⟩
        refine ⟨k - 1, ?_⟩
        omega
      rw [recursiveWickSum_eq_zero_of_odd covariance n _ hodd', mul_zero]

/-- Every odd recursive Wick sum vanishes, in the parametrization used by
Gaussian mixed moments. -/
theorem recursiveWickSum_odd
    {A : Type*} (covariance : A → A → ℂ) (n : ℕ)
    (f : Fin (2 * n + 1) → A) :
    recursiveWickSum covariance (2 * n + 1) f = 0 := by
  apply recursiveWickSum_eq_zero_of_odd covariance
  exact ⟨n, by omega⟩

/-- One contraction step for products of arbitrary complex-valued linear
forms. -/
theorem gaussianPolynomialMoment_linear_prod_add_two
    {Coord : Type*} [Fintype Coord] (n : ℕ)
    (f : Fin (n + 2) → Coord → ℂ) :
    gaussianPolynomialMoment
        (∏ t : Fin (n + 2), gaussianLinearPolynomial (f t)) =
      ∑ r : Fin (n + 1),
        gaussianBilinearCovariance (f 0) (f r.succ) *
          gaussianPolynomialMoment
            (∏ x : Fin n,
              gaussianLinearPolynomial
                (f (Fin.succ (Equiv.swap 0 r x.succ)))) := by
  classical
  let P : MvPolynomial Coord ℂ :=
    ∏ t : Fin (n + 1), gaussianLinearPolynomial (f t.succ)
  have hprod :
      (∏ t : Fin (n + 2), gaussianLinearPolynomial (f t)) =
        gaussianLinearPolynomial (f 0) * P := by
    simpa [P] using Fin.prod_univ_succ
      (fun t : Fin (n + 2) => gaussianLinearPolynomial (f t))
  rw [hprod, gaussianPolynomialMoment_linear_mul]
  have hderiv :
      gaussianDirectionalDeriv (f 0) P =
        ∑ r : Fin (n + 1),
          MvPolynomial.C
              (gaussianBilinearCovariance (f 0) (f r.succ)) *
            ∏ x : Fin n,
              gaussianLinearPolynomial
                (f (Fin.succ (Equiv.swap 0 r x.succ))) := by
    change gaussianDirectionalDeriv (f 0)
      (∏ t : Fin (n + 1), gaussianLinearPolynomial (f t.succ)) = _
    rw [gaussianDirectionalDeriv_fintype_prod]
    apply Finset.sum_congr rfl
    intro r _
    rw [gaussianDirectionalDeriv_linear]
    congr 1
    exact (prod_swap_zero_succ_eq_prod_erase n r
      (fun y : Fin (n + 1) =>
        gaussianLinearPolynomial (f y.succ))).symm
  rw [hderiv, gaussianPolynomialMoment_finset_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [gaussianPolynomialMoment_C_mul]

/-- Algebraic Isserlis theorem for an arbitrary finite collection of
complex-valued linear forms in independent standard real Gaussians. -/
theorem gaussianPolynomialMoment_linear_wick
    {Coord : Type*} [Fintype Coord] :
    ∀ (n : ℕ) (f : Fin n → Coord → ℂ),
      gaussianPolynomialMoment
          (∏ t : Fin n, gaussianLinearPolynomial (f t)) =
        recursiveWickSum gaussianBilinearCovariance n f
  | 0, f => by simp
  | 1, f => by
      rw [show (∏ t : Fin 1, gaussianLinearPolynomial (f t)) =
        gaussianLinearPolynomial (f 0) by simp]
      unfold gaussianLinearPolynomial
      rw [gaussianPolynomialMoment_finset_sum]
      simp
  | n + 2, f => by
      rw [gaussianPolynomialMoment_linear_prod_add_two,
        recursiveWickSum_add_two]
      apply Finset.sum_congr rfl
      intro r _
      rw [gaussianPolynomialMoment_linear_wick]

/-! ## Identification with an actual product Gaussian probability space -/

/-- Canonical sample space carrying one standard real Gaussian per
coordinate. -/
abbrev FiniteGaussianSample (Coord : Type*) := Coord → ℝ

/-- Canonical product measure of independent standard real Gaussians. -/
def finiteGaussianLaw (Coord : Type*) [Fintype Coord] :
    Measure (FiniteGaussianSample Coord) :=
  Measure.pi (fun _ : Coord => gaussianReal 0 1)

instance finiteGaussianLaw_isProbability
    (Coord : Type*) [Fintype Coord] :
    IsProbabilityMeasure (finiteGaussianLaw Coord) := by
  unfold finiteGaussianLaw
  infer_instance

theorem finiteGaussianLaw_map_coord
    {Coord : Type*} [Fintype Coord] (c : Coord) :
    (finiteGaussianLaw Coord).map
        (fun ω : FiniteGaussianSample Coord => ω c) =
      gaussianReal 0 1 := by
  classical
  simpa [finiteGaussianLaw] using (measurePreserving_eval (fun _ : Coord => gaussianReal 0 1) c).map_eq

theorem finiteGaussianCoords_iIndep
    (Coord : Type*) [Fintype Coord] :
    iIndepFun
      (fun c (w : FiniteGaussianSample Coord) => w c)
      (finiteGaussianLaw Coord) := by
  simpa [finiteGaussianLaw] using
    (iIndepFun_pi
      (μ := fun _ : Coord => gaussianReal 0 1)
      (X := fun (_ : Coord) (x : ℝ) => x)
      (by intro i; fun_prop))

theorem memLp_finiteGaussianCoord
    {Coord : Type*} [Fintype Coord] (c : Coord) (p : ℝ≥0∞)
    (hp : p ≠ ∞) :
    MemLp (fun w : FiniteGaussianSample Coord => w c) p
      (finiteGaussianLaw Coord) := by
  have hLaw : HasLaw
      (fun w : FiniteGaussianSample Coord => w c)
      (gaussianReal 0 1) (finiteGaussianLaw Coord) :=
    ⟨(measurable_pi_apply c).aemeasurable, finiteGaussianLaw_map_coord c⟩
  exact hLaw.hasGaussianLaw.memLp hp

/-- A finite product is integrable when each factor has all finite moments. -/
theorem integrable_fintype_prod_of_all_memLp
    {Coord I : Type*} [Fintype Coord] [Fintype I] [DecidableEq I]
    (g : I → FiniteGaussianSample Coord → ℂ)
    (hg : ∀ i (q : ℝ≥0∞), q ≠ ∞ →
      MemLp (g i) q (finiteGaussianLaw Coord)) :
    Integrable (fun w => ∏ i : I, g i w) (finiteGaussianLaw Coord) := by
  by_cases hm : Fintype.card I = 0
  · letI : IsEmpty I := Fintype.card_eq_zero_iff.mp hm
    simp
  · have hp := MemLp.prod'
      (s := Finset.univ)
      (p := fun _ : I => (Fintype.card I : ℝ≥0∞))
      (f := g)
      (fun i _ => hg i (Fintype.card I) (by simp))
    have hexp :
        (∑ _i : I, ((Fintype.card I : ℝ≥0∞))⁻¹)⁻¹ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [ENNReal.mul_inv_cancel] <;> simp [hm]
    rw [hexp] at hp
    exact memLp_one_iff_integrable.mp hp

theorem integral_complex_coord_power
    {Coord : Type*} [Fintype Coord] (c : Coord) (n : ℕ) :
    ∫ w : FiniteGaussianSample Coord, ((w c : ℝ) : ℂ) ^ n
        ∂finiteGaussianLaw Coord =
      standardRealMoment n := by
  have hLaw : HasLaw
      (fun w : FiniteGaussianSample Coord => w c)
      (gaussianReal 0 1) (finiteGaussianLaw Coord) :=
    ⟨(measurable_pi_apply c).aemeasurable, finiteGaussianLaw_map_coord c⟩
  calc
    ∫ w : FiniteGaussianSample Coord, ((w c : ℝ) : ℂ) ^ n
        ∂finiteGaussianLaw Coord =
        ∫ x : ℝ, (x : ℂ) ^ n ∂gaussianReal 0 1 := by
      simpa [Function.comp_def] using
        hLaw.integral_comp (f := fun x : ℝ => (x : ℂ) ^ n) (by fun_prop)
    _ = ((∫ x : ℝ, x ^ n ∂gaussianReal 0 1 : ℝ) : ℂ) := by
      rw [show (fun x : ℝ => (x : ℂ) ^ n) =
        fun x : ℝ => ((x ^ n : ℝ) : ℂ) by
          funext x
          exact (map_pow Complex.ofRealHom x n).symm]
      exact integral_ofReal
    _ = standardRealMoment n := rfl

theorem integrable_complex_coord_power_product
    {Coord : Type*} [Fintype Coord] (s : Coord →₀ ℕ) :
    Integrable
      (fun w : FiniteGaussianSample Coord =>
        ∏ c : Coord, ((w c : ℝ) : ℂ) ^ s c)
      (finiteGaussianLaw Coord) := by
  classical
  let g : (Sigma fun c : Coord => Fin (s c)) →
      FiniteGaussianSample Coord → ℂ :=
    fun x w => ((w x.1 : ℝ) : ℂ)
  have hg : ∀ x q, q ≠ ∞ →
      MemLp (g x) q (finiteGaussianLaw Coord) := by
    rintro ⟨c, r⟩ q hq
    have hc : MemLp
        (fun w : FiniteGaussianSample Coord => ((w c : ℝ) : ℂ)) q
        (finiteGaussianLaw Coord) :=
      (memLp_finiteGaussianCoord c q hq).ofReal
    refine hc.ae_eq ?_
    exact Filter.Eventually.of_forall fun w => by rfl
  have h := integrable_fintype_prod_of_all_memLp g hg
  simpa [g, Fintype.prod_sigma] using h

theorem integral_complex_coord_power_product
    {Coord : Type*} [Fintype Coord] (s : Coord →₀ ℕ) :
    ∫ w : FiniteGaussianSample Coord,
        ∏ c : Coord, ((w c : ℝ) : ℂ) ^ s c
        ∂finiteGaussianLaw Coord =
      ∏ c : Coord, standardRealMoment (s c) := by
  have h := (finiteGaussianCoords_iIndep Coord).integral_fun_prod_comp
    (f := fun c (x : ℝ) => (x : ℂ) ^ s c)
    (fun c => (measurable_pi_apply c).aemeasurable)
    (by intro c; fun_prop)
  simpa [integral_complex_coord_power] using h

/-- Evaluation of a multivariate polynomial on the canonical Gaussian
sample. -/
def evalFiniteGaussianPolynomial
    {Coord : Type*} [Fintype Coord] (P : MvPolynomial Coord ℂ) :
    FiniteGaussianSample Coord → ℂ :=
  fun w => MvPolynomial.eval (fun c => ((w c : ℝ) : ℂ)) P

@[simp] theorem evalFiniteGaussianPolynomial_add
    {Coord : Type*} [Fintype Coord] (P Q : MvPolynomial Coord ℂ) :
    evalFiniteGaussianPolynomial (P + Q) =
      evalFiniteGaussianPolynomial P + evalFiniteGaussianPolynomial Q := by
  funext w
  simp [evalFiniteGaussianPolynomial]

@[simp] theorem evalFiniteGaussianPolynomial_mul
    {Coord : Type*} [Fintype Coord] (P Q : MvPolynomial Coord ℂ) :
    evalFiniteGaussianPolynomial (P * Q) =
      evalFiniteGaussianPolynomial P * evalFiniteGaussianPolynomial Q := by
  funext w
  simp [evalFiniteGaussianPolynomial]

@[simp] theorem evalFiniteGaussianPolynomial_fintype_prod
    {Coord I : Type*} [Fintype Coord] [Fintype I]
    (P : I → MvPolynomial Coord ℂ) :
    evalFiniteGaussianPolynomial (∏ i : I, P i) =
      fun w => ∏ i : I, evalFiniteGaussianPolynomial (P i) w := by
  funext w
  simp [evalFiniteGaussianPolynomial]

theorem evalFiniteGaussianPolynomial_monomial
    {Coord : Type*} [Fintype Coord] (s : Coord →₀ ℕ) (a : ℂ) :
    evalFiniteGaussianPolynomial (MvPolynomial.monomial s a) =
      fun w => a * ∏ c : Coord, ((w c : ℝ) : ℂ) ^ s c := by
  funext w
  rw [evalFiniteGaussianPolynomial, MvPolynomial.eval_monomial]
  congr 1
  exact Finsupp.prod_fintype s
    (fun c n => (((w c : ℝ) : ℂ) ^ n)) (by intro c; simp)

theorem integrable_evalFiniteGaussianPolynomial
    {Coord : Type*} [Fintype Coord] (P : MvPolynomial Coord ℂ) :
    Integrable (evalFiniteGaussianPolynomial P) (finiteGaussianLaw Coord) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
      rw [evalFiniteGaussianPolynomial_add]
      exact hP.add hQ
  | monomial s a =>
      rw [evalFiniteGaussianPolynomial_monomial]
      exact (integrable_complex_coord_power_product s).const_mul a

/-- The algebraic moment functional is the actual integral on the canonical
product Gaussian probability space. -/
theorem integral_evalFiniteGaussianPolynomial
    {Coord : Type*} [Fintype Coord] (P : MvPolynomial Coord ℂ) :
    ∫ w, evalFiniteGaussianPolynomial P w ∂finiteGaussianLaw Coord =
      gaussianPolynomialMoment P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
      rw [evalFiniteGaussianPolynomial_add]
      change (∫ w, evalFiniteGaussianPolynomial P w +
        evalFiniteGaussianPolynomial Q w ∂finiteGaussianLaw Coord) = _
      rw [integral_add (integrable_evalFiniteGaussianPolynomial P)
        (integrable_evalFiniteGaussianPolynomial Q),
        gaussianPolynomialMoment_add, hP, hQ]
  | monomial s a =>
      rw [evalFiniteGaussianPolynomial_monomial, integral_const_mul,
        integral_complex_coord_power_product,
        gaussianPolynomialMoment_monomial]

/-- The random linear form corresponding to a coefficient vector. -/
def finiteGaussianLinearForm
    {Coord : Type*} [Fintype Coord] (a : Coord → ℂ) :
    FiniteGaussianSample Coord → ℂ :=
  fun w => ∑ c : Coord, a c * (w c : ℂ)

@[simp] theorem evalFiniteGaussianPolynomial_linear
    {Coord : Type*} [Fintype Coord] (a : Coord → ℂ) :
    evalFiniteGaussianPolynomial (gaussianLinearPolynomial a) =
      finiteGaussianLinearForm a := by
  funext w
  simp [evalFiniteGaussianPolynomial, gaussianLinearPolynomial,
    finiteGaussianLinearForm]

/-- Actual finite-dimensional complex-valued Wick/Isserlis formula.  No
probabilistic assumption is hidden: the probability law is explicitly the
product of standard real Gaussian measures. -/
theorem integral_finiteGaussianLinearForms_wick
    {Coord : Type*} [Fintype Coord] (n : ℕ)
    (f : Fin n → Coord → ℂ) :
    ∫ w : FiniteGaussianSample Coord,
        ∏ t : Fin n, finiteGaussianLinearForm (f t) w
        ∂finiteGaussianLaw Coord =
      recursiveWickSum gaussianBilinearCovariance n f := by
  let P : MvPolynomial Coord ℂ :=
    ∏ t : Fin n, gaussianLinearPolynomial (f t)
  have heval :
      evalFiniteGaussianPolynomial P =
        fun w => ∏ t : Fin n, finiteGaussianLinearForm (f t) w := by
    funext w
    simp [P]
  rw [← heval, integral_evalFiniteGaussianPolynomial]
  exact gaussianPolynomialMoment_linear_wick n f

/-- Entry-labelled form of the Wick theorem.  If the coefficient vectors
have covariance `targetCov`, the answer is the recursive matching sum using
exactly that target kernel. -/
theorem integral_finiteGaussianLinearForms_wick_of_covariance
    {Coord : Type*} [Fintype Coord] (n : ℕ)
    (f : Fin n → Coord → ℂ) (targetCov : Fin n → Fin n → ℂ)
    (hcov : ∀ u v,
      gaussianBilinearCovariance (f u) (f v) = targetCov u v) :
    ∫ w : FiniteGaussianSample Coord,
        ∏ t : Fin n, finiteGaussianLinearForm (f t) w
        ∂finiteGaussianLaw Coord =
      recursiveWickSum targetCov n id := by
  rw [integral_finiteGaussianLinearForms_wick]
  have hmap := recursiveWickSum_map targetCov
    gaussianBilinearCovariance f hcov n id
  simpa using hmap

/-- Odd moments of complex-valued linear forms vanish. -/
theorem integral_finiteGaussianLinearForms_odd
    {Coord : Type*} [Fintype Coord] (n : ℕ)
    (f : Fin (2 * n + 1) → Coord → ℂ) :
    ∫ w : FiniteGaussianSample Coord,
        ∏ t : Fin (2 * n + 1), finiteGaussianLinearForm (f t) w
        ∂finiteGaussianLaw Coord = 0 := by
  rw [integral_finiteGaussianLinearForms_wick,
    recursiveWickSum_odd]

/-- Every Wick monomial in the preceding theorem is integrable. -/
theorem integrable_finiteGaussianLinearForms
    {Coord : Type*} [Fintype Coord] (n : ℕ)
    (f : Fin n → Coord → ℂ) :
    Integrable
      (fun w : FiniteGaussianSample Coord =>
        ∏ t : Fin n, finiteGaussianLinearForm (f t) w)
      (finiteGaussianLaw Coord) := by
  let P : MvPolynomial Coord ℂ :=
    ∏ t : Fin n, gaussianLinearPolynomial (f t)
  have heval :
      evalFiniteGaussianPolynomial P =
        fun w => ∏ t : Fin n, finiteGaussianLinearForm (f t) w := by
    funext w
    simp [P]
  rw [← heval]
  exact integrable_evalFiniteGaussianPolynomial P

theorem gaussianBilinearCovariance_swap
    {Coord : Type*} [Fintype Coord] (a b : Coord → ℂ) :
    gaussianBilinearCovariance a b = gaussianBilinearCovariance b a := by
  simp only [gaussianBilinearCovariance, mul_comm]

/-- Evaluate a real polynomial on the canonical real Gaussian sample. -/
def evalRealGaussianPolynomial
    {Coord : Type*} [Fintype Coord] (P : MvPolynomial Coord ℝ) :
    FiniteGaussianSample Coord → ℝ := fun w => MvPolynomial.eval w P

theorem ofReal_evalRealGaussianPolynomial
    {Coord : Type*} [Fintype Coord] (P : MvPolynomial Coord ℝ)
    (w : FiniteGaussianSample Coord) :
    (evalRealGaussianPolynomial P w : ℂ) =
      evalFiniteGaussianPolynomial (P.map Complex.ofRealHom) w := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalRealGaussianPolynomial, evalFiniteGaussianPolynomial]
  | add P Q hP hQ =>
      simp [evalRealGaussianPolynomial, evalFiniteGaussianPolynomial] at hP hQ ⊢
      rw [hP, hQ]
  | mul_X P c hP =>
      simp [evalRealGaussianPolynomial, evalFiniteGaussianPolynomial] at hP ⊢
      simp [hP]

/-- Every polynomial in finitely many standard real Gaussian coordinates
is integrable. This includes all matrix trace products in this project. -/
theorem integrable_evalRealGaussianPolynomial
    {Coord : Type*} [Fintype Coord] (P : MvPolynomial Coord ℝ) :
    Integrable (evalRealGaussianPolynomial P) (finiteGaussianLaw Coord) := by
  have h := (integrable_evalFiniteGaussianPolynomial
    (P.map Complex.ofRealHom)).re
  apply h.congr
  exact Filter.Eventually.of_forall fun w => by
    change (evalFiniteGaussianPolynomial (P.map Complex.ofRealHom) w).re =
      evalRealGaussianPolynomial P w
    rw [← ofReal_evalRealGaussianPolynomial]
    simp

/-- The real polynomial expectation agrees with the explicit algebraic
Gaussian moment functional proved above. -/
theorem integral_evalRealGaussianPolynomial
    {Coord : Type*} [Fintype Coord] (P : MvPolynomial Coord ℝ) :
    (∫ w, evalRealGaussianPolynomial P w ∂finiteGaussianLaw Coord) =
      (gaussianPolynomialMoment (P.map Complex.ofRealHom)).re := by
  have heval : (fun w : FiniteGaussianSample Coord =>
      (evalRealGaussianPolynomial P w : ℂ)) =
      evalFiniteGaussianPolynomial (P.map Complex.ofRealHom) := by
    funext w
    exact ofReal_evalRealGaussianPolynomial P w
  rw [← integral_evalFiniteGaussianPolynomial, ← heval]
  change (∫ w, evalRealGaussianPolynomial P w ∂finiteGaussianLaw Coord) =
    (∫ w, (evalRealGaussianPolynomial P w : ℂ) ∂finiteGaussianLaw Coord).re
  rw [integral_complex_ofReal]
  rfl

end
end GinibreProducts.Probability


