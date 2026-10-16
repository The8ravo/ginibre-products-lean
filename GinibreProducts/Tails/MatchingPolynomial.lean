import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite polynomial in the high-defect matching bound

The manuscript's matching polynomial is a product of factors `1 + 2j X`.
This file proves its algebraic recurrence and a coefficient majorant for any
finite list of nonnegative factor weights. The identification of the
coefficient with alternating cycles of two perfect matchings is a separate
combinatorial step and is not assumed here.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Tails

open Polynomial
noncomputable section

/-- The generating polynomial of a finite list of factor weights. -/
def weightedLinearProduct : List ℝ → ℝ[X]
  | [] => 1
  | a :: l => (1 + C a * X) * weightedLinearProduct l

@[simp] theorem weightedLinearProduct_nil : weightedLinearProduct [] = 1 := rfl

@[simp] theorem weightedLinearProduct_cons (a : ℝ) (l : List ℝ) :
    weightedLinearProduct (a :: l) =
      (1 + C a * X) * weightedLinearProduct l := rfl

@[simp] theorem weightedLinearProduct_coeff_zero (l : List ℝ) :
    (weightedLinearProduct l).coeff 0 = 1 := by
  induction l with
  | nil => simp [weightedLinearProduct]
  | cons a l ih => simp [weightedLinearProduct, ih]

theorem weightedLinearProduct_coeff_succ (a : ℝ) (l : List ℝ) (m : ℕ) :
    (weightedLinearProduct (a :: l)).coeff (m + 1) =
      (weightedLinearProduct l).coeff (m + 1) +
        a * (weightedLinearProduct l).coeff m := by
  rw [weightedLinearProduct_cons, add_mul, one_mul, mul_assoc,
    coeff_add, coeff_C_mul, coeff_X_mul]

/-- A finite list contributes no coefficients beyond its length. -/
theorem weightedLinearProduct_coeff_eq_zero_of_length_lt
    (l : List ℝ) (m : ℕ) (hm : l.length < m) :
    (weightedLinearProduct l).coeff m = 0 := by
  induction l generalizing m with
  | nil =>
      cases m with
      | zero => simp at hm
      | succ m => simp [weightedLinearProduct, coeff_one]
  | cons a l ih =>
      cases m with
      | zero => simp at hm
      | succ m =>
          have hlt : l.length < m := Nat.lt_of_succ_lt_succ hm
          have hlt' : l.length < m + 1 := Nat.lt_succ_of_lt hlt
          rw [weightedLinearProduct_coeff_succ, ih (m + 1) hlt', ih m hlt]
          ring

/-- All coefficients are nonnegative when all linear-factor weights are. -/
theorem weightedLinearProduct_coeff_nonneg (l : List ℝ)
    (hl : ∀ a ∈ l, 0 ≤ a) (m : ℕ) :
    0 ≤ (weightedLinearProduct l).coeff m := by
  induction l generalizing m with
  | nil =>
      simp only [weightedLinearProduct]
      by_cases hm : m = 0
      · subst m; simp
      · simp [coeff_one, hm]
  | cons a l ih =>
      have ha : 0 ≤ a := hl a (List.mem_cons_self ..)
      have htail : ∀ b ∈ l, 0 ≤ b :=
        fun b hb => hl b (List.mem_cons_of_mem a hb)
      cases m with
      | zero => simp
      | succ m =>
          rw [weightedLinearProduct_coeff_succ]
          exact add_nonneg (ih htail (m + 1))
            (mul_nonneg ha (ih htail m))

/-- Generic factorial coefficient bound for products of `1 + aX`. -/
theorem weightedLinearProduct_coeff_factorial_bound (l : List ℝ)
    (hl : ∀ a ∈ l, 0 ≤ a) (m : ℕ) :
    (m.factorial : ℝ) * (weightedLinearProduct l).coeff m ≤
      (l.sum : ℝ) ^ m := by
  induction l generalizing m with
  | nil =>
      cases m with
      | zero => norm_num [weightedLinearProduct]
      | succ m => simp [weightedLinearProduct, coeff_one]
  | cons a l ih =>
      have ha : 0 ≤ a := hl a (List.mem_cons_self ..)
      have htail : ∀ b ∈ l, 0 ≤ b :=
        fun b hb => hl b (List.mem_cons_of_mem a hb)
      have hs : 0 ≤ (l.sum : ℝ) :=
        List.sum_nonneg (fun b hb => htail b hb)
      cases m with
      | zero => simp
      | succ m =>
          have hnext := ih htail (m + 1)
          have hprev := ih htail m
          simp only [Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one] at hnext
          have hbinom :
              (l.sum : ℝ) ^ (m + 1) +
                ((m + 1 : ℕ) : ℝ) * (l.sum : ℝ) ^ m * a ≤
                  ((l.sum : ℝ) + a) ^ (m + 1) := by
            simpa [Nat.add_sub_cancel, mul_assoc, mul_comm, mul_left_comm]
              using (pow_add_mul_le_add_pow (a := (l.sum : ℝ)) (b := a)
                hs (by positivity) (m + 1))
          rw [weightedLinearProduct_coeff_succ]
          simp only [List.sum_cons, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one]
          calc
            (((m : ℝ) + 1) * (m.factorial : ℝ)) *
                ((weightedLinearProduct l).coeff (m + 1) +
                  a * (weightedLinearProduct l).coeff m)
                ≤ (l.sum : ℝ) ^ (m + 1) +
                    ((m : ℝ) + 1) * (l.sum : ℝ) ^ m * a := by
                  have hfactorial : 0 ≤ ((m : ℝ) + 1) := by positivity
                  have hweighted :
                      ((m : ℝ) + 1) * (m.factorial : ℝ) *
                          a * (weightedLinearProduct l).coeff m ≤
                        ((m : ℝ) + 1) * (l.sum : ℝ) ^ m * a := by
                    calc
                      _ = (((m : ℝ) + 1) * a) *
                            ((m.factorial : ℝ) *
                              (weightedLinearProduct l).coeff m) := by ring
                      _ ≤ (((m : ℝ) + 1) * a) * (l.sum : ℝ) ^ m :=
                        mul_le_mul_of_nonneg_left hprev (mul_nonneg hfactorial ha)
                      _ = _ := by ring
                  calc
                    _ = (((m : ℝ) + 1) * (m.factorial : ℝ)) *
                          (weightedLinearProduct l).coeff (m + 1) +
                        ((m : ℝ) + 1) * (m.factorial : ℝ) * a *
                          (weightedLinearProduct l).coeff m := by ring
                    _ ≤ (l.sum : ℝ) ^ (m + 1) +
                          ((m : ℝ) + 1) * (l.sum : ℝ) ^ m * a :=
                      add_le_add hnext hweighted
            _ ≤ ((l.sum : ℝ) + a) ^ (m + 1) := by
              simpa only [Nat.cast_add, Nat.cast_one] using hbinom
            _ = (a + (l.sum : ℝ)) ^ (m + 1) := by rw [add_comm]

/-- The manuscript's factors, listed in reverse order so adjoining a new
reference pair is a leading factor in the recursive product. The first weight
is zero, and hence contributes the factor one. -/
def matchingWeights (p : ℕ) : List ℝ :=
  ((List.range p).reverse).map (fun (j : ℕ) => 2 * (j : ℝ))

@[simp] theorem matchingWeights_succ (p : ℕ) :
    matchingWeights (p + 1) = 2 * (p : ℝ) :: matchingWeights p := by
  simp [matchingWeights, List.range_succ]

@[simp] theorem matchingWeights_length (p : ℕ) :
    (matchingWeights p).length = p := by
  simp [matchingWeights]

/-- The explicit product `∏_{j=1}^{p-1}(1+2j X)`. The algebraic definition
does not by itself assert the matching-cycle counting identity. -/
def matchingPolynomial (p : ℕ) : ℝ[X] :=
  weightedLinearProduct (matchingWeights p)

theorem matchingPolynomial_succ (p : ℕ) :
    matchingPolynomial (p + 1) =
      (1 + C (2 * (p : ℝ)) * X) * matchingPolynomial p := by
  simp [matchingPolynomial, matchingWeights, List.range_succ, Nat.cast_mul]

@[simp] theorem matchingPolynomial_zero : matchingPolynomial 0 = 1 := rfl

@[simp] theorem matchingPolynomial_one : matchingPolynomial 1 = 1 := by
  simp [matchingPolynomial, matchingWeights, weightedLinearProduct]

theorem matchingWeights_nonneg (p : ℕ) :
    ∀ a ∈ matchingWeights p, 0 ≤ a := by
  induction p with
  | zero => simp [matchingWeights]
  | succ p ih =>
      intro a ha
      rw [matchingWeights_succ] at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg p)
      · exact ih a ha

theorem matchingWeights_sum (p : ℕ) :
    (matchingWeights p).sum = (p : ℝ) * ((p : ℝ) - 1) := by
  induction p with
  | zero => simp [matchingWeights]
  | succ p ih =>
      rw [matchingWeights_succ, List.sum_cons]
      rw [ih]
      push_cast
      ring

theorem matchingPolynomial_coeff_nonneg (p m : ℕ) :
    0 ≤ (matchingPolynomial p).coeff m :=
  weightedLinearProduct_coeff_nonneg _ (matchingWeights_nonneg p) m

/-- The exact factorial majorant for the polynomial coefficients. -/
theorem matchingPolynomial_coeff_factorial_bound (p m : ℕ) :
    (m.factorial : ℝ) * (matchingPolynomial p).coeff m ≤
      ((p : ℝ) * ((p : ℝ) - 1)) ^ m := by
  simpa only [matchingPolynomial, matchingWeights_sum] using
    weightedLinearProduct_coeff_factorial_bound
      (matchingWeights p) (matchingWeights_nonneg p) m

theorem weightedLinearProduct_eval (l : List ℝ) (z : ℝ) :
    (weightedLinearProduct l).eval z =
      (l.map fun a => 1 + a * z).prod := by
  induction l with
  | nil => simp [weightedLinearProduct]
  | cons a l ih =>
      rw [weightedLinearProduct_cons, eval_mul, ih]
      simp [mul_assoc]

theorem weightedLinearProduct_append (l r : List ℝ) :
    weightedLinearProduct (l ++ r) =
      weightedLinearProduct l * weightedLinearProduct r := by
  induction l with
  | nil => simp [weightedLinearProduct]
  | cons a l ih =>
      simp [weightedLinearProduct, ih, mul_assoc]

/-- Literal evaluation of the product displayed in the manuscript. -/
theorem matchingPolynomial_eval (p : ℕ) (z : ℝ) :
    (matchingPolynomial p).eval z =
      ((List.range p).map fun (j : ℕ) => 1 + 2 * (j : ℝ) * z).prod := by
  unfold matchingPolynomial matchingWeights
  rw [weightedLinearProduct_eval, List.map_map,
    List.map_reverse, List.prod_reverse]
  rfl

/-- Factor weights repeated once for each freely summed transition. -/
def repeatedMatchingWeights (p : ℕ) : ℕ → List ℝ
  | 0 => []
  | q + 1 => matchingWeights p ++ repeatedMatchingWeights p q

theorem repeatedMatchingWeights_length (p q : ℕ) :
    (repeatedMatchingWeights p q).length = q * p := by
  induction q with
  | zero => simp [repeatedMatchingWeights]
  | succ q ih =>
      simpa [repeatedMatchingWeights, ih, Nat.succ_mul, Nat.add_comm]

theorem repeatedMatchingWeights_nonneg (p q : ℕ) :
    ∀ a ∈ repeatedMatchingWeights p q, 0 ≤ a := by
  induction q with
  | zero => simp [repeatedMatchingWeights]
  | succ q ih =>
      intro a ha
      simp only [repeatedMatchingWeights, List.mem_append] at ha
      rcases ha with ha | ha
      · exact matchingWeights_nonneg p a ha
      · exact ih a ha

theorem repeatedMatchingWeights_sum (p q : ℕ) :
    (repeatedMatchingWeights p q).sum =
      (q : ℝ) * ((p : ℝ) * ((p : ℝ) - 1)) := by
  induction q with
  | zero => simp [repeatedMatchingWeights]
  | succ q ih =>
      simp only [repeatedMatchingWeights, List.sum_append,
        matchingWeights_sum, ih]
      push_cast
      ring

theorem repeatedMatchingWeights_polynomial (p q : ℕ) :
    weightedLinearProduct (repeatedMatchingWeights p q) =
      (matchingPolynomial p) ^ q := by
  induction q with
  | zero => simp [repeatedMatchingWeights]
  | succ q ih =>
      calc
        weightedLinearProduct (repeatedMatchingWeights p (q + 1)) =
            weightedLinearProduct (matchingWeights p) *
              weightedLinearProduct (repeatedMatchingWeights p q) := by
          simp [repeatedMatchingWeights, weightedLinearProduct_append]
        _ = matchingPolynomial p * (matchingPolynomial p) ^ q := by
          rw [ih]
          rfl
        _ = (matchingPolynomial p) ^ (q + 1) := by
          rw [pow_succ]
          ring

theorem matchingPolynomial_pow_coeff_nonneg (p K m : ℕ) :
    0 ≤ ((matchingPolynomial p) ^ (K + 1)).coeff m := by
  rw [← repeatedMatchingWeights_polynomial p (K + 1)]
  exact weightedLinearProduct_coeff_nonneg _
    (repeatedMatchingWeights_nonneg p (K + 1)) m

/-- Factorial majorant for every coefficient of the released-chain
polynomial `P_p^(K+1)`. -/
theorem matchingPolynomial_pow_coeff_factorial_bound (p K m : ℕ) :
    (m.factorial : ℝ) * ((matchingPolynomial p) ^ (K + 1)).coeff m ≤
      (((K + 1 : ℕ) : ℝ) * ((p : ℝ) * ((p : ℝ) - 1))) ^ m := by
  simpa only [repeatedMatchingWeights_polynomial,
    repeatedMatchingWeights_sum] using
    weightedLinearProduct_coeff_factorial_bound
      (repeatedMatchingWeights p (K + 1))
      (repeatedMatchingWeights_nonneg p (K + 1)) m

theorem matchingPolynomial_pow_coeff_le (p K m : ℕ) :
    ((matchingPolynomial p) ^ (K + 1)).coeff m ≤
      ((((K + 1 : ℕ) : ℝ) * ((p : ℝ) * ((p : ℝ) - 1))) ^ m) /
        (m.factorial : ℝ) := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))).2
  simpa [mul_comm] using matchingPolynomial_pow_coeff_factorial_bound p K m

/-- The released-chain polynomial has finite support, allowing tail sums
to be taken over finite ranges before any asymptotic estimate. -/
theorem matchingPolynomial_pow_coeff_eq_zero_of_large
    (p K m : ℕ) (hm : (K + 1) * p < m) :
    ((matchingPolynomial p) ^ (K + 1)).coeff m = 0 := by
  rw [← repeatedMatchingWeights_polynomial p (K + 1)]
  exact weightedLinearProduct_coeff_eq_zero_of_length_lt
    _ _ (by simpa only [repeatedMatchingWeights_length] using hm)

@[simp] theorem matchingPolynomial_one_pow_coeff_pos_eq_zero
    (K m : ℕ) (hm : 0 < m) :
    ((matchingPolynomial 1) ^ (K + 1)).coeff m = 0 := by
  simp [matchingPolynomial_one, coeff_one, Nat.ne_of_gt hm]

/-- Successively sum a transition polynomial over freely chosen next states. -/
def chainPolynomial {S : Type*} [Fintype S]
    (w : S → S → ℝ[X]) : ℕ → S → ℝ[X]
  | 0, _ => 1
  | m + 1, x => ∑ y, w x y * chainPolynomial w m y

/-- A constant transition row sum yields a power of that row sum. This is the
finite summation step after the final boundary matching is released. -/
theorem chainPolynomial_eq_pow {S : Type*} [Fintype S]
    (w : S → S → ℝ[X]) (P : ℝ[X])
    (hrow : ∀ x, ∑ y, w x y = P) (m : ℕ) (x : S) :
    chainPolynomial w m x = P ^ m := by
  induction m generalizing x with
  | zero => simp [chainPolynomial]
  | succ m ih =>
      simp only [chainPolynomial, ih, ← Finset.sum_mul]
      rw [hrow]
      rw [pow_succ]
      ring

end
end GinibreProducts.Tails
