import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Rooted cyclic words and matrix traces

Every function `Fin r → I` is a literal word with its root fixed at zero.
The next letter is specified by `finRotate r`, so the last edge closes back
to the root.  Repeated letters and periodic functions are allowed.  The sum
runs over these functions without a quotient by rotations or division by an
orbit size.

The diagonal-times-block specialization separates the weight of each lower
turn from the weight of the following block.  Identifying these words with
cut Wick objects is a separate geometric construction.
-/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

open scoped BigOperators

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommSemiring R]

/-- The literal product around a rooted cyclic word, including its closing
edge.  No aperiodicity or distinct-letter condition is imposed. -/
def rootedCycleWordWeight (A : Matrix I I R) {r : ℕ} (w : Fin r → I) : R :=
  ∏ t : Fin r, A (w t) (w (finRotate r t))
omit [Fintype I] [DecidableEq I] in

@[simp] theorem rootedCycleWordWeight_one
    (A : Matrix I I R) (w : Fin 1 → I) :
    rootedCycleWordWeight A w = A (w 0) (w 0) := by
  simp [rootedCycleWordWeight]

/-- A path with `n` intermediate letters and fixed endpoints has `n+1`
edges.  This auxiliary product also handles an empty intermediate word. -/
private def cycleOpenPathWeight (A : Matrix I I R) (n : ℕ)
    (w : Fin n → I) (i j : I) : R :=
  ∏ t : Fin (n + 1),
    A ((Fin.cons i w : Fin (n + 1) → I) t)
      ((Fin.snoc w j : Fin (n + 1) → I) t)
omit [Fintype I] [DecidableEq I] in

private theorem cycleOpenPathWeight_cons (A : Matrix I I R) (n : ℕ)
    (w : Fin n → I) (i k j : I) :
    cycleOpenPathWeight A (n + 1) (Fin.cons k w) i j =
      A i k * cycleOpenPathWeight A n w k j := by
  unfold cycleOpenPathWeight
  rw [← Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private theorem matrix_pow_succ_apply_eq_word_sum
    (A : Matrix I I R) (n : ℕ) :
    ∀ i j : I, (A ^ (n + 1)) i j =
      ∑ w : Fin n → I, cycleOpenPathWeight A n w i j := by
  induction n with
  | zero =>
      intro i j
      simp [cycleOpenPathWeight, Fin.snoc_zero]
  | succ n ih =>
      intro i j
      calc
        (A ^ (n + 1 + 1)) i j =
            ∑ k : I, A i k * (A ^ (n + 1)) k j := by
          rw [pow_succ', Matrix.mul_apply]
        _ = ∑ k : I, ∑ w : Fin n → I,
            cycleOpenPathWeight A (n + 1) (Fin.cons k w) i j := by
          simp_rw [ih, Finset.mul_sum, cycleOpenPathWeight_cons]
        _ = ∑ p : I × (Fin n → I),
            cycleOpenPathWeight A (n + 1) (Fin.cons p.1 p.2) i j := by
          rw [Fintype.sum_prod_type]
        _ = ∑ w : Fin (n + 1) → I,
            cycleOpenPathWeight A (n + 1) w i j := by
          exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => I))
            _ _ (fun _ => rfl)
omit [Fintype I] [DecidableEq I] in

private theorem cycleOpenPathWeight_close (A : Matrix I I R) (n : ℕ)
    (w : Fin (n + 1) → I) :
    cycleOpenPathWeight A n (Fin.tail w) (w 0) (w 0) =
      rootedCycleWordWeight A w := by
  simp only [cycleOpenPathWeight, rootedCycleWordWeight,
    Fin.snoc_eq_cons_rotate, Fin.cons_self_tail]

/-- A trace is the sum of all literal rooted words of the given positive
length.  In particular, periodic words are retained without any quotient. -/
theorem matrix_trace_pow_eq_sum_rootedCycleWords
    (A : Matrix I I R) (r : ℕ) (hr : 0 < r) :
    Matrix.trace (A ^ r) =
      ∑ w : Fin r → I, rootedCycleWordWeight A w := by
  cases r with
  | zero => exact (Nat.lt_irrefl 0 hr).elim
  | succ n =>
      change (∑ i : I, (A ^ (n + 1)) i i) = _
      calc
        (∑ i : I, (A ^ (n + 1)) i i) =
            ∑ i : I, ∑ w : Fin n → I, cycleOpenPathWeight A n w i i := by
          simp_rw [matrix_pow_succ_apply_eq_word_sum]
        _ = ∑ p : I × (Fin n → I), cycleOpenPathWeight A n p.2 p.1 p.1 := by
          rw [Fintype.sum_prod_type]
        _ = ∑ w : Fin (n + 1) → I, rootedCycleWordWeight A w := by
          apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => I))
          rintro ⟨i, w⟩
          change cycleOpenPathWeight A n w i i =
            rootedCycleWordWeight A (Fin.cons i w)
          simpa only [Fin.cons_zero, Fin.tail_cons] using
            (cycleOpenPathWeight_close A n (Fin.cons i w))

/-- The product for a diagonal turn followed by one block keeps the two
local factors visible at every rooted letter. -/
theorem rootedCycleWordWeight_diagonal_mul
    (d : I → R) (B : Matrix I I R) {r : ℕ} (w : Fin r → I) :
    rootedCycleWordWeight (Matrix.diagonal d * B) w =
      ∏ t : Fin r, d (w t) * B (w t) (w (finRotate r t)) := by
  simp only [rootedCycleWordWeight, Matrix.diagonal_mul]

/-- The actual `D B` trace expansion for a diagonal turning matrix.  The
same root and successor are used by the turn and block factors. -/
theorem matrix_trace_diagonal_mul_pow_eq_sum_rootedCycleWords
    (d : I → R) (B : Matrix I I R) (r : ℕ) (hr : 0 < r) :
    Matrix.trace ((Matrix.diagonal d * B) ^ r) =
      ∑ w : Fin r → I,
        ∏ t : Fin r, d (w t) * B (w t) (w (finRotate r t)) := by
  rw [matrix_trace_pow_eq_sum_rootedCycleWords (Matrix.diagonal d * B) r hr]
  apply Finset.sum_congr rfl
  intro w hw
  exact rootedCycleWordWeight_diagonal_mul d B w

omit [DecidableEq I] in
/-- Relabeling every letter by an equivalence preserves the full rooted
word sum.  This applies in particular to the reversal of the color indices. -/
theorem sum_rootedCycleWords_relabel
    {J : Type*} [Fintype J] [DecidableEq J]
    (e : I ≃ J) (A : Matrix J J R) (r : ℕ) :
    (∑ w : Fin r → I,
      rootedCycleWordWeight (fun i j => A (e i) (e j)) w) =
        ∑ w : Fin r → J, rootedCycleWordWeight A w := by
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin r)) e)
  intro w
  rfl

omit [DecidableEq I] in

/-- The rooted letters may use any equivalent finite color index set;
the matrix coordinates are then obtained by the literal relabeling `e`. -/
theorem matrix_trace_pow_eq_sum_rootedCycleWords_relabel
    {J : Type*} [Fintype J] [DecidableEq J]
    (e : I ≃ J) (A : Matrix J J R) (r : ℕ) (hr : 0 < r) :
    Matrix.trace (A ^ r) =
      ∑ w : Fin r → I,
        rootedCycleWordWeight (fun i j => A (e i) (e j)) w := by
  rw [matrix_trace_pow_eq_sum_rootedCycleWords A r hr]
  exact (sum_rootedCycleWords_relabel e A r).symm

end

end GinibreProducts
