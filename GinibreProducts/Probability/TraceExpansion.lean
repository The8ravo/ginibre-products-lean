/- The generic matrix-path lemmas in this section are adapted from
GaussianIRMFormalization/TraceExpansion.lean (Guangyi Zou, August 2026). -/
import GinibreProducts.Model.Definitions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
set_option autoImplicit false

open scoped BigOperators

namespace GinibreProducts

noncomputable section

/-! # Trace and edge expansions

This file records the finite algebra that precedes Wick's formula.  The
recursive quantity `pathSum M n i j` is the total weight of length-`n` paths
from `i` to `j`.  The recursion is deliberately oriented so that it agrees
definitionally with right multiplication by `M`.
-/

namespace TraceExpansion

variable {Index R : Type*}

section MatrixPaths

variable [Fintype Index] [DecidableEq Index] [Semiring R]

/-- Total weight of all length-`n` directed paths from `i` to `j`.

For `n = 0` the only path is the empty path, whose endpoints must agree.  At
the successor step we sum over the penultimate vertex. -/
def pathSum (M : Matrix Index Index R) : ℕ → Index → Index → R
  | 0, i, j => if i = j then 1 else 0
  | n + 1, i, j => ∑ k, pathSum M n i k * M k j

@[simp] theorem pathSum_zero (M : Matrix Index Index R) (i j : Index) :
    pathSum M 0 i j = if i = j then 1 else 0 := rfl

@[simp] theorem pathSum_zero_same (M : Matrix Index Index R) (i : Index) :
    pathSum M 0 i i = 1 := by
  simp [pathSum]

theorem pathSum_zero_of_ne (M : Matrix Index Index R) {i j : Index} (h : i ≠ j) :
    pathSum M 0 i j = 0 := by
  simp [pathSum, h]

@[simp] theorem pathSum_succ (M : Matrix Index Index R) (n : ℕ) (i j : Index) :
    pathSum M (n + 1) i j = ∑ k, pathSum M n i k * M k j := rfl

/-- Weight of a concretely labelled path.  The tuple is stored from the final
vertex backwards: its first entry is the penultimate vertex.  This convention
makes splitting off `Fin.cons` coincide exactly with `pathSum_succ`. -/
def reversedPathWeight (M : Matrix Index Index R) :
    {n : ℕ} → Index → Index → (Fin n → Index) → R
  | 0, i, j, _ => if i = j then 1 else 0
  | _n + 1, i, j, labels =>
      reversedPathWeight M i (labels 0) (Fin.tail labels) * M (labels 0) j

omit [Fintype Index] in
@[simp] theorem reversedPathWeight_zero (M : Matrix Index Index R) (i j : Index)
    (labels : Fin 0 → Index) :
    reversedPathWeight M i j labels = if i = j then 1 else 0 := rfl

omit [Fintype Index] in
@[simp] theorem reversedPathWeight_cons (M : Matrix Index Index R) (n : ℕ)
    (i j k : Index) (labels : Fin n → Index) :
    reversedPathWeight M i j (Fin.cons k labels) =
      reversedPathWeight M i k labels * M k j := by
  simp [reversedPathWeight]

/-- Fully explicit finite-label version of the recursive path sum. -/
theorem pathSum_eq_sum_reversedPathWeight (M : Matrix Index Index R)
    (n : ℕ) (i j : Index) :
    pathSum M n i j =
      ∑ labels : Fin n → Index, reversedPathWeight M i j labels := by
  induction n generalizing i j with
  | zero =>
      simp [pathSum, reversedPathWeight]
  | succ n ih =>
      rw [pathSum_succ]
      simp_rw [ih]
      simp_rw [Finset.sum_mul]
      rw [← Fintype.sum_prod_type']
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Index))
      intro pair
      rcases pair with ⟨k, labels⟩
      change reversedPathWeight M i k labels * M k j =
        reversedPathWeight M i j (Fin.cons k labels)
      exact (reversedPathWeight_cons M n i j k labels).symm

/-- The recursive path sum is exactly the corresponding matrix-power entry. -/
theorem pathSum_eq_pow_apply (M : Matrix Index Index R) (n : ℕ) (i j : Index) :
    pathSum M n i j = (M ^ n) i j := by
  induction n generalizing i j with
  | zero =>
      simp [pathSum, Matrix.one_apply]
  | succ n ih =>
      simp only [pathSum_succ, pow_succ, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [ih i k]

/-- Sum of the weights of all closed length-`n` paths, with the initial label
included in the finite sum. -/
def closedPathSum (M : Matrix Index Index R) (n : ℕ) : R :=
  ∑ i, pathSum M n i i

/-- The trace of a matrix power is the finite sum over closed labelled paths. -/
theorem trace_pow_eq_closedPathSum (M : Matrix Index Index R) (n : ℕ) :
    Matrix.trace (M ^ n) = closedPathSum M n := by
  simp only [Matrix.trace, Matrix.diag_apply, closedPathSum, pathSum_eq_pow_apply]

/-- Expanded form of `trace_pow_eq_closedPathSum`, convenient for rewriting
under an outer expectation or another linear functional. -/
theorem trace_pow_eq_sum_pathSum (M : Matrix Index Index R) (n : ℕ) :
    Matrix.trace (M ^ n) = ∑ i, pathSum M n i i :=
  trace_pow_eq_closedPathSum M n

/-- A trace is a literal finite sum over a starting label and a tuple of the
remaining (reverse-ordered) path labels. -/
theorem trace_pow_eq_sum_reversedPathWeight (M : Matrix Index Index R) (n : ℕ) :
    Matrix.trace (M ^ n) =
      ∑ i, ∑ labels : Fin n → Index, reversedPathWeight M i i labels := by
  rw [trace_pow_eq_sum_pathSum]
  apply Finset.sum_congr rfl
  intro i _
  exact pathSum_eq_sum_reversedPathWeight M n i i

/-- Product-type packaging of the preceding labelled closed-path sum. -/
theorem trace_pow_eq_sum_closedPathLabels (M : Matrix Index Index R) (n : ℕ) :
    Matrix.trace (M ^ n) =
      ∑ labelData : Index × (Fin n → Index),
        reversedPathWeight M labelData.1 labelData.1 labelData.2 := by
  rw [trace_pow_eq_sum_reversedPathWeight]
  exact (Fintype.sum_prod_type'
    (fun i labels => reversedPathWeight M i i labels)).symm
end MatrixPaths

section OrderedMatrices

variable [Fintype Index] [DecidableEq Index] [Semiring R]

/-- Weight of an ordered matrix word along a labelled path. The final
Kronecker delta closes the endpoint without identifying any intermediate labels. -/
def orderedPathWeight : {n : ℕ} → (Fin n → Matrix Index Index R) →
    Index → Index → (Fin n → Index) → R
  | 0, _, i, j, _ => if i = j then 1 else 0
  | _ + 1, A, i, j, labels =>
      A 0 i (labels 0) * orderedPathWeight (Fin.tail A) (labels 0) j (Fin.tail labels)

theorem ordered_product_entry {n : ℕ} (A : Fin n → Matrix Index Index R)
    (i j : Index) :
    (List.ofFn A).prod i j =
      ∑ labels : Fin n → Index, orderedPathWeight A i j labels := by
  induction n generalizing i j with
  | zero => simp [orderedPathWeight, Matrix.one_apply]
  | succ n ih =>
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
      simp_rw [ih]
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Index)).sum_comp
        (fun labels => orderedPathWeight A i j labels)]
      rw [Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, orderedPathWeight, Fin.cons_zero]
      simp only [Finset.mul_sum]
      rfl

/-- Trace expansion for a literal ordered list of matrix factors. -/
theorem trace_list_prod_eq_sum_orderedPathWeight
    (L : List (Matrix Index Index R)) :
    Matrix.trace L.prod =
      ∑ i, ∑ labels : Fin L.length → Index,
        orderedPathWeight (fun a => L.get a) i i labels := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  change L.prod i i = _
  simpa only [List.get_eq_getElem, List.ofFn_getElem] using
    (ordered_product_entry (fun a => L.get a) i i)

theorem trace_ordered_product_eq_sum_closedPathLabels {n : ℕ}
    (A : Fin n → Matrix Index Index R) :
    Matrix.trace (List.ofFn A).prod =
      ∑ labelData : Index × (Fin n → Index),
        orderedPathWeight A labelData.1 labelData.1 labelData.2 := by
  calc
    Matrix.trace (List.ofFn A).prod =
        ∑ i, ∑ labels : Fin n → Index, orderedPathWeight A i i labels := by
      unfold Matrix.trace
      apply Finset.sum_congr rfl
      intro i _
      exact ordered_product_entry A i i
    _ = _ := (Fintype.sum_prod_type'
      (fun i labels => orderedPathWeight A i i labels)).symm

end OrderedMatrices

section ScalarWeights

variable [Fintype Index] [DecidableEq Index] [CommSemiring R]

omit [Fintype Index] in
/-- One scalar per matrix letter factors out with exponent equal to word length. -/
theorem orderedPathWeight_mul_const {n : ℕ} (c : R)
    (A : Fin n → Matrix Index Index R) (i j : Index)
    (labels : Fin n → Index) :
    orderedPathWeight (fun a => Matrix.of (fun u v => c * A a u v)) i j labels =
      c ^ n * orderedPathWeight A i j labels := by
  induction n generalizing i j with
  | zero => simp [orderedPathWeight]
  | succ n ih =>
      simp only [orderedPathWeight, Matrix.of_apply]
      rw [show Fin.tail (fun a => Matrix.of (fun u v => c * A a u v)) =
        (fun a => Matrix.of (fun u v => c * Fin.tail A a u v)) from rfl,
        ih, pow_succ]
      ac_rfl

omit [Fintype Index] in
/-- A recursive path weight is the literal edge product times its endpoint delta. -/
theorem orderedPathWeight_eq_prod {n : ℕ}
    (A : Fin n → Matrix Index Index R) (i j : Index)
    (labels : Fin n → Index) :
    orderedPathWeight A i j labels =
      (∏ t : Fin n, A t ((Fin.cons i labels : Fin (n + 1) → Index) t.castSucc)
        (labels t)) *
        (if (Fin.cons i labels : Fin (n + 1) → Index) (Fin.last n) = j
          then 1 else 0) := by
  induction n generalizing i j with
  | zero => simp [orderedPathWeight]
  | succ n ih =>
      simp only [orderedPathWeight]
      rw [ih, Fin.prod_univ_succ]
      simp only [Fin.cons_self_tail, Fin.castSucc_zero,
        Fin.cons_zero, Fin.castSucc_succ, Fin.cons_succ, Fin.cons_last, mul_assoc]
      rfl

end ScalarWeights

/-! ## The actual ordered Ginibre word

The Boolean flag records a transpose. Its two endpoints are reversed when
the flag is true. No matrix factors are commuted in this construction.
-/

abbrev MatrixLetter (K : ℕ) := Fin K × Bool

/-- The factor word `X₀ ⋯ X_(K-1) X_(K-1)ᵀ ⋯ X₀ᵀ`. -/
def gramLetters (K : ℕ) : List (MatrixLetter K) :=
  List.ofFn (fun a : Fin K => (a, false)) ++
    (List.ofFn (fun a : Fin K => (a, true))).reverse

/-- The literal ordered factor word for the `n`th power of the Gram matrix. -/
def traceLetters (K : ℕ) : ℕ → List (MatrixLetter K)
  | 0 => []
  | n + 1 => gramLetters K ++ traceLetters K n

def letterMatrix (N K : ℕ) (ω : Sample N K) (c : MatrixLetter K) :
    SquareMatrix N :=
  if c.2 then (scaledMatrix N K c.1 ω).transpose
  else scaledMatrix N K c.1 ω

/-- A transposed letter reverses its row and column coordinate. -/
def letterCoordinate {N K : ℕ} (c : MatrixLetter K) (i j : Fin N) :
    Coordinate N K := if c.2 then (c.1, j, i) else (c.1, i, j)

/-- Entry expansion of the source's increasing-index ordered product. -/
theorem productMatrix_eq_coordinateSum (N K : ℕ) (ω : Sample N K)
    (i j : Fin N) :
    productMatrix N K ω i j = (Real.sqrt (N : ℝ))⁻¹ ^ K *
      ∑ labels : Fin K → Fin N,
        orderedPathWeight (fun a => Matrix.of (fun u v => ω (a, u, v))) i j labels := by
  rw [productMatrix, ordered_product_entry]
  change (∑ labels, orderedPathWeight
    (fun a => Matrix.of (fun u v => (Real.sqrt (N : ℝ))⁻¹ *
      (Matrix.of (fun x y => ω (a, x, y))) u v)) i j labels) = _
  simp_rw [orderedPathWeight_mul_const]
  exact (Finset.mul_sum ..).symm

theorem letterMatrix_apply (N K : ℕ) (ω : Sample N K)
    (c : MatrixLetter K) (i j : Fin N) :
    letterMatrix N K ω c i j =
      (Real.sqrt (N : ℝ))⁻¹ * ω (letterCoordinate c i j) := by
  rcases c with ⟨a, b⟩
  cases b <;> rfl

theorem gramLetters_prod (N K : ℕ) (ω : Sample N K) :
    ((gramLetters K).map (letterMatrix N K ω)).prod = gramMatrix N K ω := by
  simp [gramLetters, letterMatrix, gramMatrix, productMatrix,
    Matrix.transpose_list_prod, List.map_ofFn, Function.comp_def]

theorem traceLetters_prod (N K n : ℕ) (ω : Sample N K) :
    ((traceLetters K n).map (letterMatrix N K ω)).prod =
      gramMatrix N K ω ^ n := by
  induction n with
  | zero => simp [traceLetters]
  | succ n ih =>
      simp only [traceLetters, List.map_append, List.prod_append,
        gramLetters_prod, ih]
      exact (pow_succ' (gramMatrix N K ω) n).symm

@[simp] theorem length_gramLetters (K : ℕ) :
    (gramLetters K).length = 2 * K := by
  simp [gramLetters, two_mul]

@[simp] theorem length_traceLetters (K n : ℕ) :
    (traceLetters K n).length = 2 * K * n := by
  induction n with
  | zero => simp [traceLetters]
  | succ n ih =>
      simp [traceLetters, ih, Nat.mul_succ, Nat.add_comm]

/-- Every summand is a product of exactly `2*K*n` Gaussian coordinates,
with a terminal Kronecker delta. Repeated coordinates are deliberately retained. -/
def coordinateWordWeight (N K n : ℕ) (ω : Sample N K)
    (labelData : Fin N × (Fin (traceLetters K n).length → Fin N)) : ℝ :=
  orderedPathWeight
    (fun a => Matrix.of (fun i j =>
      ω (letterCoordinate ((traceLetters K n).get a) i j)))
    labelData.1 labelData.1 labelData.2

/-- Exact finite expansion of the actual ordered real Ginibre trace.
This identity is purely algebraic and precedes Wick contraction. -/
theorem trace_pow_eq_coordinateWordSum (N K n : ℕ) (ω : Sample N K) :
    Matrix.trace (gramMatrix N K ω ^ n) =
      (Real.sqrt (N : ℝ))⁻¹ ^ (2 * K * n) *
        ∑ labelData : Fin N × (Fin (traceLetters K n).length → Fin N),
          coordinateWordWeight N K n ω labelData := by
  let A : Fin (traceLetters K n).length → SquareMatrix N :=
    fun a => letterMatrix N K ω ((traceLetters K n).get a)
  have hword : (List.ofFn A).prod = gramMatrix N K ω ^ n := by
    simpa only [A, List.get_eq_getElem, List.ofFn_getElem_eq_map] using
      traceLetters_prod N K n ω
  rw [← hword, trace_ordered_product_eq_sum_closedPathLabels]
  have hA : A = fun a => Matrix.of (fun i j => (Real.sqrt (N : ℝ))⁻¹ *
      (Matrix.of (fun u v =>
        ω (letterCoordinate ((traceLetters K n).get a) u v))) i j) := by
    funext a i j
    exact letterMatrix_apply N K ω _ i j
  rw [hA]
  simp_rw [orderedPathWeight_mul_const]
  rw [← Finset.mul_sum]
  conv_lhs => arg 1; rw [length_traceLetters]
  rfl

/-- The source normalization is retained explicitly in the finite word expansion. -/
theorem normalizedTrace_eq_coordinateWordSum (N K n : ℕ) (ω : Sample N K) :
    normalizedTrace N K n ω =
      ((lambda K)⁻¹ ^ n * (Real.sqrt (N : ℝ))⁻¹ ^ (2 * K * n)) *
        ∑ labelData : Fin N × (Fin (traceLetters K n).length → Fin N),
          coordinateWordWeight N K n ω labelData := by
  unfold normalizedTrace
  rw [trace_pow_eq_coordinateWordSum]
  exact (mul_assoc _ _ _).symm

theorem mixedTraceIntegrand_eq_coordinateWordSums {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (ω : Sample N K) :
    mixedTraceIntegrand N K n ω =
      ∏ j, (((lambda K)⁻¹ ^ n j *
        (Real.sqrt (N : ℝ))⁻¹ ^ (2 * K * n j)) *
          ∑ labelData : Fin N × (Fin (traceLetters K (n j)).length → Fin N),
            coordinateWordWeight N K (n j) ω labelData) := by
  unfold mixedTraceIntegrand
  simp_rw [normalizedTrace_eq_coordinateWordSum]

/-- Fully expanded finite sum for a product of normalized traces. -/
theorem mixedTraceIntegrand_eq_sum_coordinateMonomials {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (ω : Sample N K) :
    mixedTraceIntegrand N K n ω =
      (∏ j, ((lambda K)⁻¹ ^ n j *
        (Real.sqrt (N : ℝ))⁻¹ ^ (2 * K * n j))) *
        ∑ labels : ∀ j : Fin s,
            Fin N × (Fin (traceLetters K (n j)).length → Fin N),
          ∏ j, coordinateWordWeight N K (n j) ω (labels j) := by
  rw [mixedTraceIntegrand_eq_coordinateWordSums, Finset.prod_mul_distrib,
    Fintype.prod_sum]

end TraceExpansion
end
end GinibreProducts
