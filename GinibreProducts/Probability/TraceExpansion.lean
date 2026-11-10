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

The ordered matrix product is expanded over independent vertex labels, with
a terminal equality closing each trace.
-/

namespace TraceExpansion

variable {Index R : Type*}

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

/-- Fully expanded finite sum for a product of normalized traces. -/
theorem mixedTraceIntegrand_eq_sum_coordinateMonomials {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (ω : Sample N K) :
    mixedTraceIntegrand N K n ω =
      (∏ j, ((lambda K)⁻¹ ^ n j *
        (Real.sqrt (N : ℝ))⁻¹ ^ (2 * K * n j))) *
        ∑ labels : ∀ j : Fin s,
            Fin N × (Fin (traceLetters K (n j)).length → Fin N),
          ∏ j, coordinateWordWeight N K (n j) ω (labels j) := by
  unfold mixedTraceIntegrand
  simp_rw [normalizedTrace_eq_coordinateWordSum]
  rw [Finset.prod_mul_distrib, Fintype.prod_sum]

end TraceExpansion
end
end GinibreProducts
