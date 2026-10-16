import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite products of actual graded carriers

An allocation records the grade of every factor and its prescribed total.
Every coordinate is bounded by that total, so the allocation type is finite.
The actual dependent product over each allocation is counted by the
coefficient of the product of the grade-cardinality series.
-/

set_option autoImplicit false
open scoped BigOperators

universe u v

namespace GinibreProducts.Series.GradedFiniteProducts
noncomputable section

/-- Actual grade allocations over an arbitrary finite factor set. -/
abbrev TotalAllocation (α : Type u) [Fintype α] (N : ℕ) :=
  {d : α → ℕ // (∑ a, d a) = N}

variable {α : Type u} [Fintype α]

theorem allocation_le {N : ℕ} (d : TotalAllocation α N) (a : α) :
    d.val a ≤ N := by
  classical
  calc
    d.val a ≤ ∑ b, d.val b :=
      Finset.single_le_sum (fun b _ => Nat.zero_le (d.val b)) (Finset.mem_univ a)
    _ = N := d.property

/-- Each actual allocation is a function into a finite coordinate box. -/
def allocationBoundedEmbedding (N : ℕ) :
    TotalAllocation α N ↪ (α → Fin (N + 1)) where
  toFun d a := ⟨d.val a, Nat.lt_succ_of_le (allocation_le d a)⟩
  inj' := by
    intro d e h
    apply Subtype.ext
    funext a
    exact congrArg Fin.val (congrFun h a)

instance finiteTotalAllocation (N : ℕ) : Finite (TotalAllocation α N) :=
  Finite.of_injective (allocationBoundedEmbedding (α := α) N)
    (allocationBoundedEmbedding (α := α) N).injective

noncomputable instance fintypeTotalAllocation (N : ℕ) : Fintype (TotalAllocation α N) :=
  Fintype.ofFinite _

/-- The explicit equivalence with the finite Cauchy-product allocation set. -/
def allocationEquivFinsupp [DecidableEq α] (N : ℕ) :
    TotalAllocation α N ≃
      {d : α →₀ ℕ // d ∈ Finset.finsuppAntidiag Finset.univ N} where
  toFun d := ⟨Finsupp.equivFunOnFinite.symm d.val,
    Finset.mem_finsuppAntidiag.mpr ⟨by
      change (∑ a, d.val a) = N
      exact d.property, Finset.subset_univ _⟩⟩
  invFun d := ⟨d.val, (Finset.mem_finsuppAntidiag.mp d.property).1⟩
  left_inv d := by
    apply Subtype.ext
    rfl
  right_inv d := by
    apply Subtype.ext
    exact Finsupp.equivFunOnFinite.symm_apply_apply d.val

@[simp] theorem allocationEquivFinsupp_apply [DecidableEq α] (N : ℕ)
    (d : TotalAllocation α N) (a : α) :
    (allocationEquivFinsupp N d).val a = d.val a := rfl

/-- The finite product coefficient indexed by the actual total allocations. -/
theorem coeff_prod_eq_sum_allocations {R : Type*} [CommSemiring R]
    (f : α → PowerSeries R) (N : ℕ) :
    PowerSeries.coeff N (∏ a, f a) =
      ∑ d : TotalAllocation α N, ∏ a, PowerSeries.coeff (d.val a) (f a) := by
  classical
  calc
    PowerSeries.coeff N (∏ a, f a) =
        ∑ d ∈ Finset.finsuppAntidiag Finset.univ N,
          ∏ a, PowerSeries.coeff (d a) (f a) :=
      PowerSeries.coeff_prod f N Finset.univ
    _ = ∑ d : {d : α →₀ ℕ // d ∈ Finset.finsuppAntidiag Finset.univ N},
        ∏ a, PowerSeries.coeff (d.val a) (f a) :=
      (Finset.sum_coe_sort (Finset.finsuppAntidiag Finset.univ N)
        (fun d : α →₀ ℕ => ∏ a, PowerSeries.coeff (d a) (f a))).symm
    _ = ∑ d : TotalAllocation α N,
        ∏ a, PowerSeries.coeff (d.val a) (f a) :=
      (Fintype.sum_equiv (allocationEquivFinsupp (α := α) N) _ _ (fun _ => rfl)).symm

/-- A total-grade object stores its allocation and all its actual factors. -/
abbrev TotalGrade (T : α → ℕ → Type v) (N : ℕ) :=
  Sigma fun d : TotalAllocation α N => (a : α) → T a (d.val a)

instance finiteTotalGrade (T : α → ℕ → Type v) [∀ a n, Finite (T a n)] (N : ℕ) :
    Finite (TotalGrade T N) := by
  classical
  letI (a : α) (n : ℕ) : Fintype (T a n) := Fintype.ofFinite _
  letI : Fintype (TotalGrade T N) := by
    unfold TotalGrade
    infer_instance
  exact Finite.of_fintype _

noncomputable instance fintypeTotalGrade (T : α → ℕ → Type v)
    [∀ a n, Finite (T a n)] (N : ℕ) : Fintype (TotalGrade T N) :=
  Fintype.ofFinite _

/-- The series defined from the actual finite carrier in each grade. -/
def gradeSeries (T : α → ℕ → Type v) (a : α) : PowerSeries ℕ :=
  PowerSeries.mk fun n => Nat.card (T a n)
omit [Fintype α] in

@[simp] theorem coeff_gradeSeries (T : α → ℕ → Type v) (a : α) (n : ℕ) :
    PowerSeries.coeff n (gradeSeries T a) = Nat.card (T a n) := by
  simp [gradeSeries]

/-- Actual finite products are counted by the coefficient of their product
series, with no supplied enumeration or generating-function identity. -/
theorem card_totalGrade (T : α → ℕ → Type v) [∀ a n, Finite (T a n)] (N : ℕ) :
    Nat.card (TotalGrade T N) = PowerSeries.coeff N (∏ a, gradeSeries T a) := by
  classical
  change Nat.card (Sigma fun d : TotalAllocation α N => (a : α) → T a (d.val a)) = _
  rw [Nat.card_sigma]
  simp only [Nat.card_pi]
  rw [coeff_prod_eq_sum_allocations]
  simp only [coeff_gradeSeries]

end
end GinibreProducts.Series.GradedFiniteProducts
