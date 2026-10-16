import GinibreProducts.Series.GradedFiniteProducts
import GinibreProducts.Series.BivariateChain

/-!
# Finite products with two actual grades

The two independent allocations retain both component grades. Applying the
proved univariate allocation formula in each formal variable counts their
actual dependent products, with no supplied generating-function identity.
-/

set_option autoImplicit false
open scoped BigOperators

universe u v

namespace GinibreProducts.Series.GradedFiniteProducts
noncomputable section

variable {α : Type u} [Fintype α]

/-- Finite product coefficients retain two independent grade allocations. -/
theorem bivariateCoeff_prod_eq_sum_allocations {R : Type*} [CommSemiring R]
    (f : α → BivariateSeries R) (N M : ℕ) :
    bivariateCoeff N M (∏ a, f a) =
      ∑ d : TotalAllocation α N, ∑ e : TotalAllocation α M,
        ∏ a, bivariateCoeff (d.val a) (e.val a) (f a) := by
  classical
  calc
    bivariateCoeff N M (∏ a, f a) =
        PowerSeries.coeff M
          (∑ d : TotalAllocation α N, ∏ a, PowerSeries.coeff (d.val a) (f a)) :=
      congrArg (fun A : PowerSeries R => PowerSeries.coeff M A)
        (coeff_prod_eq_sum_allocations f N)
    _ = ∑ d : TotalAllocation α N,
        PowerSeries.coeff M (∏ a, PowerSeries.coeff (d.val a) (f a)) :=
      map_sum _ _ _
    _ = ∑ d : TotalAllocation α N, ∑ e : TotalAllocation α M,
        ∏ a, bivariateCoeff (d.val a) (e.val a) (f a) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact coeff_prod_eq_sum_allocations
        (fun a => PowerSeries.coeff (d.val a) (f a)) M

/-- Actual factor data with two separately prescribed total grades. -/
abbrev TotalBigrade (T : α → ℕ → ℕ → Type v) (N M : ℕ) :=
  Sigma fun d : TotalAllocation α N =>
    Sigma fun e : TotalAllocation α M => (a : α) → T a (d.val a) (e.val a)

instance finiteTotalBigrade (T : α → ℕ → ℕ → Type v)
    [∀ a m n, Finite (T a m n)] (N M : ℕ) : Finite (TotalBigrade T N M) := by
  classical
  letI (a : α) (m n : ℕ) : Fintype (T a m n) := Fintype.ofFinite _
  letI : Fintype (TotalBigrade T N M) := by
    unfold TotalBigrade
    infer_instance
  exact Finite.of_fintype _

noncomputable instance fintypeTotalBigrade (T : α → ℕ → ℕ → Type v)
    [∀ a m n, Finite (T a m n)] (N M : ℕ) : Fintype (TotalBigrade T N M) :=
  Fintype.ofFinite _

/-- The bivariate series defined from actual grade-by-grade cardinalities. -/
def bigradeSeries (T : α → ℕ → ℕ → Type v) (a : α) : BivariateSeries ℕ :=
  PowerSeries.mk fun m => PowerSeries.mk fun n => Nat.card (T a m n)
omit [Fintype α] in

@[simp] theorem coeff_bigradeSeries (T : α → ℕ → ℕ → Type v)
    (a : α) (m n : ℕ) :
    bivariateCoeff m n (bigradeSeries T a) = Nat.card (T a m n) := by
  simp [bivariateCoeff, bigradeSeries]

/-- The cardinal of the literal two-allocation carrier is the coefficient
of the product of its actual factor-cardinality series. -/
theorem card_totalBigrade (T : α → ℕ → ℕ → Type v)
    [∀ a m n, Finite (T a m n)] (N M : ℕ) :
    Nat.card (TotalBigrade T N M) =
      bivariateCoeff N M (∏ a, bigradeSeries T a) := by
  classical
  change Nat.card (Sigma fun d : TotalAllocation α N =>
    Sigma fun e : TotalAllocation α M => (a : α) → T a (d.val a) (e.val a)) = _
  simp only [Nat.card_sigma, Nat.card_pi]
  rw [bivariateCoeff_prod_eq_sum_allocations]
  simp only [coeff_bigradeSeries]

end
end GinibreProducts.Series.GradedFiniteProducts
