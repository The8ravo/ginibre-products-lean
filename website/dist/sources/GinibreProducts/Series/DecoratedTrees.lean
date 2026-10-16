import GinibreProducts.Series.FussCatalan
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite ordered trees and forests

`OrderedTree K n` stores a finite plane tree with exactly `n` internal vertices,
each with `K+1` ordered children.  Its data are recursive child trees together
with their sizes; its definition does not use a Fuss--Catalan number.  An
`OrderedForest K d n` is a tuple of `d` such trees with total size `n`.

The cardinal series of these finite objects is proved equal to the already
constructed solution of `F = 1 + X * F^(K+1)`.  Applying these tree data to the
manuscript's periodic colored contour still requires the explicit contour/spine
bijection; this file does not identify that separate combinatorial class by fiat.
-/

noncomputable section

namespace GinibreProducts
namespace Trees

open Finset PowerSeries

/-- The sizes of an ordered tuple of `d` trees with total size `n`. -/
abbrev SizeAllocation (d n : ℕ) :=
  ↥(Finset.finsuppAntidiag (Finset.range d) n)

theorem sizeAllocation_le {d n : ℕ} (a : SizeAllocation d n) (i : Fin d) :
    a.val i.val ≤ n := by
  have ha := (Finset.mem_finsuppAntidiag.mp a.property).1
  have hi : a.val i.val ≤ ∑ j ∈ Finset.range d, a.val j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (a.val j))
      (Finset.mem_range.mpr i.isLt)
  simpa only [ha] using hi

/-- A finite full plane tree, indexed by its number of internal vertices.
The `0` object is a leaf.  A positive object stores the ordered `K+1` children.
-/
def OrderedTree (K : ℕ) : ℕ → Type
  | 0 => PUnit
  | n + 1 => Sigma fun a : SizeAllocation (K + 1) n =>
      ((i : Fin (K + 1)) → OrderedTree K (a.val i.val))
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (sizeAllocation_le a i)

/-- Finiteness is obtained recursively from the finite child-size allocations. -/
def orderedTreeFintype (K : ℕ) : (n : ℕ) → Fintype (OrderedTree K n)
  | 0 => by rw [OrderedTree]; infer_instance
  | n + 1 => by
      rw [OrderedTree]
      letI (a : SizeAllocation (K + 1) n) (i : Fin (K + 1)) :
          Fintype (OrderedTree K (a.val i.val)) := orderedTreeFintype K (a.val i.val)
      infer_instance
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (sizeAllocation_le a i)

instance (K n : ℕ) : Fintype (OrderedTree K n) := orderedTreeFintype K n

/-- Ordered forests store every child separately, even if two trees coincide. -/
abbrev OrderedForest (K d n : ℕ) :=
  Sigma fun a : SizeAllocation d n => ((i : Fin d) → OrderedTree K (a.val i.val))

/-- The unique leaf. -/
def leaf (K : ℕ) : OrderedTree K 0 := by
  rw [OrderedTree]
  exact PUnit.unit

/-- Attach `K+1` ordered child trees below a new internal root. -/
def node {K n : ℕ} (a : SizeAllocation (K + 1) n)
    (children : (i : Fin (K + 1)) → OrderedTree K (a.val i.val)) :
    OrderedTree K (n + 1) := by
  rw [OrderedTree]
  exact ⟨a, children⟩

/-- Cutting at the root is an actual inverse equivalence. -/
def rootDecomposition (K n : ℕ) :
    OrderedTree K (n + 1) ≃ OrderedForest K (K + 1) n := by
  unfold OrderedForest
  rw [OrderedTree]

/-- Number of finite ordered trees; independent of the formal-series definition. -/
def orderedTreeCount (K n : ℕ) := Fintype.card (OrderedTree K n)

/-- Number of finite ordered forests. -/
def orderedForestCount (K d n : ℕ) := Fintype.card (OrderedForest K d n)

@[simp] theorem orderedTreeCount_zero (K : ℕ) : orderedTreeCount K 0 = 1 := by
  simp [orderedTreeCount, OrderedTree]

theorem orderedForestCount_eq_sum (K d n : ℕ) :
    orderedForestCount K d n =
      ∑ a : SizeAllocation d n, ∏ i : Fin d, orderedTreeCount K (a.val i.val) := by
  unfold orderedForestCount OrderedForest
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro a ha
  exact Fintype.card_pi

theorem orderedTreeCount_succ (K n : ℕ) :
    orderedTreeCount K (n + 1) = orderedForestCount K (K + 1) n :=
  Fintype.card_congr (rootDecomposition K n)

/-- The sizes recorded at the root account for every internal vertex once. -/
theorem root_child_size_sum {K n : ℕ} (a : SizeAllocation (K + 1) n) :
    (∑ i : Fin (K + 1), a.val i.val) = n := by
  rw [Fin.sum_univ_eq_sum_range]
  exact (Finset.mem_finsuppAntidiag.mp a.property).1

/-- The ordinary cardinal generating series of the finite tree objects. -/
def orderedTreeSeries (K : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk (orderedTreeCount K)

@[simp] theorem coeff_orderedTreeSeries (K n : ℕ) :
    coeff n (orderedTreeSeries K) = orderedTreeCount K n := by
  simp [orderedTreeSeries]

theorem orderedForestCount_eq_coeff (K d n : ℕ) :
    orderedForestCount K d n = coeff n (orderedTreeSeries K ^ d) := by
  rw [orderedForestCount_eq_sum, coeff_pow]
  simp only [coeff_orderedTreeSeries]
  calc
    (∑ a : SizeAllocation d n, ∏ i : Fin d, orderedTreeCount K (a.val i.val)) =
        ∑ a : SizeAllocation d n,
          ∏ i ∈ Finset.range d, orderedTreeCount K (a.val i) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Fin.prod_univ_eq_prod_range (fun i => orderedTreeCount K (a.val i)) d
    _ = _ := Finset.sum_coe_sort
      (Finset.finsuppAntidiag (Finset.range d) n)
      (fun a : ℕ →₀ ℕ => ∏ i ∈ Finset.range d, orderedTreeCount K (a i))

theorem orderedTreeSeries_equation (K : ℕ) :
    orderedTreeSeries K = 1 + X * orderedTreeSeries K ^ (K + 1) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n =>
      simp only [coeff_orderedTreeSeries, map_add, coeff_one,
        Nat.succ_ne_zero, if_false, zero_add, coeff_succ_X_mul]
      rw [orderedTreeCount_succ, orderedForestCount_eq_coeff]

/-- The equality follows from the proved root decomposition and uniqueness. -/
theorem orderedTreeSeries_eq_fussCatalanSeries (K : ℕ) :
    orderedTreeSeries K = fussCatalanSeries K :=
  fussCatalanSeries_equation_unique K (orderedTreeSeries_equation K)
    (fussCatalanSeries_equation K)

theorem orderedTreeCount_eq_fussCatalanCoefficient (K n : ℕ) :
    orderedTreeCount K n = fussCatalanCoefficient K n := by
  simpa using congrArg (coeff n) (orderedTreeSeries_eq_fussCatalanSeries K)

/-- Independently chosen trees at the `d` exposed corners give a power of `F`.
Corner positions are a `Fin d` tuple, so repeated vertices do not merge choices.
-/
theorem orderedForestCount_eq_fussCatalanCoeff (K d n : ℕ) :
    orderedForestCount K d n = coeff n (fussCatalanSeries K ^ d) := by
  rw [orderedForestCount_eq_coeff, orderedTreeSeries_eq_fussCatalanSeries]

end Trees
end GinibreProducts
