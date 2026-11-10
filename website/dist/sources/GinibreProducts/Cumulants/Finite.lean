import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite moment--cumulant algebra

This file concerns arbitrary finite families of scalars. It does not assume or
prove that Gaussian Wick diagrams factor over their connected components. The
last theorem identifies cumulants with connected weights only **after** that
factorization is independently supplied.

The uniqueness argument adapts the earlier
`GaussianIRMFormalization/Cumulants.lean` development. The recursive construction
and its inverse partition identity are proved here from finite subset induction.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Cumulants

noncomputable section

/-- Product of weights over the nonempty blocks of a finite partition. -/
def partitionProduct {ι R : Type*} [DecidableEq ι] [CommMonoid R]
    {t : Finset ι} (blockWeight : Finset ι → R) (P : Finpartition t) : R :=
  ∏ B ∈ P.parts, blockWeight B

/-- Sum of block products over all finite set partitions. -/
def partitionSum {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (blockWeight : Finset ι → R) (t : Finset ι) : R :=
  ∑ P : Finpartition t, partitionProduct blockWeight P

/-- The finite partition relation defining joint cumulants from joint moments. -/
def SatisfiesMomentCumulantRelation {ι R : Type*} [DecidableEq ι]
    [CommSemiring R] (moment cumulant : Finset ι → R) : Prop :=
  ∀ t : Finset ι, moment t = partitionSum cumulant t

@[simp]
theorem partitionProduct_indiscrete {ι R : Type*} [DecidableEq ι] [CommMonoid R]
    (w : Finset ι → R) {t : Finset ι} (ht : t.Nonempty) :
    partitionProduct w (Finpartition.indiscrete ht.ne_empty) = w t := by
  simp [partitionProduct]

@[simp]
theorem partitionSum_empty {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (w : Finset ι → R) : partitionSum w ∅ = 1 := by
  letI : Unique (Finpartition (∅ : Finset ι)) :=
    inferInstanceAs (Unique (Finpartition (⊥ : Finset ι)))
  have hp : (default : Finpartition (∅ : Finset ι)).parts = ∅ :=
    Finpartition.parts_eq_empty_iff.mpr rfl
  simp [partitionSum, partitionProduct, hp]

/-- Every block in a nontrivial partition is a strict subset. -/
theorem ssubset_of_mem_parts_of_ne_indiscrete {ι : Type*} [DecidableEq ι]
    {t : Finset ι} (ht : t.Nonempty) (P : Finpartition t)
    (hP : P ≠ Finpartition.indiscrete ht.ne_empty)
    {B : Finset ι} (hB : B ∈ P.parts) : B ⊂ t := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨P.subset hB, ?_⟩
  rintro rfl
  apply hP
  exact Finpartition.ext (by
    rw [Finpartition.indiscrete_parts, Finset.eq_singleton_iff_unique_mem]
    exact ⟨hB, fun _ hC => P.disjoint.eq_of_le hC hB (P.ne_bot hC) (P.le hC)⟩)

/-- The one-block term and the sum over every other partition. -/
theorem partitionSum_eq_self_add {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (w : Finset ι → R) {t : Finset ι} (ht : t.Nonempty) :
    partitionSum w t = w t +
      ∑ P : {P : Finpartition t // P ≠ Finpartition.indiscrete ht.ne_empty},
        partitionProduct w P.1 := by
  rw [partitionSum, Fintype.sum_eq_add_sum_subtype_ne _ (Finpartition.indiscrete ht.ne_empty),
    partitionProduct_indiscrete w ht]

/-- On nonempty sets, the finite partition relation determines all cumulants
uniquely. Additive cancellation is sufficient; no division is required. -/
theorem momentCumulant_unique_nonempty
    {ι R : Type*} [DecidableEq ι] [CommSemiring R] [IsRightCancelAdd R]
    {moment kappa lambda : Finset ι → R}
    (hk : SatisfiesMomentCumulantRelation moment kappa)
    (hl : SatisfiesMomentCumulantRelation moment lambda) :
    ∀ t : Finset ι, t.Nonempty → kappa t = lambda t := by
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro ht
    have hprod (P : {P : Finpartition t // P ≠ Finpartition.indiscrete ht.ne_empty}) :
        partitionProduct kappa P.1 = partitionProduct lambda P.1 :=
      Finset.prod_congr rfl fun B hB => ih B
        (ssubset_of_mem_parts_of_ne_indiscrete ht P.1 P.2 hB) (P.1.nonempty_of_mem_parts hB)
    exact add_right_cancel (by
      simpa only [partitionSum_eq_self_add _ ht, hprod] using (hk t).symm.trans (hl t))

/-- One recursive step: subtract the products over all proper partitions.
The empty cumulant is fixed to zero; no partition ever uses its value. -/
private def cumulantStep {ι R : Type*} [DecidableEq ι] [CommRing R]
    (moment : Finset ι → R) (t : Finset ι) (prev : ∀ B ⊂ t, R) : R :=
  if ht : t.Nonempty then
    moment t -
      ∑ P : {P : Finpartition t // P ≠ Finpartition.indiscrete ht.ne_empty},
        ∏ B : P.1.parts,
          prev B.1 (ssubset_of_mem_parts_of_ne_indiscrete ht P.1 P.2 B.2)
  else 0

/-- Joint cumulants obtained by finite recursive inversion of the partition
relation. This definition applies to an arbitrary moment family. -/
def jointCumulant {ι R : Type*} [DecidableEq ι] [CommRing R]
    (moment : Finset ι → R) : Finset ι → R :=
  Finset.strongInduction (cumulantStep moment)

@[simp]
theorem jointCumulant_empty {ι R : Type*} [DecidableEq ι] [CommRing R]
    (moment : Finset ι → R) : jointCumulant moment ∅ = 0 := by
  rw [jointCumulant, Finset.strongInduction_eq]
  simp [cumulantStep]

/-- The recursive inversion equation, expressed with ordinary block products. -/
theorem jointCumulant_recursion {ι R : Type*} [DecidableEq ι] [CommRing R]
    (moment : Finset ι → R) {t : Finset ι} (ht : t.Nonempty) :
    jointCumulant moment t = moment t -
      ∑ P : {P : Finpartition t // P ≠ Finpartition.indiscrete ht.ne_empty},
        partitionProduct (jointCumulant moment) P.1 := by
  change Finset.strongInduction (cumulantStep moment) t = _
  rw [Finset.strongInduction_eq]
  simp only [cumulantStep, dif_pos ht, partitionProduct, Finset.prod_coe_sort, jointCumulant]

/-- Recursive inversion always reconstructs the original moments on nonempty
sets; normalization of the empty moment is not needed for this assertion. -/
theorem jointCumulant_partitionSum_nonempty
    {ι R : Type*} [DecidableEq ι] [CommRing R]
    (moment : Finset ι → R) {t : Finset ι} (ht : t.Nonempty) :
    moment t = partitionSum (jointCumulant moment) t := by
  rw [partitionSum_eq_self_add _ ht, jointCumulant_recursion moment ht,
    sub_add_cancel]

/-- Every normalized moment family has a cumulant family satisfying the full
finite partition identity. This is a proved inverse, with no supplied cumulant
identity among its hypotheses. -/
theorem jointCumulant_satisfies_relation
    {ι R : Type*} [DecidableEq ι] [CommRing R]
    (moment : Finset ι → R) (hzero : moment ∅ = 1) :
    SatisfiesMomentCumulantRelation moment (jointCumulant moment) := by
  intro t
  rcases t.eq_empty_or_nonempty with rfl | ht
  · rwa [partitionSum_empty]
  · exact jointCumulant_partitionSum_nonempty moment ht

/-- The canonical cumulant is the connected weight whenever an independently
proved component expansion holds. The expansion itself enforces the empty
moment normalization. -/
theorem jointCumulant_eq_connectedWeight
    {ι R : Type*} [DecidableEq ι] [CommRing R]
    {moment connectedWeight : Finset ι → R}
    (hcomponents : ∀ t, moment t = partitionSum connectedWeight t)
    (t : Finset ι) (ht : t.Nonempty) :
    jointCumulant moment t = connectedWeight t := by
  have hzero : moment ∅ = 1 := (hcomponents ∅).trans (partitionSum_empty _)
  exact momentCumulant_unique_nonempty
    (jointCumulant_satisfies_relation moment hzero) hcomponents t ht

end

end GinibreProducts.Cumulants
