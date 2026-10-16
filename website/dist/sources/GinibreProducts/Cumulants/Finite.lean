import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite moment--cumulant algebra

This file concerns arbitrary finite families of scalars. It does not assume or
prove that Gaussian Wick diagrams factor over their connected components. The
last theorem identifies cumulants with connected weights only **after** that
factorization is independently supplied.

The uniqueness and component-assembly arguments adapt the earlier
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

theorem eq_indiscrete_of_self_mem {ι : Type*} [DecidableEq ι]
    {t : Finset ι} (ht : t.Nonempty) (P : Finpartition t) (hmem : t ∈ P.parts) :
    P = Finpartition.indiscrete ht.ne_empty := by
  ext B
  constructor
  · intro hB
    have hsub := P.subset hB
    have hdisj := P.disjoint hB hmem
    by_cases hEq : B = t
    · simp [hEq]
    · have hdt : Disjoint B t := hdisj hEq
      have hEmpty : B = ∅ := by
        apply Finset.subset_empty.mp
        intro x hx
        exfalso
        exact (Finset.disjoint_left.mp hdt hx) (hsub hx)
      exact (P.ne_empty hB hEmpty).elim
  · intro hB
    have hEq : B = t := by simpa using hB
    simpa [hEq] using hmem

/-- Every block in a nontrivial partition is a strict subset. -/
theorem ssubset_of_mem_parts_of_ne_indiscrete {ι : Type*} [DecidableEq ι]
    {t : Finset ι} (ht : t.Nonempty) (P : Finpartition t)
    (hP : P ≠ Finpartition.indiscrete ht.ne_empty)
    {B : Finset ι} (hB : B ∈ P.parts) : B ⊂ t := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨P.subset hB, ?_⟩
  intro hEq
  subst B
  exact hP (eq_indiscrete_of_self_mem ht P hB)

/-- The one-block term and the sum over every other partition. -/
theorem partitionSum_eq_self_add {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (w : Finset ι → R) {t : Finset ι} (ht : t.Nonempty) :
    partitionSum w t = w t +
      ∑ P : {P : Finpartition t // P ≠ Finpartition.indiscrete ht.ne_empty},
        partitionProduct w P.1 := by
  unfold partitionSum
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (Finpartition.indiscrete ht.ne_empty)]
  rw [partitionProduct_indiscrete w ht]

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
    have hmoment : partitionSum kappa t = partitionSum lambda t :=
      (hk t).symm.trans (hl t)
    rw [partitionSum_eq_self_add kappa ht,
      partitionSum_eq_self_add lambda ht] at hmoment
    have hrest :
        (∑ P : {P : Finpartition t // P ≠ Finpartition.indiscrete ht.ne_empty},
          partitionProduct kappa P.1) =
        ∑ P : {P : Finpartition t // P ≠ Finpartition.indiscrete ht.ne_empty},
          partitionProduct lambda P.1 := by
      apply Fintype.sum_congr
      intro P
      unfold partitionProduct
      apply Finset.prod_congr rfl
      intro B hB
      exact ih B (ssubset_of_mem_parts_of_ne_indiscrete ht P.1 P.2 hB)
        (P.1.nonempty_of_mem_parts hB)
    rw [hrest] at hmoment
    exact add_right_cancel hmoment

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
  simp only [cumulantStep, dif_pos ht]
  congr 1
  apply Fintype.sum_congr
  intro P
  rw [partitionProduct, ← Finset.prod_attach P.1.parts]
  rfl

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
  by_cases ht : t.Nonempty
  · exact jointCumulant_partitionSum_nonempty moment ht
  · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    subst t
    rw [hzero, partitionSum_empty]

/-- Existence and uniqueness with the conventional empty cumulant equal to
zero. Without that convention, the partition relation cannot determine the
empty cumulant because partition blocks are nonempty. -/
theorem existsUnique_cumulant
    {ι R : Type*} [DecidableEq ι] [CommRing R]
    (moment : Finset ι → R) (hzero : moment ∅ = 1) :
    ∃! kappa : Finset ι → R,
      kappa ∅ = 0 ∧ SatisfiesMomentCumulantRelation moment kappa := by
  refine ⟨jointCumulant moment,
    ⟨jointCumulant_empty moment, jointCumulant_satisfies_relation moment hzero⟩, ?_⟩
  intro kappa hk
  funext t
  by_cases ht : t.Nonempty
  · exact momentCumulant_unique_nonempty hk.2
      (jointCumulant_satisfies_relation moment hzero) t ht
  · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    subst t
    rw [hk.1, jointCumulant_empty]

/-- In the other direction, constructing moments by the partition formula and
then taking cumulants recovers every nonempty block weight. Thus the recursive
construction is a two-sided inverse with the empty-value convention excluded. -/
theorem jointCumulant_partitionSum_eq
    {ι R : Type*} [DecidableEq ι] [CommRing R]
    (w : Finset ι → R) (t : Finset ι) (ht : t.Nonempty) :
    jointCumulant (partitionSum w) t = w t := by
  apply momentCumulant_unique_nonempty
    (jointCumulant_satisfies_relation (partitionSum w) (partitionSum_empty w))
    (show SatisfiesMomentCumulantRelation (partitionSum w) w from fun _ => rfl)
    t ht

/-- An abstract diagram assembly: a partition of the marked set and one chosen
connected component on each block. This is only a generic finite type. -/
def ComponentAssembly {ι : Type*} [DecidableEq ι]
    (Connected : Finset ι → Type*) (t : Finset ι) :=
  Σ P : Finpartition t, ∀ B : P.parts, Connected B.1

/-- Finite distributivity turns independent component choices into a partition
sum of connected weights. -/
theorem sum_component_assemblies
    {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (Connected : Finset ι → Type*) [∀ B, Fintype (Connected B)]
    (weight : ∀ B, Connected B → R) (t : Finset ι) :
    (∑ P : Finpartition t,
        ∑ A : ∀ B : P.parts, Connected B.1,
          ∏ B : P.parts, weight B.1 (A B)) =
      partitionSum (fun B => ∑ C : Connected B, weight B C) t := by
  classical
  unfold partitionSum partitionProduct
  apply Fintype.sum_congr
  intro P
  rw [← Finset.prod_attach P.parts (fun B => ∑ C : Connected B, weight B C)]
  exact (Fintype.prod_sum (fun B : P.parts => weight B.1)).symm

/-- Conditional connected-component identification. To apply this to the
manuscript's traces one still has to prove the Gaussian Wick expansion and its
connected-component factorization, represented explicitly by `hcomponents`. -/
theorem cumulant_eq_connectedWeight
    {ι R : Type*} [DecidableEq ι] [CommSemiring R] [IsRightCancelAdd R]
    {moment kappa connectedWeight : Finset ι → R}
    (hmoment : SatisfiesMomentCumulantRelation moment kappa)
    (hcomponents : ∀ t, moment t = partitionSum connectedWeight t)
    (t : Finset ι) (ht : t.Nonempty) :
    kappa t = connectedWeight t :=
  momentCumulant_unique_nonempty hmoment hcomponents t ht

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
  exact cumulant_eq_connectedWeight
    (jointCumulant_satisfies_relation moment hzero) hcomponents t ht

end

end GinibreProducts.Cumulants
