import GinibreProducts.Series.DecoratedTrees

/-! # Equivalence of finite size allocations and size vectors -/

noncomputable section

namespace GinibreProducts.Trees

open Finset

/-- An ordered tuple of sizes with a specified total. -/
abbrev SizeVector (d n : ℕ) := {v : Fin d → ℕ // (∑ i, v i) = n}

/-- Extend a size vector by zero outside its finite index range. -/
def sizeVectorExtension {d n : ℕ} (v : SizeVector d n) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range d)
    (fun j => if h : j < d then v.val ⟨j, h⟩ else 0)
    (by
      intro j hj
      by_contra hnot
      have hjnot : ¬ j < d := by simpa only [Finset.mem_range] using hnot
      exact hj (dif_neg hjnot))

@[simp] theorem sizeVectorExtension_apply {d n : ℕ} (v : SizeVector d n) (i : Fin d) :
    sizeVectorExtension v i.val = v.val i := by
  simp [sizeVectorExtension, i.isLt]

theorem sizeVectorExtension_support {d n : ℕ} (v : SizeVector d n) :
    (sizeVectorExtension v).support ⊆ Finset.range d := by
  intro j hj
  have hjne := Finsupp.mem_support_iff.mp hj
  by_contra hnot
  have hjnot : ¬ j < d := by simpa only [Finset.mem_range] using hnot
  simp [sizeVectorExtension, hjnot] at hjne

theorem sizeVectorExtension_sum {d n : ℕ} (v : SizeVector d n) :
    (∑ j ∈ Finset.range d, sizeVectorExtension v j) = n := by
  calc
    _ = ∑ i : Fin d, sizeVectorExtension v i.val :=
      (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ i : Fin d, v.val i := by simp only [sizeVectorExtension_apply]
    _ = n := v.property

/-- The finite Cauchy-product allocation associated to an ordered size vector. -/
def sizeVectorToAllocation {d n : ℕ} (v : SizeVector d n) : SizeAllocation d n :=
  ⟨sizeVectorExtension v, Finset.mem_finsuppAntidiag.mpr
    ⟨sizeVectorExtension_sum v, sizeVectorExtension_support v⟩⟩

@[simp] theorem sizeVectorToAllocation_apply {d n : ℕ}
    (v : SizeVector d n) (i : Fin d) :
    (sizeVectorToAllocation v).val i.val = v.val i :=
  sizeVectorExtension_apply v i

/-- Forget the zero extension and retain the ordered finite tuple. -/
def sizeAllocationToVector {d n : ℕ} (a : SizeAllocation d n) : SizeVector d n :=
  ⟨fun i => a.val i.val, by
    rw [Fin.sum_univ_eq_sum_range]
    exact (Finset.mem_finsuppAntidiag.mp a.property).1⟩

@[simp] theorem sizeAllocationToVector_apply {d n : ℕ}
    (a : SizeAllocation d n) (i : Fin d) :
    (sizeAllocationToVector a).val i = a.val i.val := rfl

/-- The two allocation representations are inverse, including all zero entries. -/
def sizeAllocationEquivVector (d n : ℕ) : SizeAllocation d n ≃ SizeVector d n where
  toFun := sizeAllocationToVector
  invFun := sizeVectorToAllocation
  left_inv a := by
    apply Subtype.ext
    apply Finsupp.ext
    intro j
    by_cases hj : j < d
    · exact sizeVectorToAllocation_apply (sizeAllocationToVector a) ⟨j, hj⟩
    · have haj : a.val j = 0 := by
        by_contra hne
        have hmem := (Finset.mem_finsuppAntidiag.mp a.property).2
          (Finsupp.mem_support_iff.mpr hne)
        exact hj (Finset.mem_range.mp hmem)
      simp [sizeVectorToAllocation, sizeVectorExtension, hj, haj]
  right_inv v := by
    apply Subtype.ext
    funext i
    exact sizeVectorToAllocation_apply v i

instance (d n : ℕ) : Fintype (SizeVector d n) :=
  Fintype.ofEquiv (SizeAllocation d n) (sizeAllocationEquivVector d n)

end GinibreProducts.Trees
