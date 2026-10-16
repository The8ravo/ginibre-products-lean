import GinibreProducts.Estimates.FaceLattice

/-! Exact embedding of the constrained face counts into one rectangular
integer grid.  This lemma contains no limiting argument. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Estimates
noncomputable section

variable {Face : Type*} [Fintype Face] [DecidableEq Face]

abbrev UniformFaceGrid (d : Face → ℕ) (B : ℕ) := FreeSide d → Fin (B + 1)

def faceGridAdmissible (d n : Face → ℕ) {B : ℕ} (m : UniformFaceGrid d B) : Prop :=
  ∀ f, (∑ i : Fin (d f), (m ⟨f, i⟩).val) ≤ n f

def faceCountsGridEquiv (d n : Face → ℕ) (B : ℕ) (hB : ∀ f, n f ≤ B) :
    AdmissibleFaceCounts d n ≃ {m : UniformFaceGrid d B // faceGridAdmissible d n m} where
  toFun m := by
    let u : UniformFaceGrid d B := fun q => ⟨(m.val q.1 q.2).val, by
      exact Nat.lt_succ_of_le ((Nat.le_of_lt_succ (m.val q.1 q.2).isLt).trans (hB q.1))⟩
    exact ⟨u, fun f => m.property f⟩
  invFun m := by
    let u : BoundedFaceCounts d n := fun f i => ⟨(m.val ⟨f, i⟩).val, by
      apply Nat.lt_succ_of_le
      exact (Finset.single_le_sum (fun j _ => Nat.zero_le ((m.val ⟨f, j⟩).val))
        (Finset.mem_univ i)).trans (m.property f)⟩
    exact ⟨u, fun f => m.property f⟩
  left_inv m := by
    apply Subtype.ext
    funext f i
    apply Fin.ext
    rfl
  right_inv m := by
    apply Subtype.ext
    funext q
    apply Fin.ext
    rfl
omit [Fintype Face] [DecidableEq Face] in

@[simp] theorem faceCountsGridEquiv_apply_val (d n : Face → ℕ) (B : ℕ)
    (hB : ∀ f, n f ≤ B) (m : AdmissibleFaceCounts d n) (q : FreeSide d) :
    (((faceCountsGridEquiv d n B hB m).val q).val) = (m.val q.1 q.2).val := rfl

end
end GinibreProducts.Estimates
