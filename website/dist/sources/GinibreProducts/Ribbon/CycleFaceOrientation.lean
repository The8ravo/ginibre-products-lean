import GinibreProducts.Ribbon.FaceOrientation
import GinibreProducts.Ribbon.FlagSuppression
import GinibreProducts.Ribbon.FlagConnectivity

/-!
# Relative prescribed directions on a degree-two cycle

On a connected degree-two ribbon the change of endpoint role across a
strip is one constant Boolean.  This is obtained from the literal flag
moves; no topological meaning is assigned to a presentation twist bit.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FaceOrientation

variable {α : Type} [Fintype α] {M : FlagMap α} (O : FaceOrientation M)

def stripRoleDifference (f : α) : Bool :=
  Bool.xor (O.endpoint f) (O.endpoint (M.r2 f))

omit [Fintype α] in
theorem stripRoleDifference_r0 (f : α) :
    O.stripRoleDifference (M.r0 f) = O.stripRoleDifference f := by
  unfold stripRoleDifference
  rw [← M.commute02 f, O.along, O.along]
  cases O.endpoint f <;> cases O.endpoint (M.r2 f) <;> rfl

theorem stripRoleDifference_r1
    (hdegree : ∀ v : M.toMultigraph.Vertex, M.toMultigraph.degree v = 2) (f : α) :
    O.stripRoleDifference (M.r1 f) = O.stripRoleDifference f := by
  unfold stripRoleDifference
  rw [← M.commute12_of_degree_two f (hdegree _), O.corner, O.corner]
  cases O.endpoint f <;> cases O.endpoint (M.r2 f) <;> rfl

omit [Fintype α] in
theorem stripRoleDifference_r2 (f : α) :
    O.stripRoleDifference (M.r2 f) = O.stripRoleDifference f := by
  unfold stripRoleDifference
  rw [M.involutive2 f]
  cases O.endpoint f <;> cases O.endpoint (M.r2 f) <;> rfl

theorem stripRoleDifference_eq
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v : M.toMultigraph.Vertex, M.toMultigraph.degree v = 2)
    (f g : α) : O.stripRoleDifference f = O.stripRoleDifference g := by
  have hstep : ∀ {f g : α}, M.system.Step f g →
      O.stripRoleDifference f = O.stripRoleDifference g := by
    intro f g h
    rcases h with ⟨i, rfl⟩
    refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) i
    · exact (O.stripRoleDifference_r0 f).symm
    · exact (O.stripRoleDifference_r1 hdegree f).symm
    · exact (O.stripRoleDifference_r2 f).symm
  have hpres : ∀ {f g : α}, M.system.Connected f g →
      O.stripRoleDifference f = O.stripRoleDifference g := by
    intro f g h
    change Relation.EqvGen M.system.Step f g at h
    induction h with
    | rel f g h => exact hstep h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hpres (M.system_connected_of_toMultigraph_connected hconn f g)

theorem endpoint_r2_from_root
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v : M.toMultigraph.Vertex, M.toMultigraph.degree v = 2)
    (root f : α) :
    O.endpoint (M.r2 f) = Bool.xor (O.endpoint f) (O.stripRoleDifference root) := by
  rw [← O.stripRoleDifference_eq hconn hdegree f root]
  unfold stripRoleDifference
  cases O.endpoint f <;> cases O.endpoint (M.r2 f) <;> rfl

omit [Fintype α] in
/-- A literal oriented pass ending at the other strip flag forces equal
endpoint roles there.  The pass length remains the full occurrence count. -/
theorem stripRoleDifference_eq_false_of_pass (root : O.StartFlag) (n : ℕ)
    (hpass : ((O.boundaryStep^[n]) root).val = M.r2 root.val) :
    O.stripRoleDifference root.val = false := by
  have hp := ((O.boundaryStep^[n]) root).property
  rw [hpass] at hp
  unfold stripRoleDifference
  rw [root.property, hp]
  rfl

end GinibreProducts.Ribbon.FaceOrientation
