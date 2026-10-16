import GinibreProducts.Ribbon.FlagSuppressionGraph
import GinibreProducts.Ribbon.FlagIso

/-! # Actual degree-two splices transported through flag isomorphisms -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagIso
noncomputable section

variable {α β : Type} {M : FlagMap α} {N : FlagMap β} (e : FlagIso M N)

def pullSuppressionData (D : N.LocalSuppressionData) : M.LocalSuppressionData where
  center f := D.center (e.equiv f)
  stable1 f := by
    change D.center (e.equiv (M.r1 f)) ↔ D.center (e.equiv f)
    rw [e.map1]
    exact D.stable1 _
  stable2 f := by
    change D.center (e.equiv (M.r2 f)) ↔ D.center (e.equiv f)
    rw [e.map2]
    exact D.stable2 _
  external f hf := by
    change ¬ D.center (e.equiv (M.r0 f))
    rw [e.map0]
    exact D.external _ hf
  commute12 f hf := by
    apply e.equiv.injective
    simp only [e.map1, e.map2]
    exact D.commute12 _ hf
  separated12 f hf h := by
    apply D.separated12 _ hf
    have hh := congrArg e.equiv h
    simpa only [e.map1, e.map2] using hh

@[simp] theorem pullSuppressionData_center (D : N.LocalSuppressionData) (f : α) :
    (e.pullSuppressionData D).center f ↔ D.center (e.equiv f) := Iff.rfl

def pullSuppressionAliveEquiv (D : N.LocalSuppressionData) :
    (e.pullSuppressionData D).Alive ≃ D.Alive where
  toFun f := ⟨e.equiv f.val, f.property⟩
  invFun f := ⟨e.equiv.symm f.val, by
    change ¬ D.center (e.equiv (e.equiv.symm f.val))
    simpa only [e.equiv.apply_symm_apply] using f.property⟩
  left_inv f := Subtype.ext (e.equiv.symm_apply_apply f.val)
  right_inv f := Subtype.ext (e.equiv.apply_symm_apply f.val)

theorem pullSuppressionData_raw0 (D : N.LocalSuppressionData) (f : α) :
    e.equiv ((e.pullSuppressionData D).raw0 f) = D.raw0 (e.equiv f) := by
  classical
  by_cases hc : D.center (N.r0 (e.equiv f))
  · have hc' : (e.pullSuppressionData D).center (M.r0 f) := by
      change D.center (e.equiv (M.r0 f))
      rw [e.map0]
      exact hc
    rw [(e.pullSuppressionData D).raw0_of_center f hc', D.raw0_of_center _ hc]
    simp only [e.map0, e.map1]
  · have hc' : ¬ (e.pullSuppressionData D).center (M.r0 f) := by
      change ¬ D.center (e.equiv (M.r0 f))
      rw [e.map0]
      exact hc
    rw [(e.pullSuppressionData D).raw0_of_not_center f hc', D.raw0_of_not_center _ hc]
    exact e.map0 f

/-- The actual new endpoint, corner, and strip moves all commute with the chart. -/
def pullSuppressionFlagIso (D : N.LocalSuppressionData) :
    FlagIso (e.pullSuppressionData D).map D.map where
  equiv := e.pullSuppressionAliveEquiv D
  map0 f := Subtype.ext (e.pullSuppressionData_raw0 D f.val)
  map1 f := Subtype.ext (e.map1 f.val)
  map2 f := Subtype.ext (e.map2 f.val)

@[simp] theorem pullSuppressionFlagIso_val (D : N.LocalSuppressionData)
    (f : (e.pullSuppressionData D).Alive) :
    ((e.pullSuppressionFlagIso D).equiv f).val = e.equiv f.val := rfl

section Incidence

variable [Fintype α] [Fintype β]

private theorem supportingVertex_pull_iff (d : M.toMultigraph.Dart)
    (v : N.toMultigraph.Vertex) :
    M.toMultigraph.vertex d = e.vertexEquiv.symm v ↔
      N.toMultigraph.vertex (e.halfedgeEquiv d) = v := by
  constructor
  · intro h
    exact (e.halfedgeVertex_compat d).symm.trans
      ((congrArg e.vertexEquiv h).trans (e.vertexEquiv.apply_symm_apply v))
  · intro h
    exact e.vertexEquiv.injective ((e.halfedgeVertex_compat d).trans
      (h.trans (e.vertexEquiv.apply_symm_apply v).symm))

/-- The exact two incidences and their external endpoints pull back with
the same flag isomorphism as the local splice. -/
def pullSuppressionIncidence (E : FiniteMultigraph.SuppressionData N.toMultigraph) :
    FiniteMultigraph.SuppressionData M.toMultigraph where
  center := e.vertexEquiv.symm E.center
  left := e.halfedgeEquiv.symm E.left
  right := e.halfedgeEquiv.symm E.right
  distinct h := E.distinct (e.halfedgeEquiv.symm.injective h)
  incident d := by
    rw [e.supportingVertex_pull_iff, E.incident]
    constructor
    · rintro (h | h)
      · exact Or.inl (e.halfedgeEquiv.injective
          (h.trans (e.halfedgeEquiv.apply_symm_apply E.left).symm))
      · exact Or.inr (e.halfedgeEquiv.injective
          (h.trans (e.halfedgeEquiv.apply_symm_apply E.right).symm))
    · rintro (rfl | rfl)
      · exact Or.inl (e.halfedgeEquiv.apply_symm_apply E.left)
      · exact Or.inr (e.halfedgeEquiv.apply_symm_apply E.right)
  left_external h := by
    apply E.left_external
    have hh := (e.supportingVertex_pull_iff
      (M.toMultigraph.edgeFlip (e.halfedgeEquiv.symm E.left)) E.center).mp h
    change N.halfedgeVertex
      (e.halfedgeEquiv (M.halfedgeFlip (e.halfedgeEquiv.symm E.left))) = E.center at hh
    rw [e.halfedgeFlip_compat, e.halfedgeEquiv.apply_symm_apply] at hh
    exact hh
  right_external h := by
    apply E.right_external
    have hh := (e.supportingVertex_pull_iff
      (M.toMultigraph.edgeFlip (e.halfedgeEquiv.symm E.right)) E.center).mp h
    change N.halfedgeVertex
      (e.halfedgeEquiv (M.halfedgeFlip (e.halfedgeEquiv.symm E.right))) = E.center at hh
    rw [e.halfedgeFlip_compat, e.halfedgeEquiv.apply_symm_apply] at hh
    exact hh

theorem pullSuppressionIncidence_center (D : N.LocalSuppressionData)
    (E : FiniteMultigraph.SuppressionData N.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk N.vertexSetoid f : N.Vertex) = E.center) (f : α) :
    (e.pullSuppressionData D).center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = (e.pullSuppressionIncidence E).center := by
  change D.center (e.equiv f) ↔
    (Quotient.mk M.vertexSetoid f : M.Vertex) = e.vertexEquiv.symm E.center
  rw [hcenter]
  constructor
  · intro h
    apply e.vertexEquiv.injective
    rw [e.vertexEquiv.apply_symm_apply]
    exact h
  · intro h
    have hh := congrArg e.vertexEquiv h
    simpa only [e.vertexEquiv_mk, e.vertexEquiv.apply_symm_apply] using hh

end Incidence
end
end GinibreProducts.Ribbon.FlagIso
