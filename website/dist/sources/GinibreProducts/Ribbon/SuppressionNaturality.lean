import GinibreProducts.Ribbon.FlagSuppressionGraph
import GinibreProducts.Ribbon.FlagIso
import GinibreProducts.Ribbon.SuppressionHighCarrier

set_option autoImplicit false

/-! # Actual degree-two splices transported through flag isomorphisms -/


namespace GinibreProducts.Ribbon.FlagIso
noncomputable section

variable {α β : Type} {M : FlagMap α} {N : FlagMap β} (e : FlagIso M N)

def pullSuppressionData (D : N.LocalSuppressionData) : M.LocalSuppressionData where
  center f := D.center (e.equiv f)
  stable1 f := by simpa only [e.map1] using D.stable1 (e.equiv f)
  stable2 f := by simpa only [e.map2] using D.stable2 (e.equiv f)
  external f hf := by simpa only [e.map0] using D.external (e.equiv f) hf
  commute12 f hf := e.equiv.injective (by simpa only [e.map1, e.map2] using D.commute12 _ hf)
  separated12 f hf h := D.separated12 _ hf (by simpa only [e.map1, e.map2] using congrArg e.equiv h)

@[simp] theorem pullSuppressionData_center (D : N.LocalSuppressionData) (f : α) :
    (e.pullSuppressionData D).center f ↔ D.center (e.equiv f) := Iff.rfl

def pullSuppressionAliveEquiv (D : N.LocalSuppressionData) :
    (e.pullSuppressionData D).Alive ≃ D.Alive :=
  e.equiv.subtypeEquivOfSubtype (p := fun f => ¬ D.center f)

theorem pullSuppressionData_raw0 (D : N.LocalSuppressionData) (f : α) :
    e.equiv ((e.pullSuppressionData D).raw0 f) = D.raw0 (e.equiv f) := by
  classical
  by_cases h : D.center (N.r0 (e.equiv f))
  · simp [FlagMap.LocalSuppressionData.raw0, e.map0, e.map1, h]
  · simp [FlagMap.LocalSuppressionData.raw0, e.map0, h]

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
  change M.halfedgeVertex d = e.vertexEquiv.symm v ↔ N.halfedgeVertex (e.halfedgeEquiv d) = v
  rw [e.vertexEquiv.eq_symm_apply, e.halfedgeVertex_compat]

private theorem supportingVertex_flip_pull_iff (d : N.toMultigraph.Dart)
    (v : N.toMultigraph.Vertex) :
    M.toMultigraph.vertex (M.toMultigraph.edgeFlip (e.halfedgeEquiv.symm d)) =
      e.vertexEquiv.symm v ↔ N.toMultigraph.vertex (N.toMultigraph.edgeFlip d) = v := by
  rw [e.supportingVertex_pull_iff]
  change N.halfedgeVertex (e.halfedgeEquiv (M.halfedgeFlip (e.halfedgeEquiv.symm d))) = v ↔
    N.halfedgeVertex (N.halfedgeFlip d) = v
  rw [e.halfedgeFlip_compat, e.halfedgeEquiv.apply_symm_apply]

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
    exact or_congr (e.halfedgeEquiv.apply_eq_iff_eq_symm_apply (x := d) (y := E.left))
      (e.halfedgeEquiv.apply_eq_iff_eq_symm_apply (x := d) (y := E.right))
  left_external h := E.left_external ((e.supportingVertex_flip_pull_iff E.left E.center).mp h)
  right_external h := E.right_external ((e.supportingVertex_flip_pull_iff E.right E.center).mp h)

theorem pullSuppressionIncidence_center (D : N.LocalSuppressionData)
    (E : FiniteMultigraph.SuppressionData N.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk N.vertexSetoid f : N.Vertex) = E.center) (f : α) :
    (e.pullSuppressionData D).center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = (e.pullSuppressionIncidence E).center := by
  change D.center (e.equiv f) ↔
    (Quotient.mk M.vertexSetoid f : M.Vertex) = e.vertexEquiv.symm E.center
  rw [hcenter, e.vertexEquiv.eq_symm_apply, e.vertexEquiv_mk]

end Incidence
end
end GinibreProducts.Ribbon.FlagIso

/-!
# A common degree-two suppression history in an actual flag chart

Both the local flag splice and its degree-two incidence witnesses pull
back through the same isomorphism. The terminal isomorphism commutes with
the original surviving flag inclusions and preserves endpoint roles.
-/


namespace GinibreProducts.Ribbon.RibbonSuppressionTransport
noncomputable section

theorem IsDegreeTwoSuppression.reduction
    {F H : FiniteOrientedRibbon} {t : RibbonSuppressionTransport F H}
    (history : t.IsDegreeTwoSuppression) : FlagSuppressionReduction F H := by
  induction history with
  | refl F => exact .refl F
  | suppress F D E hcenter tail _ ih => exact .step D E hcenter ih

/-- Transport the actual local histories, rather than only their numerical
degree and face counts. The final chart retains every original flag. -/
theorem IsDegreeTwoSuppression.transfer
    {B C : FiniteOrientedRibbon} {t : RibbonSuppressionTransport B C}
    (history : t.IsDegreeTwoSuppression) :
    ∀ (A : FiniteOrientedRibbon) (e : FlagIso A.map B.map),
      (∀ f, B.orientation.endpoint (e.equiv f) = A.orientation.endpoint f) →
      ∃ D : FiniteOrientedRibbon, ∃ u : RibbonSuppressionTransport A D,
        u.IsDegreeTwoSuppression ∧ ∃ d : FlagIso D.map C.map,
          (∀ f, C.orientation.endpoint (d.equiv f) = D.orientation.endpoint f) ∧
          ∀ f, e.equiv (u.inclusion f) = t.inclusion (d.equiv f) := by
  induction history with
  | refl B =>
    intro A e hO
    exact ⟨A, RibbonSuppressionTransport.refl A,
      IsDegreeTwoSuppression.refl A, e, hO, fun _ => rfl⟩
  | suppress B L E hcenter tail history ih =>
    intro A e hO
    let L' := e.pullSuppressionData L
    let E' := e.pullSuppressionIncidence E
    have hcenter' : ∀ f, L'.center f ↔
        (Quotient.mk A.map.vertexSetoid f : A.map.Vertex) = E'.center :=
      e.pullSuppressionIncidence_center L E hcenter
    let e' : FlagIso (A.suppress L').map (B.suppress L).map :=
      e.pullSuppressionFlagIso L
    have hO' : ∀ f,
        (B.suppress L).orientation.endpoint (e'.equiv f) =
          (A.suppress L').orientation.endpoint f := by
      intro f
      exact hO f.val
    obtain ⟨D, u, hu, d, hd, hinc⟩ := ih (A.suppress L') e' hO'
    refine ⟨D, (A.suppressionTransport L').trans u,
      IsDegreeTwoSuppression.suppress A L' E' hcenter' u hu, d, hd, ?_⟩
    intro f
    exact congrArg Subtype.val (hinc f)

end
end GinibreProducts.Ribbon.RibbonSuppressionTransport
