import GinibreProducts.Ribbon.PruningCornerComponents
import GinibreProducts.Ribbon.CycleFaceOrientation

/-!
# Cross-face strips survive actual leaf pruning

A deleted strip contracts to one actual retained corner.  Its two original
sides therefore have the same face.  A cross-face strip is retained, and
the relative prescribed directions on all such strips agree whenever the
actual retained ribbon is a connected degree-two cycle.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonPruningTransport
noncomputable section

variable {F H : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)

theorem deleted_strip_same_face (hEdges : t.ContractsDeletedEdges)
    (f : F.Flag) (hf : ¬ ∃ g, t.inclusion g = f) :
    (Quotient.mk F.map.faceSetoid f : F.map.Face) =
      Quotient.mk F.map.faceSetoid (F.map.r2 f) := by
  apply t.faces.injective
  have h := congrArg H.map.cornerFace (hEdges f hf)
  rw [← t.corner_face, ← t.corner_face] at h
  exact h

theorem cross_face_inclusion_exists (hEdges : t.ContractsDeletedEdges)
    (f : F.Flag)
    (hface : (Quotient.mk F.map.faceSetoid f : F.map.Face) ≠
      Quotient.mk F.map.faceSetoid (F.map.r2 f)) :
    ∃ g, t.inclusion g = f := by
  by_contra h
  exact hface (t.deleted_strip_same_face hEdges f h)

theorem stripRoleDifference_inclusion (f : H.Flag) :
    H.orientation.stripRoleDifference f =
      F.orientation.stripRoleDifference (t.inclusion f) := by
  unfold FaceOrientation.stripRoleDifference
  rw [t.orientation f, t.orientation (H.map.r2 f), t.strip]

theorem stripRoleDifference_eq_on_cross_faces
    (hEdges : t.ContractsDeletedEdges) (hconn : H.graph.Connected)
    (hdegree : ∀ v, H.graph.degree v = 2) (f g : F.Flag)
    (hf : (Quotient.mk F.map.faceSetoid f : F.map.Face) ≠
      Quotient.mk F.map.faceSetoid (F.map.r2 f))
    (hg : (Quotient.mk F.map.faceSetoid g : F.map.Face) ≠
      Quotient.mk F.map.faceSetoid (F.map.r2 g)) :
    F.orientation.stripRoleDifference f = F.orientation.stripRoleDifference g := by
  obtain ⟨a, ha⟩ := t.cross_face_inclusion_exists hEdges f hf
  obtain ⟨b, hb⟩ := t.cross_face_inclusion_exists hEdges g hg
  rw [← ha, ← hb, ← t.stripRoleDifference_inclusion, ← t.stripRoleDifference_inclusion]
  exact H.orientation.stripRoleDifference_eq hconn hdegree a b

end
end GinibreProducts.Ribbon.RibbonPruningTransport
