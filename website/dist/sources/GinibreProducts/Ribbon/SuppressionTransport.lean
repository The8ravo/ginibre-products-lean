import GinibreProducts.Ribbon.PruningTransport
import GinibreProducts.Ribbon.FlagSuppressionGraph
import GinibreProducts.Ribbon.PruningCorners

set_option autoImplicit false

/-!
Finite suppression by actual three-involution ribbon splices.  Each step
retains its local flag data and its matching incidence splice.  The face
quotient equivalences compose along the reduction.  Face directions are
retained without assuming an orientation of the surface, a canonical order
of suppression, or a reconstruction theorem.
-/


namespace GinibreProducts.Ribbon

namespace FlagMap.LocalSuppressionData

variable {α : Type} {M : FlagMap α} (D : M.LocalSuppressionData)

/-- The face equivalence is induced by literal inclusion on every surviving flag. -/
@[simp] theorem faceEquiv_mk_alive (f : D.Alive) :
    D.faceEquiv (Quotient.mk M.faceSetoid f.val) =
      Quotient.mk D.map.faceSetoid f := by
  change Quotient.mk D.map.faceSetoid (D.retract f.val) = _
  rw [D.retract_alive]

/-- Prescribed face directions restrict to surviving flags.  A spliced
side crosses three old face moves, so it still reverses endpoint roles. -/
noncomputable def suppressedOrientation (O : FaceOrientation M) :
    FaceOrientation D.map where
  endpoint f := O.endpoint f.val
  along f := by
    classical
    change O.endpoint (D.raw0 f.val) = !(O.endpoint f.val)
    by_cases hc : D.center (M.r0 f.val)
    · rw [D.raw0_of_center f.val hc]
      simp only [O.along, O.corner, Bool.not_not]
    · rw [D.raw0_of_not_center f.val hc]
      exact O.along f.val
  corner f := by
    change O.endpoint (M.r1 f.val) = !(O.endpoint f.val)
    exact O.corner f.val

/-- The oriented occurrences after suppression are literal surviving
oriented occurrences of the old face circuits. -/
noncomputable def startFlagEmbedding (O : FaceOrientation M) :
    (D.suppressedOrientation O).StartFlag ↪ O.StartFlag where
  toFun f := ⟨f.val.val, f.property⟩
  inj' _ _ h := Subtype.ext (Subtype.ext (congrArg (fun x : O.StartFlag => x.val) h))

/-- A boundary step through the removed vertex skips exactly its old
oriented occurrence. This identifies the actual circuit order. -/
theorem boundaryStep_embedding_of_center (O : FaceOrientation M)
    (f : (D.suppressedOrientation O).StartFlag)
    (hc : D.center (M.r0 f.val.val)) :
    D.startFlagEmbedding O ((D.suppressedOrientation O).boundaryStep f) =
      O.boundaryStep (O.boundaryStep (D.startFlagEmbedding O f)) := by
  apply Subtype.ext
  change M.r1 (D.raw0 f.val.val) =
    M.r1 (M.r0 (M.r1 (M.r0 f.val.val)))
  rw [D.raw0_of_center _ hc]

/-- A boundary step outside the removed vertex is retained literally. -/
theorem boundaryStep_embedding_of_not_center (O : FaceOrientation M)
    (f : (D.suppressedOrientation O).StartFlag)
    (hc : ¬ D.center (M.r0 f.val.val)) :
    D.startFlagEmbedding O ((D.suppressedOrientation O).boundaryStep f) =
      O.boundaryStep (D.startFlagEmbedding O f) := by
  apply Subtype.ext
  change M.r1 (D.raw0 f.val.val) = M.r1 (M.r0 f.val.val)
  rw [D.raw0_of_not_center _ hc]

end FlagMap.LocalSuppressionData

namespace FiniteOrientedRibbon

variable (B : FiniteOrientedRibbon)

/-- The result of the actual local flag splice.  The surviving flags retain
both their endpoint roles and the full three-involution map. -/
noncomputable def suppress (D : B.map.LocalSuppressionData) : FiniteOrientedRibbon where
  Flag := D.Alive
  flagFintype := D.aliveFintype
  map := D.map
  orientation := D.suppressedOrientation B.orientation

end FiniteOrientedRibbon
/-- A finite sequence of actual flag splices.  The incidence witness records
that the removed orbit is one degree-two vertex; it is not used to replace
the flag map by an abstract graph. -/
inductive FlagSuppressionReduction : FiniteOrientedRibbon → FiniteOrientedRibbon → Prop
  | refl (B : FiniteOrientedRibbon) : FlagSuppressionReduction B B
  | step {B C : FiniteOrientedRibbon}
      (D : B.map.LocalSuppressionData)
      (E : FiniteMultigraph.SuppressionData B.graph)
      (hcenter : ∀ f, D.center f ↔
        (Quotient.mk B.map.vertexSetoid f : B.map.Vertex) = E.center)
      (tail : FlagSuppressionReduction (B.suppress D) C) :
      FlagSuppressionReduction B C

namespace FlagSuppressionReduction

variable {A B C : FiniteOrientedRibbon}

/-- The edge-minus-vertex defect is preserved by the actual flag reduction. -/
theorem defect_eq (red : FlagSuppressionReduction B C) :
    C.graph.defect = B.graph.defect := by
  induction red with
  | refl B => rfl
  | step D E hcenter tail ih => exact ih.trans (D.map_defect E hcenter)

/-- The reduction preserves connectivity of the incidence graph. -/
theorem connected_result (red : FlagSuppressionReduction B C)
    (hconn : B.graph.Connected) : C.graph.Connected := by
  induction red with
  | refl B => exact hconn
  | step D E hcenter tail ih => exact ih (D.map_connected E hcenter hconn)

/-- Surviving vertices retain their degrees, so minimum degree two persists. -/
theorem minDegree_two_result (red : FlagSuppressionReduction B C)
    (hmin : ∀ v : B.graph.Vertex, 2 ≤ B.graph.degree v) :
    ∀ v : C.graph.Vertex, 2 ≤ C.graph.degree v := by
  induction red with
  | refl B => exact hmin
  | step D E hcenter tail ih =>
      exact ih fun w => (D.map_degree E hcenter w).symm ▸ hmin _

end FlagSuppressionReduction

end GinibreProducts.Ribbon

namespace GinibreProducts.Ribbon

noncomputable section

/-- The surviving flags and face quotient map of degree-two suppression. -/
structure RibbonSuppressionTransport (F H : FiniteOrientedRibbon) where
  inclusion : H.Flag ↪ F.Flag
  corner : ∀ f, inclusion (H.map.r1 f) = F.map.r1 (inclusion f)
  strip : ∀ f, inclusion (H.map.r2 f) = F.map.r2 (inclusion f)
  orientation : ∀ f, H.orientation.endpoint f = F.orientation.endpoint (inclusion f)
  faces : F.map.Face ≃ H.map.Face
  face_inclusion : ∀ f,
    faces (Quotient.mk F.map.faceSetoid (inclusion f)) =
      Quotient.mk H.map.faceSetoid f

namespace RibbonSuppressionTransport

variable {F H J : FiniteOrientedRibbon}

def refl (F : FiniteOrientedRibbon) : RibbonSuppressionTransport F F where
  inclusion := Function.Embedding.refl _
  corner _ := rfl
  strip _ := rfl
  orientation _ := rfl
  faces := Equiv.refl _
  face_inclusion _ := rfl

def trans (a : RibbonSuppressionTransport F H) (b : RibbonSuppressionTransport H J) :
    RibbonSuppressionTransport F J where
  inclusion := b.inclusion.trans a.inclusion
  corner f := (congrArg a.inclusion (b.corner f)).trans (a.corner _)
  strip f := (congrArg a.inclusion (b.strip f)).trans (a.strip _)
  orientation f := (b.orientation f).trans (a.orientation _)
  faces := a.faces.trans b.faces
  face_inclusion f := (congrArg b.faces (a.face_inclusion (b.inclusion f))).trans
    (b.face_inclusion f)

end RibbonSuppressionTransport

namespace FiniteOrientedRibbon

def suppressionTransport (F : FiniteOrientedRibbon) (D : F.map.LocalSuppressionData) :
    RibbonSuppressionTransport F (F.suppress D) where
  inclusion := ⟨Subtype.val, Subtype.val_injective⟩
  corner _ := rfl
  strip _ := rfl
  orientation _ := rfl
  faces := D.faceEquiv
  face_inclusion := D.faceEquiv_mk_alive

end FiniteOrientedRibbon

end
end GinibreProducts.Ribbon
