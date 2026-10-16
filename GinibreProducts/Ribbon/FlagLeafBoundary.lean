import GinibreProducts.Ribbon.FlagLeafFaces

/-!
# The inherited cyclic order under actual leaf deletion

The surviving oriented boundary step is an old step unless it meets the
removed leaf excursion.  At either end of that excursion it is exactly
three old steps.  These are occurrence identities in the actual oriented
face circuit, stronger than preservation of its quotient face class.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap.LocalLeafData

variable {α : Type*} {M : FlagMap α} (D : M.LocalLeafData)

def startFlagEmbedding (O : FaceOrientation M) :
    (D.faceOrientation O).StartFlag ↪ O.StartFlag where
  toFun f := ⟨f.val.val, f.property⟩
  inj' f g h := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun q : O.StartFlag => q.val) h

theorem boundaryStep_embedding_of_x (O : FaceOrientation M)
    (f : (D.faceOrientation O).StartFlag) (hx : M.r0 f.val.val = D.x) :
    D.startFlagEmbedding O ((D.faceOrientation O).boundaryStep f) =
      O.boundaryStep (O.boundaryStep (O.boundaryStep (D.startFlagEmbedding O f))) := by
  apply Subtype.ext
  change D.raw1 (M.r0 f.val.val) =
    M.r1 (M.r0 (M.r1 (M.r0 (M.r1 (M.r0 f.val.val)))))
  rw [hx, D.raw1_x, D.r1_x, D.r0_a, D.r1_c, D.r0_tip]
  rfl

theorem boundaryStep_embedding_of_y (O : FaceOrientation M)
    (f : (D.faceOrientation O).StartFlag) (hy : M.r0 f.val.val = D.y) :
    D.startFlagEmbedding O ((D.faceOrientation O).boundaryStep f) =
      O.boundaryStep (O.boundaryStep (O.boundaryStep (D.startFlagEmbedding O f))) := by
  apply Subtype.ext
  change D.raw1 (M.r0 f.val.val) =
    M.r1 (M.r0 (M.r1 (M.r0 (M.r1 (M.r0 f.val.val)))))
  rw [hy, D.raw1_y, D.r1_y, D.r0_b, D.r1_tip]
  rfl

theorem boundaryStep_embedding_of_unspliced (O : FaceOrientation M)
    (f : (D.faceOrientation O).StartFlag)
    (hx : M.r0 f.val.val ≠ D.x) (hy : M.r0 f.val.val ≠ D.y) :
    D.startFlagEmbedding O ((D.faceOrientation O).boundaryStep f) =
      O.boundaryStep (D.startFlagEmbedding O f) := by
  apply Subtype.ext
  change D.raw1 (M.r0 f.val.val) = M.r1 (M.r0 f.val.val)
  exact D.raw1_eq_r1_of_ne
    (fun h => f.val.property ((D.removed_r0_iff _).mp h)) hx hy

end GinibreProducts.Ribbon.FlagMap.LocalLeafData
