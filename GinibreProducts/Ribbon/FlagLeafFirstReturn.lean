import GinibreProducts.Ribbon.FlagLeafFaces

set_option autoImplicit false

/-!
# The inherited cyclic order under actual leaf deletion

The surviving oriented boundary step is an old step unless it meets the
removed leaf excursion.  At either end of that excursion it is exactly
three old steps.  These are occurrence identities in the actual oriented
face circuit, stronger than preservation of its quotient face class.
-/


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

/-!
# The boundary splice is the first return to surviving flags

A deleted leaf excursion has exactly two intermediate side starts.  Both
are removed occurrences.  Thus the one-step/three-step boundary formulas
are minimal return formulas, not merely equalities between some powers.
-/


namespace GinibreProducts.Ribbon.FlagMap.LocalLeafData

variable {α : Type*} {M : FlagMap α} (D : M.LocalLeafData)

theorem mem_range_startFlagEmbedding_iff (O : FaceOrientation M) (f : O.StartFlag) :
    (∃ g, D.startFlagEmbedding O g = f) ↔ ¬ D.removed f.val := by
  constructor
  · rintro ⟨g, rfl⟩
    exact g.val.property
  · intro hf
    exact ⟨⟨⟨f.val, hf⟩, f.property⟩, rfl⟩

theorem not_mem_range_startFlagEmbedding_of_removed (O : FaceOrientation M)
    (f : O.StartFlag) (hf : D.removed f.val) :
    ¬ ∃ g, D.startFlagEmbedding O g = f := by
  intro h
  exact ((D.mem_range_startFlagEmbedding_iff O f).mp h) hf

theorem boundaryStep_removed_of_x (O : FaceOrientation M)
    (f : (D.faceOrientation O).StartFlag) (hx : M.r0 f.val.val = D.x) :
    D.removed (O.boundaryStep (D.startFlagEmbedding O f)).val := by
  change D.removed (M.r1 (M.r0 f.val.val))
  rw [hx, D.r1_x]
  exact Or.inr (Or.inr (Or.inl rfl))

theorem boundaryStep_twice_removed_of_x (O : FaceOrientation M)
    (f : (D.faceOrientation O).StartFlag) (hx : M.r0 f.val.val = D.x) :
    D.removed (O.boundaryStep (O.boundaryStep (D.startFlagEmbedding O f))).val := by
  change D.removed (M.r1 (M.r0 (M.r1 (M.r0 f.val.val))))
  rw [hx, D.r1_x, D.r0_a, D.r1_c]
  exact Or.inr (Or.inl rfl)

theorem boundaryStep_removed_of_y (O : FaceOrientation M)
    (f : (D.faceOrientation O).StartFlag) (hy : M.r0 f.val.val = D.y) :
    D.removed (O.boundaryStep (D.startFlagEmbedding O f)).val := by
  change D.removed (M.r1 (M.r0 f.val.val))
  rw [hy, D.r1_y]
  exact Or.inr (Or.inr (Or.inr rfl))

theorem boundaryStep_twice_removed_of_y (O : FaceOrientation M)
    (f : (D.faceOrientation O).StartFlag) (hy : M.r0 f.val.val = D.y) :
    D.removed (O.boundaryStep (O.boundaryStep (D.startFlagEmbedding O f))).val := by
  change D.removed (M.r1 (M.r0 (M.r1 (M.r0 f.val.val))))
  rw [hy, D.r1_y, D.r0_b, D.r1_tip]
  exact Or.inl rfl

/-- The actual next surviving occurrence is the least positive old iterate
that survives.  The return time is one or three, with all occurrences kept. -/
theorem boundaryStep_first_return (O : FaceOrientation M)
    (f : (D.faceOrientation O).StartFlag) :
    ∃ n : ℕ, 0 < n ∧
      D.startFlagEmbedding O ((D.faceOrientation O).boundaryStep f) =
        (O.boundaryStep^[n]) (D.startFlagEmbedding O f) ∧
      ∀ k : ℕ, 0 < k → k < n →
        ¬ ∃ g, D.startFlagEmbedding O g =
          (O.boundaryStep^[k]) (D.startFlagEmbedding O f) := by
  by_cases hx : M.r0 f.val.val = D.x
  · refine ⟨3, by omega, D.boundaryStep_embedding_of_x O f hx, ?_⟩
    intro k hk hkn
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · exact D.not_mem_range_startFlagEmbedding_of_removed O _
        (D.boundaryStep_removed_of_x O f hx)
    · exact D.not_mem_range_startFlagEmbedding_of_removed O _
        (D.boundaryStep_twice_removed_of_x O f hx)
  · by_cases hy : M.r0 f.val.val = D.y
    · refine ⟨3, by omega, D.boundaryStep_embedding_of_y O f hy, ?_⟩
      intro k hk hkn
      have hcases : k = 1 ∨ k = 2 := by omega
      rcases hcases with rfl | rfl
      · exact D.not_mem_range_startFlagEmbedding_of_removed O _
          (D.boundaryStep_removed_of_y O f hy)
      · exact D.not_mem_range_startFlagEmbedding_of_removed O _
          (D.boundaryStep_twice_removed_of_y O f hy)
    · refine ⟨1, by omega, D.boundaryStep_embedding_of_unspliced O f hx hy, ?_⟩
      intro k hk hkn
      omega

end GinibreProducts.Ribbon.FlagMap.LocalLeafData
