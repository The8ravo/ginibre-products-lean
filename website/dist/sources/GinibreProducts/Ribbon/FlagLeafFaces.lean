import GinibreProducts.Ribbon.FlagLeafPruning
import Mathlib.Data.Setoid.Basic

/-!
# Face and corner transport under actual leaf removal

The retraction in `FlagLeafPruning` induces inverse maps on the actual face
quotients.  It also transports corner occurrences.  Three old corners meet
the deleted edge; they become the single new corner joining `x` to `y`.
Consequently corner transport is surjective, whereas face transport is an
equivalence.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap.LocalLeafData

variable {α : Type*} {M : FlagMap α} (D : M.LocalLeafData)

/-- The new corner crossing follows the entire old leaf boundary. -/
theorem old_face_x_y : M.faceSetoid D.x D.y := by
  have hxa : M.faceSetoid D.x D.a := by
    simpa only [D.r1_x] using M.face_r1 D.x
  have hac : M.faceSetoid D.a D.c := by
    simpa only [D.r0_a] using M.face_r0 D.a
  have hct : M.faceSetoid D.c D.tip := by
    simpa only [D.r1_c] using M.face_r1 D.c
  have htb : M.faceSetoid D.tip D.b := by
    simpa only [D.r0_tip] using M.face_r0 D.tip
  exact M.faceSetoid.trans hxa (M.faceSetoid.trans hac
    (M.faceSetoid.trans hct (M.faceSetoid.trans htb (M.face_r1 D.b))))

/-- Every retained corner step is an explicit old face path. -/
theorem old_face_raw1 (f : D.Alive) : M.faceSetoid f.val (D.raw1 f.val) := by
  classical
  by_cases hx : f.val = D.x
  · rw [hx, D.raw1_x]
    exact D.old_face_x_y
  · by_cases hy : f.val = D.y
    · rw [hy, D.raw1_y]
      exact M.faceSetoid.symm D.old_face_x_y
    · rw [D.raw1_eq_r1_of_ne f.property hx hy]
      exact M.face_r1 f.val

/-- Inclusion of surviving flags preserves actual face paths. -/
theorem old_face_of_new_face {f g : D.Alive}
    (h : D.map.faceSetoid f g) : M.faceSetoid f.val g.val :=
  Setoid.eqvGen_le (r := fun f g : D.Alive => D.map.r0 f = g ∨ D.map.r1 f = g)
    (s := Setoid.comap Subtype.val M.faceSetoid)
    (fun f _ h => by
      rcases h with rfl | rfl
      · exact M.face_r0 f.val
      · exact D.old_face_raw1 f) h

/-- An old corner either collapses to one flag or becomes a new corner.
This is stronger than the corresponding assertion about face paths. -/
theorem retract_corner_r1 (f : α) :
    D.map.cornerSetoid (D.retract f) (D.retract (M.r1 f)) := by
  classical
  change D.retract f = D.retract (M.r1 f) ∨
    D.map.r1 (D.retract f) = D.retract (M.r1 f)
  by_cases hf : D.removed f
  · rcases hf with rfl | rfl | rfl | rfl
    · apply Or.inr
      apply Subtype.ext
      change D.raw1 (D.retract D.c).val = (D.retract (M.r1 D.c)).val
      rw [D.r1_c, D.retract_val_c, D.retract_val_tip, D.raw1_x]
    · apply Or.inr
      apply Subtype.ext
      change D.raw1 (D.retract D.tip).val = (D.retract (M.r1 D.tip)).val
      rw [D.r1_tip, D.retract_val_tip, D.retract_val_c, D.raw1_y]
    · apply Or.inl
      apply Subtype.ext
      change (D.retract D.a).val = (D.retract D.x).val
      rw [D.retract_val_a, D.retract_val_of_alive D.x_alive]
    · apply Or.inl
      apply Subtype.ext
      change (D.retract D.b).val = (D.retract D.y).val
      rw [D.retract_val_b, D.retract_val_of_alive D.y_alive]
  · by_cases hx : f = D.x
    · subst f
      apply Or.inl
      apply Subtype.ext
      rw [D.r1_x, D.retract_val_of_alive D.x_alive, D.retract_val_a]
    · by_cases hy : f = D.y
      · subst f
        apply Or.inl
        apply Subtype.ext
        rw [D.r1_y, D.retract_val_of_alive D.y_alive, D.retract_val_b]
      · have hraw : D.raw1 f = M.r1 f := D.raw1_eq_r1_of_ne hf hx hy
        have hrf : ¬ D.removed (M.r1 f) := by
          intro hr
          apply hf
          apply (D.removed_raw1_iff f).mp
          rw [hraw]
          exact hr
        apply Or.inr
        apply Subtype.ext
        change D.raw1 (D.retract f).val = (D.retract (M.r1 f)).val
        rw [D.retract_val_of_alive hf, D.retract_val_of_alive hrf, hraw]

/-- Retracting an old corner preserves its supporting face. -/
theorem retract_face_r1 (f : α) :
    D.map.faceSetoid (D.retract f) (D.retract (M.r1 f)) := by
  have h := D.retract_corner_r1 f
  change D.retract f = D.retract (M.r1 f) ∨
    D.map.r1 (D.retract f) = D.retract (M.r1 f) at h
  rcases h with h | h
  · rw [← h]
  · rw [← h]
    exact D.map.face_r1 _

/-- An old side either collapses to one retained flag or remains a side. -/
theorem retract_side_r0 (f : α) :
    D.map.sideSetoid (D.retract f) (D.retract (M.r0 f)) := by
  classical
  change D.retract f = D.retract (M.r0 f) ∨
    D.map.r0 (D.retract f) = D.retract (M.r0 f)
  by_cases hf : D.removed f
  · apply Or.inl
    apply Subtype.ext
    rcases hf with rfl | rfl | rfl | rfl
    · change (D.retract D.c).val = (D.retract D.a).val
      rw [D.retract_val_c, D.retract_val_a]
    · rw [D.r0_tip, D.retract_val_tip, D.retract_val_b]
    · rw [D.r0_a, D.retract_val_a, D.retract_val_c]
    · rw [D.r0_b, D.retract_val_b, D.retract_val_tip]
  · have hrf : ¬ D.removed (M.r0 f) := by
      intro h
      exact hf ((D.removed_r0_iff f).mp h)
    apply Or.inr
    apply Subtype.ext
    change M.r0 (D.retract f).val = (D.retract (M.r0 f)).val
    rw [D.retract_val_of_alive hf, D.retract_val_of_alive hrf]

theorem retract_face_r0 (f : α) :
    D.map.faceSetoid (D.retract f) (D.retract (M.r0 f)) := by
  have h := D.retract_side_r0 f
  change D.retract f = D.retract (M.r0 f) ∨
    D.map.r0 (D.retract f) = D.retract (M.r0 f) at h
  rcases h with h | h
  · rw [← h]
  · rw [← h]
    exact D.map.face_r0 _

/-- The retraction sends every old face path to a new face path. -/
theorem new_face_of_old_face {f g : α} (h : M.faceSetoid f g) :
    D.map.faceSetoid (D.retract f) (D.retract g) :=
  Setoid.eqvGen_le (r := fun f g : α => M.r0 f = g ∨ M.r1 f = g)
    (s := Setoid.comap D.retract D.map.faceSetoid)
    (fun f _ h => by
      rcases h with rfl | rfl
      · exact D.retract_face_r0 f
      · exact D.retract_face_r1 f) h

/-- Inclusion of surviving flags induces a map from new faces to old faces. -/
noncomputable def faceToOld : D.map.Face → M.Face :=
  Quotient.lift (fun f => Quotient.mk M.faceSetoid f.val) (by
    intro f g h
    exact Quotient.sound (D.old_face_of_new_face h))

/-- Retraction induces a map from old faces to new faces. -/
noncomputable def faceFromOld : M.Face → D.map.Face :=
  Quotient.lift (fun f => Quotient.mk D.map.faceSetoid (D.retract f)) (by
    intro f g h
    exact Quotient.sound (D.new_face_of_old_face h))

/-- Leaf removal preserves the actual face quotient. -/
noncomputable def faceEquiv : M.Face ≃ D.map.Face where
  toFun := D.faceFromOld
  invFun := D.faceToOld
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h f =>
      change Quotient.mk M.faceSetoid (D.retract f).val =
        Quotient.mk M.faceSetoid f
      exact Quotient.sound (M.faceSetoid.symm (D.old_face_retract f))
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h f =>
      change Quotient.mk D.map.faceSetoid (D.retract f.val) =
        Quotient.mk D.map.faceSetoid f
      rw [D.retract_alive f]

@[simp] theorem faceEquiv_mk (f : α) :
    D.faceEquiv (Quotient.mk M.faceSetoid f) =
      Quotient.mk D.map.faceSetoid (D.retract f) := rfl

@[simp] theorem faceEquiv_mk_alive (f : D.Alive) :
    D.faceEquiv (Quotient.mk M.faceSetoid f.val) =
      Quotient.mk D.map.faceSetoid f := by
  rw [D.faceEquiv_mk, D.retract_alive f]

/-- Corner occurrences transport by the same explicit flag retraction. -/
noncomputable def cornerFromOld : M.Corner → D.map.Corner :=
  Quotient.lift (fun f => Quotient.mk D.map.cornerSetoid (D.retract f)) (by
    intro f g h
    apply Quotient.sound
    change f = g ∨ M.r1 f = g at h
    rcases h with rfl | rfl
    · exact D.map.cornerSetoid.refl _
    · exact D.retract_corner_r1 f)

@[simp] theorem cornerFromOld_mk (f : α) :
    D.cornerFromOld (Quotient.mk M.cornerSetoid f) =
      Quotient.mk D.map.cornerSetoid (D.retract f) := rfl

@[simp] theorem cornerFromOld_mk_alive (f : D.Alive) :
    D.cornerFromOld (Quotient.mk M.cornerSetoid f.val) =
      Quotient.mk D.map.cornerSetoid f := by
  rw [D.cornerFromOld_mk, D.retract_alive f]

/-- The transported corner lies on the corresponding preserved face. -/
theorem cornerFace_cornerFromOld (q : M.Corner) :
    D.map.cornerFace (D.cornerFromOld q) = D.faceEquiv (M.cornerFace q) := by
  induction q using Quotient.inductionOn with
  | h f => rfl

/-- The corner created by joining the two ends of the removed boundary. -/
noncomputable def attachmentCorner : D.map.Corner :=
  Quotient.mk D.map.cornerSetoid ⟨D.x, D.x_alive⟩

@[simp] theorem cornerFromOld_c :
    D.cornerFromOld (Quotient.mk M.cornerSetoid D.c) = D.attachmentCorner := by
  exact congrArg (Quotient.mk D.map.cornerSetoid)
    (Subtype.ext D.retract_val_c)

@[simp] theorem cornerFromOld_a :
    D.cornerFromOld (Quotient.mk M.cornerSetoid D.a) = D.attachmentCorner := by
  exact congrArg (Quotient.mk D.map.cornerSetoid)
    (Subtype.ext D.retract_val_a)

@[simp] theorem cornerFromOld_b :
    D.cornerFromOld (Quotient.mk M.cornerSetoid D.b) = D.attachmentCorner := by
  apply Quotient.sound
  apply Or.inr
  apply Subtype.ext
  change D.raw1 (D.retract D.b).val = D.x
  rw [D.retract_val_b, D.raw1_y]

end GinibreProducts.Ribbon.FlagMap.LocalLeafData
