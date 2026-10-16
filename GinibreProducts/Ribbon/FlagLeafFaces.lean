import GinibreProducts.Ribbon.FlagLeafPruning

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
    (h : D.map.faceSetoid f g) : M.faceSetoid f.val g.val := by
  change Relation.EqvGen
    (fun f g : D.Alive => D.map.r0 f = g ∨ D.map.r1 f = g) f g at h
  induction h with
  | rel f g h =>
      rcases h with rfl | rfl
      · exact M.face_r0 f.val
      · exact D.old_face_raw1 f
  | refl f => exact M.faceSetoid.refl _
  | symm f g _ ih => exact M.faceSetoid.symm ih
  | trans f g h _ _ hfg hgh => exact M.faceSetoid.trans hfg hgh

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
    exact D.map.faceSetoid.refl _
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
    exact D.map.faceSetoid.refl _
  · rw [← h]
    exact D.map.face_r0 _

/-- The retraction sends every old face path to a new face path. -/
theorem new_face_of_old_face {f g : α} (h : M.faceSetoid f g) :
    D.map.faceSetoid (D.retract f) (D.retract g) := by
  change Relation.EqvGen
    (fun f g : α => M.r0 f = g ∨ M.r1 f = g) f g at h
  induction h with
  | rel f g h =>
      rcases h with rfl | rfl
      · exact D.retract_face_r0 f
      · exact D.retract_face_r1 f
  | refl f => exact D.map.faceSetoid.refl _
  | symm f g _ ih => exact D.map.faceSetoid.symm ih
  | trans f g h _ _ hfg hgh => exact D.map.faceSetoid.trans hfg hgh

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

theorem cornerFromOld_surjective : Function.Surjective D.cornerFromOld := by
  intro q
  induction q using Quotient.inductionOn with
  | h f =>
    exact ⟨Quotient.mk M.cornerSetoid f.val, D.cornerFromOld_mk_alive f⟩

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

/-- Exactly the three old corners touching the removed edge merge at the
new attachment corner.  This counts occurrences, even on a repeated face. -/
theorem cornerFromOld_eq_attachment_iff (q : M.Corner) :
    D.cornerFromOld q = D.attachmentCorner ↔
      q = Quotient.mk M.cornerSetoid D.c ∨
      q = Quotient.mk M.cornerSetoid D.a ∨
      q = Quotient.mk M.cornerSetoid D.b := by
  induction q using Quotient.inductionOn with
  | h f =>
    constructor
    · intro h
      by_cases hf : D.removed f
      · rcases hf with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl (Quotient.sound (Or.inr D.r1_tip))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · have hr := Quotient.exact h
        change D.retract f = ⟨D.x, D.x_alive⟩ ∨
          D.map.r1 (D.retract f) = ⟨D.x, D.x_alive⟩ at hr
        rcases hr with hr | hr
        · have heq : f = D.x := by
            have hv := congrArg Subtype.val hr
            rw [D.retract_val_of_alive hf] at hv
            exact hv
          subst f
          exact Or.inr (Or.inl (Quotient.sound (Or.inr D.r1_x)))
        · have heq : f = D.y := by
            have hv := congrArg Subtype.val hr
            change D.raw1 (D.retract f).val = D.x at hv
            rw [D.retract_val_of_alive hf] at hv
            have hh := congrArg D.raw1 hv
            rw [D.raw1_involutive, D.raw1_x] at hh
            exact hh
          subst f
          exact Or.inr (Or.inr (Quotient.sound (Or.inr D.r1_y)))
    · intro h
      rcases h with h | h | h
      · rw [h]
        exact D.cornerFromOld_c
      · rw [h]
        exact D.cornerFromOld_a
      · rw [h]
        exact D.cornerFromOld_b

theorem old_corner_c_ne_a :
    (Quotient.mk M.cornerSetoid D.c : M.Corner) ≠
      Quotient.mk M.cornerSetoid D.a := by
  intro h
  have hr := Quotient.exact h
  change D.c = D.a ∨ M.r1 D.c = D.a at hr
  rcases hr with hr | hr
  · exact D.a_ne_c hr.symm
  · rw [D.r1_c] at hr
    exact D.a_ne_tip hr.symm

theorem old_corner_c_ne_b :
    (Quotient.mk M.cornerSetoid D.c : M.Corner) ≠
      Quotient.mk M.cornerSetoid D.b := by
  intro h
  have hr := Quotient.exact h
  change D.c = D.b ∨ M.r1 D.c = D.b at hr
  rcases hr with hr | hr
  · exact D.b_ne_c hr.symm
  · rw [D.r1_c] at hr
    exact D.b_ne_tip hr.symm

theorem old_corner_a_ne_b :
    (Quotient.mk M.cornerSetoid D.a : M.Corner) ≠
      Quotient.mk M.cornerSetoid D.b := by
  intro h
  have hr := Quotient.exact h
  change D.a = D.b ∨ M.r1 D.a = D.b at hr
  rcases hr with hr | hr
  · exact D.b_ne_a hr.symm
  · exact D.x_ne_b hr

/-- Away from the merged corner, a representative survives and the old
corner involution is retained at that representative. -/
theorem cornerFromOld_ne_attachment_conditions (f : α)
    (h : D.cornerFromOld (Quotient.mk M.cornerSetoid f) ≠ D.attachmentCorner) :
    ¬ D.removed f ∧ f ≠ D.x ∧ f ≠ D.y := by
  have hnot : ¬ ((Quotient.mk M.cornerSetoid f : M.Corner) =
      Quotient.mk M.cornerSetoid D.c ∨
    Quotient.mk M.cornerSetoid f = Quotient.mk M.cornerSetoid D.a ∨
    Quotient.mk M.cornerSetoid f = Quotient.mk M.cornerSetoid D.b) := by
    intro hh
    exact h ((D.cornerFromOld_eq_attachment_iff _).mpr hh)
  refine ⟨?_, ?_, ?_⟩
  · intro hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hnot (Or.inl rfl)
    · exact hnot (Or.inl (Quotient.sound (Or.inr D.r1_tip)))
    · exact hnot (Or.inr (Or.inl rfl))
    · exact hnot (Or.inr (Or.inr rfl))
  · intro hf
    subst f
    exact hnot (Or.inr (Or.inl (Quotient.sound (Or.inr D.r1_x))))
  · intro hf
    subst f
    exact hnot (Or.inr (Or.inr (Quotient.sound (Or.inr D.r1_y))))

/-- Each corner other than the attachment has exactly one old preimage. -/
theorem cornerFromOld_injective_off_attachment {q q' : M.Corner}
    (hq : D.cornerFromOld q ≠ D.attachmentCorner)
    (hq' : D.cornerFromOld q' ≠ D.attachmentCorner)
    (h : D.cornerFromOld q = D.cornerFromOld q') : q = q' := by
  induction q using Quotient.inductionOn with
  | h f =>
    induction q' using Quotient.inductionOn with
    | h g =>
      obtain ⟨hf, hfx, hfy⟩ := D.cornerFromOld_ne_attachment_conditions f hq
      obtain ⟨hg, _, _⟩ := D.cornerFromOld_ne_attachment_conditions g hq'
      have hr := Quotient.exact h
      change D.retract f = D.retract g ∨
        D.map.r1 (D.retract f) = D.retract g at hr
      apply Quotient.sound
      change f = g ∨ M.r1 f = g
      rcases hr with hr | hr
      · apply Or.inl
        have hv := congrArg Subtype.val hr
        rw [D.retract_val_of_alive hf, D.retract_val_of_alive hg] at hv
        exact hv
      · apply Or.inr
        have hv := congrArg Subtype.val hr
        change D.raw1 (D.retract f).val = (D.retract g).val at hv
        rw [D.retract_val_of_alive hf, D.retract_val_of_alive hg,
          D.raw1_eq_r1_of_ne hf hfx hfy] at hv
        exact hv

/-- Equality after corner transport identifies precisely the three old
attachment corners and makes no other identification. -/
theorem cornerFromOld_eq_iff (q q' : M.Corner) :
    D.cornerFromOld q = D.cornerFromOld q' ↔ q = q' ∨
      ((q = Quotient.mk M.cornerSetoid D.c ∨
        q = Quotient.mk M.cornerSetoid D.a ∨
        q = Quotient.mk M.cornerSetoid D.b) ∧
       (q' = Quotient.mk M.cornerSetoid D.c ∨
        q' = Quotient.mk M.cornerSetoid D.a ∨
        q' = Quotient.mk M.cornerSetoid D.b)) := by
  constructor
  · intro h
    by_cases hq : D.cornerFromOld q = D.attachmentCorner
    · exact Or.inr ⟨(D.cornerFromOld_eq_attachment_iff q).mp hq,
        (D.cornerFromOld_eq_attachment_iff q').mp (h.symm.trans hq)⟩
    · have hq' : D.cornerFromOld q' ≠ D.attachmentCorner := by
        intro hh
        exact hq (h.trans hh)
      exact Or.inl (D.cornerFromOld_injective_off_attachment hq hq' h)
  · intro h
    rcases h with rfl | ⟨hq, hq'⟩
    · rfl
    · exact ((D.cornerFromOld_eq_attachment_iff q).mpr hq).trans
        ((D.cornerFromOld_eq_attachment_iff q').mpr hq').symm

/-- Side occurrences also transport; a removed side retracts to a flag. -/
noncomputable def sideFromOld : M.Side → D.map.Side :=
  Quotient.lift (fun f => Quotient.mk D.map.sideSetoid (D.retract f)) (by
    intro f g h
    apply Quotient.sound
    change f = g ∨ M.r0 f = g at h
    rcases h with rfl | rfl
    · exact D.map.sideSetoid.refl _
    · exact D.retract_side_r0 f)

@[simp] theorem sideFromOld_mk_alive (f : D.Alive) :
    D.sideFromOld (Quotient.mk M.sideSetoid f.val) =
      Quotient.mk D.map.sideSetoid f := by
  change Quotient.mk D.map.sideSetoid (D.retract f.val) = _
  rw [D.retract_alive f]

theorem sideFromOld_surjective : Function.Surjective D.sideFromOld := by
  intro q
  induction q using Quotient.inductionOn with
  | h f =>
    exact ⟨Quotient.mk M.sideSetoid f.val, D.sideFromOld_mk_alive f⟩

theorem sideFace_sideFromOld (q : M.Side) :
    D.map.sideFace (D.sideFromOld q) = D.faceEquiv (M.sideFace q) := by
  induction q using Quotient.inductionOn with
  | h f => rfl

end GinibreProducts.Ribbon.FlagMap.LocalLeafData
