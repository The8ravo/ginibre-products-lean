import GinibreProducts.Ribbon.FlagDegreeOne
import GinibreProducts.Ribbon.Suppression

/-!
Faithful flag-map suppression. `LocalSuppressionData` records the local
square algebra at the vertex being removed. The retained involutions and
explicit inverse face quotient maps are constructed from these hypotheses.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type*} (M : FlagMap α)

/-- `center` is the entire vertex orbit removed by the splice.  At a degree-two
vertex, the four flags form an alternating square under `r1` and `r2`. -/
structure LocalSuppressionData where
  center : α → Prop
  stable1 : ∀ f, center (M.r1 f) ↔ center f
  stable2 : ∀ f, center (M.r2 f) ↔ center f
  external : ∀ f, center f → ¬ center (M.r0 f)
  commute12 : ∀ f, center f → M.r1 (M.r2 f) = M.r2 (M.r1 f)
  separated12 : ∀ f, center f → M.r1 f ≠ M.r2 f

namespace LocalSuppressionData

variable {M} (D : M.LocalSuppressionData)

abbrev Alive := {f : α // ¬ D.center f}

/-- Replace a two-edge passage through the center by one edge. -/
noncomputable def raw0 (f : α) : α := by
  classical
  exact if D.center (M.r0 f) then M.r0 (M.r1 (M.r0 f)) else M.r0 f

theorem raw0_of_center (f : α) (h : D.center (M.r0 f)) :
    D.raw0 f = M.r0 (M.r1 (M.r0 f)) := by
  classical
  simp only [raw0, if_pos h]

theorem raw0_of_not_center (f : α) (h : ¬ D.center (M.r0 f)) :
    D.raw0 f = M.r0 f := by
  classical
  simp only [raw0, if_neg h]

theorem raw0_survives (f : α) (_hf : ¬ D.center f) :
    ¬ D.center (D.raw0 f) := by
  classical
  by_cases hc : D.center (M.r0 f)
  · rw [D.raw0_of_center f hc]
    exact D.external _ ((D.stable1 _).mpr hc)
  · rw [D.raw0_of_not_center f hc]
    exact hc

theorem raw0_involutive (f : α) (hf : ¬ D.center f) :
    D.raw0 (D.raw0 f) = f := by
  classical
  by_cases hc : D.center (M.r0 f)
  · have hback : M.r0 (D.raw0 f) = M.r1 (M.r0 f) := by
      rw [D.raw0_of_center f hc, M.involutive0]
    have hcenter : D.center (M.r0 (D.raw0 f)) := by
      rw [hback]
      exact (D.stable1 _).mpr hc
    rw [D.raw0_of_center _ hcenter, hback, M.involutive1, M.involutive0]
  · have hback : M.r0 (D.raw0 f) = f := by
      rw [D.raw0_of_not_center f hc, M.involutive0]
    have hcenter : ¬ D.center (M.r0 (D.raw0 f)) := by
      rw [hback]
      exact hf
    rw [D.raw0_of_not_center _ hcenter, hback]

theorem raw0_free (f : α) : D.raw0 f ≠ f := by
  classical
  intro heq
  by_cases hc : D.center (M.r0 f)
  · rw [D.raw0_of_center f hc] at heq
    have hfix : M.r1 (M.r0 f) = M.r0 f := by
      have hh := congrArg M.r0 heq
      rw [M.involutive0] at hh
      exact hh
    exact M.free1 _ hfix
  · rw [D.raw0_of_not_center f hc] at heq
    exact M.free0 _ heq

theorem raw0_commute2 (f : α) :
    D.raw0 (M.r2 f) = M.r2 (D.raw0 f) := by
  classical
  by_cases hc : D.center (M.r0 f)
  · have hc2 : D.center (M.r0 (M.r2 f)) := by
      rw [M.commute02 f]
      exact (D.stable2 _).mpr hc
    rw [D.raw0_of_center _ hc2, D.raw0_of_center _ hc,
      M.commute02 f, D.commute12 _ hc]
    exact M.commute02 _
  · have hc2 : ¬ D.center (M.r0 (M.r2 f)) := by
      rw [M.commute02 f, D.stable2]
      exact hc
    rw [D.raw0_of_not_center _ hc2, D.raw0_of_not_center _ hc]
    exact M.commute02 _

theorem raw0_separated2 (f : α) : D.raw0 f ≠ M.r2 f := by
  classical
  intro heq
  by_cases hc : D.center (M.r0 f)
  · rw [D.raw0_of_center f hc] at heq
    have hbad : M.r1 (M.r0 f) = M.r2 (M.r0 f) := by
      have hh := congrArg M.r0 heq
      rw [M.involutive0, M.commute02 f] at hh
      exact hh
    exact D.separated12 _ hc hbad
  · rw [D.raw0_of_not_center f hc] at heq
    exact M.separated02 f heq

def r1 : Equiv.Perm D.Alive where
  toFun f := ⟨M.r1 f.val, fun hc => f.property ((D.stable1 _).mp hc)⟩
  invFun f := ⟨M.r1 f.val, fun hc => f.property ((D.stable1 _).mp hc)⟩
  left_inv f := Subtype.ext (M.involutive1 f.val)
  right_inv f := Subtype.ext (M.involutive1 f.val)

def r2 : Equiv.Perm D.Alive where
  toFun f := ⟨M.r2 f.val, fun hc => f.property ((D.stable2 _).mp hc)⟩
  invFun f := ⟨M.r2 f.val, fun hc => f.property ((D.stable2 _).mp hc)⟩
  left_inv f := Subtype.ext (M.involutive2 f.val)
  right_inv f := Subtype.ext (M.involutive2 f.val)

noncomputable def r0 : Equiv.Perm D.Alive where
  toFun f := ⟨D.raw0 f.val, D.raw0_survives f.val f.property⟩
  invFun f := ⟨D.raw0 f.val, D.raw0_survives f.val f.property⟩
  left_inv f := Subtype.ext (D.raw0_involutive f.val f.property)
  right_inv f := Subtype.ext (D.raw0_involutive f.val f.property)

/-- The actual suppressed flag map, retaining all flags outside the center. -/
noncomputable def map : FlagMap D.Alive where
  r0 := D.r0
  r1 := D.r1
  r2 := D.r2
  involutive0 f := Subtype.ext (D.raw0_involutive f.val f.property)
  involutive1 f := Subtype.ext (M.involutive1 f.val)
  involutive2 f := Subtype.ext (M.involutive2 f.val)
  free0 f h := D.raw0_free f.val (congrArg Subtype.val h)
  free1 f h := M.free1 f.val (congrArg Subtype.val h)
  free2 f h := M.free2 f.val (congrArg Subtype.val h)
  commute02 f := Subtype.ext (D.raw0_commute2 f.val)
  separated02 f h := D.raw0_separated2 f.val (congrArg Subtype.val h)

/-- Every new edge step is an explicit old face path. -/
theorem old_face_raw0 (f : α) : M.faceSetoid f (D.raw0 f) := by
  classical
  by_cases hc : D.center (M.r0 f)
  · rw [D.raw0_of_center f hc]
    exact M.faceSetoid.trans (M.face_r0 f)
      (M.faceSetoid.trans (M.face_r1 (M.r0 f))
        (M.face_r0 (M.r1 (M.r0 f))))
  · rw [D.raw0_of_not_center f hc]
    exact M.face_r0 f

/-- Move each removed flag across its old edge.  This is the concrete
retraction used to identify face quotients and full connectivity systems. -/
noncomputable def retract (f : α) : D.Alive := by
  classical
  exact if hf : D.center f then ⟨M.r0 f, D.external f hf⟩ else ⟨f, hf⟩

theorem retract_val_of_center (f : α) (hf : D.center f) :
    (D.retract f).val = M.r0 f := by
  classical
  simp only [retract, dif_pos hf]

theorem retract_val_of_not_center (f : α) (hf : ¬ D.center f) :
    (D.retract f).val = f := by
  classical
  simp only [retract, dif_neg hf]

theorem retract_alive (f : D.Alive) : D.retract f.val = f := by
  apply Subtype.ext
  exact D.retract_val_of_not_center f.val f.property

theorem old_face_retract (f : α) : M.faceSetoid f (D.retract f).val := by
  classical
  by_cases hf : D.center f
  · rw [D.retract_val_of_center f hf]
    exact M.face_r0 f
  · simpa only [D.retract_val_of_not_center f hf] using M.faceSetoid.refl f

theorem old_face_of_new_face {f g : D.Alive}
    (h : D.map.faceSetoid f g) : M.faceSetoid f.val g.val := by
  change Relation.EqvGen
    (fun f g : D.Alive => D.map.r0 f = g ∨ D.map.r1 f = g) f g at h
  induction h with
  | rel f g h =>
      rcases h with rfl | rfl
      · exact D.old_face_raw0 f.val
      · exact M.face_r1 f.val
  | refl f => exact M.faceSetoid.refl _
  | symm f g _ ih => exact M.faceSetoid.symm ih
  | trans f g h _ _ hfg hgh => exact M.faceSetoid.trans hfg hgh

/-- An old edge step either remains an edge step or retracts to one flag. -/
theorem retract_face_r0 (f : α) :
    D.map.faceSetoid (D.retract f) (D.retract (M.r0 f)) := by
  classical
  by_cases hf : D.center f
  · have hg : ¬ D.center (M.r0 f) := D.external f hf
    have heq : D.retract (M.r0 f) = D.retract f := by
      apply Subtype.ext
      rw [D.retract_val_of_not_center _ hg, D.retract_val_of_center _ hf]
    simpa only [heq] using D.map.faceSetoid.refl (D.retract f)
  · by_cases hg : D.center (M.r0 f)
    · have heq : D.retract (M.r0 f) = D.retract f := by
        apply Subtype.ext
        rw [D.retract_val_of_center _ hg,
          D.retract_val_of_not_center _ hf, M.involutive0]
      simpa only [heq] using D.map.faceSetoid.refl (D.retract f)
    · have heq : D.map.r0 (D.retract f) = D.retract (M.r0 f) := by
        apply Subtype.ext
        change D.raw0 (D.retract f).val = (D.retract (M.r0 f)).val
        rw [D.retract_val_of_not_center _ hf,
          D.raw0_of_not_center _ hg, D.retract_val_of_not_center _ hg]
      rw [← heq]
      exact D.map.face_r0 _

/-- At the removed vertex, an old corner retracts to the new edge. -/
theorem retract_face_r1 (f : α) :
    D.map.faceSetoid (D.retract f) (D.retract (M.r1 f)) := by
  classical
  by_cases hf : D.center f
  · have hg : D.center (M.r1 f) := (D.stable1 f).mpr hf
    have hback : D.center (M.r0 (M.r0 f)) := by
      rw [M.involutive0]
      exact hf
    have heq : D.map.r0 (D.retract f) = D.retract (M.r1 f) := by
      apply Subtype.ext
      change D.raw0 (D.retract f).val = (D.retract (M.r1 f)).val
      rw [D.retract_val_of_center _ hf, D.raw0_of_center _ hback,
        M.involutive0, D.retract_val_of_center _ hg]
    rw [← heq]
    exact D.map.face_r0 _
  · have hg : ¬ D.center (M.r1 f) := fun h => hf ((D.stable1 f).mp h)
    have heq : D.map.r1 (D.retract f) = D.retract (M.r1 f) := by
      apply Subtype.ext
      change M.r1 (D.retract f).val = (D.retract (M.r1 f)).val
      rw [D.retract_val_of_not_center _ hf, D.retract_val_of_not_center _ hg]
    rw [← heq]
    exact D.map.face_r1 _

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

/-- Inclusion of surviving flags induces a map from new to old faces. -/
noncomputable def faceToOld : D.map.Face → M.Face :=
  Quotient.lift (fun f => Quotient.mk M.faceSetoid f.val) (by
    intro f g h
    exact Quotient.sound (D.old_face_of_new_face h))

/-- The explicit retraction induces a map from old to new faces. -/
noncomputable def faceFromOld : M.Face → D.map.Face :=
  Quotient.lift (fun f => Quotient.mk D.map.faceSetoid (D.retract f)) (by
    intro f g h
    exact Quotient.sound (D.new_face_of_old_face h))

/-- Suppression preserves the actual face quotient, by inverse quotient maps. -/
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

/-!
Full flag connectivity uses the same retraction: the `r0` and `r1` cases are
the two lemmas above, now regarded as full-system paths. An old `r2` step
outside the center remains `r2`; inside it becomes `r2`, because
`r0 (r2 f) = r2 (r0 f)`. Surjectivity of `retract` is `retract_alive`.

No orientability, genus, or surface-homeomorphism claim is assumed here.
-/

end LocalSuppressionData
end GinibreProducts.Ribbon.FlagMap



namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type} (M : FlagMap α) [Fintype α]

theorem r1_ne_r2_of_degree_two (c : α)
    (hdegree : M.toMultigraph.degree
      (Quotient.mk M.vertexSetoid c) = 2) :
    M.r1 c ≠ M.r2 c := by
  intro h
  have hd1 := M.degree_eq_one_of_r1_eq_r2 c h
  rw [hdegree] at hd1
  omega

theorem commute12_of_degree_two (c : α)
    (hdegree : M.toMultigraph.degree
      (Quotient.mk M.vertexSetoid c) = 2) :
    M.r1 (M.r2 c) = M.r2 (M.r1 c) := by
  classical
  letI : DecidableEq M.toMultigraph.Dart := M.toMultigraph.dartDecidableEq
  have hsep := M.r1_ne_r2_of_degree_two c hdegree
  let d0 : M.toMultigraph.Dart := Quotient.mk M.halfedgeSetoid c
  let d1 : M.toMultigraph.Dart := Quotient.mk M.halfedgeSetoid (M.r1 c)
  let S : Finset M.toMultigraph.Dart := Finset.univ.filter fun d =>
    M.toMultigraph.vertex d = Quotient.mk M.vertexSetoid c
  change S.card = 2 at hdegree
  have hd0 : d0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hd1 : d1 ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change (Quotient.mk M.vertexSetoid (M.r1 c) : M.Vertex) =
      Quotient.mk M.vertexSetoid c
    exact Quotient.sound (M.vertexSetoid.symm (M.vertex_r1 c))
  have hne : d0 ≠ d1 := by
    intro hh
    rcases (M.halfedge_mk_eq_iff c (M.r1 c)).mp hh with hh | hh
    · exact M.free1 c hh.symm
    · exact hsep hh.symm
  have hd2 : (Quotient.mk M.halfedgeSetoid (M.r1 (M.r2 c)) :
      M.toMultigraph.Dart) ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change (Quotient.mk M.vertexSetoid (M.r1 (M.r2 c)) : M.Vertex) =
      Quotient.mk M.vertexSetoid c
    apply Quotient.sound
    exact M.vertexSetoid.trans
      (M.vertexSetoid.symm (M.vertex_r1 (M.r2 c)))
      (M.vertexSetoid.symm (M.vertex_r2 c))
  have hd2pair :
      (Quotient.mk M.halfedgeSetoid (M.r1 (M.r2 c)) : M.toMultigraph.Dart) = d0 ∨
        (Quotient.mk M.halfedgeSetoid (M.r1 (M.r2 c)) : M.toMultigraph.Dart) = d1 := by
    by_cases h0 :
        (Quotient.mk M.halfedgeSetoid (M.r1 (M.r2 c)) : M.toMultigraph.Dart) = d0
    · exact Or.inl h0
    by_cases h1 :
        (Quotient.mk M.halfedgeSetoid (M.r1 (M.r2 c)) : M.toMultigraph.Dart) = d1
    · exact Or.inr h1
    have hthree : 2 < S.card := Finset.two_lt_card_iff.mpr
      ⟨d0, d1, Quotient.mk M.halfedgeSetoid (M.r1 (M.r2 c)),
        hd0, hd1, hd2, hne, (fun h => h0 (Eq.symm h)),
        (fun h => h1 (Eq.symm h))⟩
    omega
  rcases hd2pair with hh | hh
  · rcases (M.halfedge_mk_eq_iff (M.r1 (M.r2 c)) c).mp hh with hh | hh
    · have hs : M.r2 c = M.r1 c := by
        have h' := congrArg M.r1 hh
        rw [M.involutive1] at h'
        exact h'
      exact (hsep hs.symm).elim
    · have hs : M.r1 (M.r2 c) = M.r2 c := by
        have h' := congrArg M.r2 hh
        rw [M.involutive2] at h'
        exact h'
      exact (M.free1 (M.r2 c) hs).elim
  · rcases (M.halfedge_mk_eq_iff (M.r1 (M.r2 c)) (M.r1 c)).mp hh
      with hh | hh
    · exact (M.free2 c (M.r1.injective hh)).elim
    · calc
        M.r1 (M.r2 c) = M.r2 (M.r2 (M.r1 (M.r2 c))) :=
          (M.involutive2 _).symm
        _ = M.r2 (M.r1 c) := congrArg M.r2 hh

end GinibreProducts.Ribbon.FlagMap

namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type} (M : FlagMap α) [Fintype α]

/-- The two actual halfedges at a degree-two vertex, with the second chosen by
crossing one polygon corner from the first. -/
theorem incident_iff_pair_of_degree_two (c : α)
    (hdegree : M.toMultigraph.degree
      (Quotient.mk M.vertexSetoid c) = 2) (d : M.toMultigraph.Dart) :
    M.toMultigraph.vertex d = Quotient.mk M.vertexSetoid c ↔
      d = Quotient.mk M.halfedgeSetoid c ∨
      d = Quotient.mk M.halfedgeSetoid (M.r1 c) := by
  classical
  let d0 : M.toMultigraph.Dart := Quotient.mk M.halfedgeSetoid c
  let d1 : M.toMultigraph.Dart := Quotient.mk M.halfedgeSetoid (M.r1 c)
  let S : Finset M.toMultigraph.Dart := Finset.univ.filter fun e =>
    M.toMultigraph.vertex e = Quotient.mk M.vertexSetoid c
  have hd0 : d0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hd1 : d1 ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    exact Quotient.sound (M.vertexSetoid.symm (M.vertex_r1 c))
  have hne : d0 ≠ d1 := by
    intro h
    rcases (M.halfedge_mk_eq_iff c (M.r1 c)).mp h with h | h
    · exact M.free1 c h.symm
    · exact M.r1_ne_r2_of_degree_two c hdegree h.symm
  have hsub : ({d0, d1} : Finset M.toMultigraph.Dart) ⊆ S := by
    intro e he
    rcases Finset.mem_insert.mp he with he | he
    · simpa only [he] using hd0
    · simpa only [Finset.mem_singleton.mp he] using hd1
  have hpair : ({d0, d1} : Finset M.toMultigraph.Dart).card = 2 := by
    simp [hne]
  have hcard : S.card = 2 := hdegree
  have hS : S = {d0, d1} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hmem : d ∈ S ↔ d = d0 ∨ d = d1 := by
    rw [hS]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, d0, d1] using hmem

/-- Connectivity and a surviving high-degree vertex rule out center loops,
so every center flag leaves the vertex under `r0`. -/
theorem flag_exit_of_degree_two_connected_high (v : M.Vertex)
    (hdegree : M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected)
    (hhigh : ∃ w : M.toMultigraph.Vertex, 3 ≤ M.toMultigraph.degree w) :
    ∀ f : α, (Quotient.mk M.vertexSetoid f : M.Vertex) = v →
      (Quotient.mk M.vertexSetoid (M.r0 f) : M.Vertex) ≠ v := by
  have hother : ∃ w : M.toMultigraph.Vertex, w ≠ v := by
    obtain ⟨w, hw⟩ := hhigh
    refine ⟨w, ?_⟩
    intro heq
    rw [heq, hdegree] at hw
    omega
  have hexternal := M.toMultigraph.external_of_degree_two_connected
    v hdegree hconn hother
  intro f hf
  exact hexternal (Quotient.mk M.halfedgeSetoid f) hf

/-- Pointwise degree-two algebra supplies all local splice hypotheses.  The
externality premise is exactly the conclusion of the previous theorem. -/
noncomputable def localSuppressionDataOfDegreeTwo (v : M.Vertex)
    (hdegree : M.toMultigraph.degree v = 2)
    (hexternal : ∀ f : α,
      (Quotient.mk M.vertexSetoid f : M.Vertex) = v →
      (Quotient.mk M.vertexSetoid (M.r0 f) : M.Vertex) ≠ v) :
    M.LocalSuppressionData where
  center f := (Quotient.mk M.vertexSetoid f : M.Vertex) = v
  stable1 f := by
    have heq : (Quotient.mk M.vertexSetoid (M.r1 f) : M.Vertex) =
        Quotient.mk M.vertexSetoid f :=
      Quotient.sound (M.vertexSetoid.symm (M.vertex_r1 f))
    rw [heq]
  stable2 f := by
    have heq : (Quotient.mk M.vertexSetoid (M.r2 f) : M.Vertex) =
        Quotient.mk M.vertexSetoid f :=
      Quotient.sound (M.vertexSetoid.symm (M.vertex_r2 f))
    rw [heq]
  external := hexternal
  commute12 f hf := by
    apply M.commute12_of_degree_two f
    rw [hf]
    exact hdegree
  separated12 f hf := by
    apply M.r1_ne_r2_of_degree_two f
    rw [hf]
    exact hdegree

noncomputable def localSuppressionDataOfDegreeTwoConnectedHigh (v : M.Vertex)
    (hdegree : M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected)
    (hhigh : ∃ w : M.toMultigraph.Vertex, 3 ≤ M.toMultigraph.degree w) :
    M.LocalSuppressionData :=
  M.localSuppressionDataOfDegreeTwo v hdegree
    (M.flag_exit_of_degree_two_connected_high v hdegree hconn hhigh)

/-- A literal incidence suppression using the two halfedges joined by the
center's `r1` move.  These are exactly the halfedges paired by `raw0`. -/
noncomputable def suppressionDataAtFlag (c : α)
    (hdegree : M.toMultigraph.degree
      (Quotient.mk M.vertexSetoid c) = 2)
    (hexternal : ∀ f : α,
      (Quotient.mk M.vertexSetoid f : M.Vertex) =
        Quotient.mk M.vertexSetoid c →
      (Quotient.mk M.vertexSetoid (M.r0 f) : M.Vertex) ≠
        Quotient.mk M.vertexSetoid c) :
    FiniteMultigraph.SuppressionData M.toMultigraph where
  center := Quotient.mk M.vertexSetoid c
  left := Quotient.mk M.halfedgeSetoid c
  right := Quotient.mk M.halfedgeSetoid (M.r1 c)
  distinct := by
    intro h
    rcases (M.halfedge_mk_eq_iff c (M.r1 c)).mp h with h | h
    · exact M.free1 c h.symm
    · exact M.r1_ne_r2_of_degree_two c hdegree h.symm
  incident := M.incident_iff_pair_of_degree_two c hdegree
  left_external := hexternal c rfl
  right_external := hexternal (M.r1 c)
    (Quotient.sound (M.vertexSetoid.symm (M.vertex_r1 c)))

end GinibreProducts.Ribbon.FlagMap

namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type*} (M : FlagMap α)

theorem system_connected_of_face {f g : α} (h : M.faceSetoid f g) :
    M.system.Connected f g := by
  change Relation.EqvGen (fun f g => M.r0 f = g ∨ M.r1 f = g) f g at h
  induction h with
  | rel f g h =>
      rcases h with rfl | rfl
      · exact M.system.connected_generator 0 f
      · exact M.system.connected_generator 1 f
  | refl f => exact M.system.connected_refl f
  | symm f g _ ih => exact M.system.connected_symm ih
  | trans f g h _ _ hfg hgh => exact M.system.connected_trans hfg hgh

namespace LocalSuppressionData

variable {M} (D : M.LocalSuppressionData)

theorem retract_r2 (f : α) : D.map.r2 (D.retract f) = D.retract (M.r2 f) := by
  classical
  apply Subtype.ext
  change M.r2 (D.retract f).val = (D.retract (M.r2 f)).val
  by_cases hf : D.center f
  · have h2 := (D.stable2 f).mpr hf
    rw [D.retract_val_of_center _ hf, D.retract_val_of_center _ h2]
    exact (M.commute02 f).symm
  · have h2 : ¬ D.center (M.r2 f) := fun h => hf ((D.stable2 f).mp h)
    rw [D.retract_val_of_not_center _ hf, D.retract_val_of_not_center _ h2]

theorem retract_system_connected {f g : α} (h : M.system.Connected f g) :
    D.map.system.Connected (D.retract f) (D.retract g) := by
  change Relation.EqvGen M.system.Step f g at h
  induction h with
  | rel f g h =>
      rcases h with ⟨i, rfl⟩
      refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) i
      · exact D.map.system_connected_of_face (D.retract_face_r0 f)
      · exact D.map.system_connected_of_face (D.retract_face_r1 f)
      · change D.map.system.Connected (D.retract f) (D.retract (M.r2 f))
        rw [← D.retract_r2 f]
        exact D.map.system.connected_generator 2 (D.retract f)
  | refl f => exact D.map.system.connected_refl _
  | symm f g _ ih => exact D.map.system.connected_symm ih
  | trans f g h _ _ hfg hgh => exact D.map.system.connected_trans hfg hgh

theorem map_system_connected (hM : M.system.IsConnected) : D.map.system.IsConnected := by
  intro f g
  have h := D.retract_system_connected (hM f.val g.val)
  rw [D.retract_alive f, D.retract_alive g] at h
  exact h

theorem alive_nonempty [Nonempty α] : Nonempty D.Alive := by
  obtain ⟨f⟩ := ‹Nonempty α›
  exact ⟨D.retract f⟩

end LocalSuppressionData
end GinibreProducts.Ribbon.FlagMap

namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type} (M : FlagMap α) [Fintype α]

/-- A degree-two vertex on a connected cycle also admits the splice until
only one vertex remains; no high-degree vertex is needed for this case. -/
theorem flag_exit_of_degree_two_connected_other (v : M.Vertex)
    (hdegree : M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected)
    (hother : ∃ w : M.toMultigraph.Vertex, w ≠ v) :
    ∀ f : α, (Quotient.mk M.vertexSetoid f : M.Vertex) = v →
      (Quotient.mk M.vertexSetoid (M.r0 f) : M.Vertex) ≠ v := by
  have he := M.toMultigraph.external_of_degree_two_connected v hdegree hconn hother
  intro f hf
  exact he (Quotient.mk M.halfedgeSetoid f) hf

noncomputable def localSuppressionDataOfDegreeTwoConnectedOther (v : M.Vertex)
    (hdegree : M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected)
    (hother : ∃ w : M.toMultigraph.Vertex, w ≠ v) : M.LocalSuppressionData :=
  M.localSuppressionDataOfDegreeTwo v hdegree
    (M.flag_exit_of_degree_two_connected_other v hdegree hconn hother)

end GinibreProducts.Ribbon.FlagMap



