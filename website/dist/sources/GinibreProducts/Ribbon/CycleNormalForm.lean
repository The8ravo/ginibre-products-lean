import GinibreProducts.Ribbon.FlagSuppression

/-!
The actual four-flag normal forms of a one-vertex degree-two map.
The four flags and the face equivalences below are constructed from the
original involutions.  Neither orientability nor a surface classification
is an assumption.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type} (M : FlagMap α) [Fintype α]

/-- A one-vertex degree-two map has two actual half-edges. -/
theorem oneVertex_degreeTwo_card_halfedge
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) :
    Fintype.card M.toMultigraph.Dart = 2 := by
  have he := M.toMultigraph.edgeCount_eq_vertexCard_of_all_degree_two hdegree
  have hd := M.toMultigraph.card_dart_eq_two_mul_edgeCount
  rw [he, hvertex] at hd
  exact hd

/-- Every flag is one of the four distinct occurrences of the chosen strip. -/
theorem oneVertex_degreeTwo_flag_cases
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (c f : α) :
    f = c ∨ f = M.r0 c ∨ f = M.r2 c ∨ f = M.r0 (M.r2 c) := by
  classical
  let d0 : M.toMultigraph.Dart := Quotient.mk M.halfedgeSetoid c
  let d1 : M.toMultigraph.Dart := Quotient.mk M.halfedgeSetoid (M.r0 c)
  let q : M.toMultigraph.Dart := Quotient.mk M.halfedgeSetoid f
  have hne : d0 ≠ d1 := (M.halfedge_r0_ne c).symm
  have hpair : q = d0 ∨ q = d1 := by
    by_cases h0 : q = d0
    · exact Or.inl h0
    by_cases h1 : q = d1
    · exact Or.inr h1
    have hthree : 2 < (Finset.univ : Finset M.toMultigraph.Dart).card :=
      Finset.two_lt_card_iff.mpr ⟨d0, d1, q, Finset.mem_univ _,
        Finset.mem_univ _, Finset.mem_univ _, hne,
        (fun h => h0 (Eq.symm h)), (fun h => h1 (Eq.symm h))⟩
    have htwo := M.oneVertex_degreeTwo_card_halfedge hvertex hdegree
    rw [Finset.card_univ] at hthree
    omega
  rcases hpair with hf | hf
  · rcases (M.halfedge_mk_eq_iff f c).mp hf with hf | hf
    · exact Or.inl hf
    · have hf' : f = M.r2 c := by
        have hh := congrArg M.r2 hf
        rw [M.involutive2] at hh
        exact hh
      exact Or.inr (Or.inr (Or.inl hf'))
  · rcases (M.halfedge_mk_eq_iff f (M.r0 c)).mp hf with hf | hf
    · exact Or.inr (Or.inl hf)
    · have hf'' : f = M.r0 (M.r2 c) := by
        have hh := congrArg M.r2 hf
        rw [M.involutive2, ← M.commute02 c] at hh
        exact hh
      exact Or.inr (Or.inr (Or.inr hf''))

/-- The strip orbit is the entire flag set. -/
theorem oneVertex_degreeTwo_edgeFlags_eq_univ [DecidableEq α]
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (c : α) :
    M.edgeFlags c = Finset.univ := by
  ext f
  simp only [Finset.mem_univ, iff_true]
  simpa only [edgeFlags, Finset.mem_insert, Finset.mem_singleton] using
    M.oneVertex_degreeTwo_flag_cases hvertex hdegree c f

/-- Counting the actual strip orbit gives exactly four flags. -/
theorem oneVertex_degreeTwo_card_flags
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (c : α) :
    Fintype.card α = 4 := by
  classical
  have h := M.card_edgeFlags c
  rw [M.oneVertex_degreeTwo_edgeFlags_eq_univ hvertex hdegree c,
    Finset.card_univ] at h
  exact h

/-- Strip-side and endpoint coordinates, based at an actual flag. -/
def stripSquare (c : α) : Bool × Bool → α
  | (false, false) => c
  | (false, true) => M.r0 c
  | (true, false) => M.r2 c
  | (true, true) => M.r0 (M.r2 c)

omit [Fintype α] in
theorem stripSquare_injective (c : α) : Function.Injective (M.stripSquare c) := by
  have h01 : c ≠ M.r0 c := (M.free0 c).symm
  have h02 : c ≠ M.r2 c := (M.free2 c).symm
  have h03 : c ≠ M.r0 (M.r2 c) := (M.r0_r2_ne c).symm
  have h12 : M.r0 c ≠ M.r2 c := M.separated02 c
  have h13 : M.r0 c ≠ M.r0 (M.r2 c) := by
    intro h
    exact h02 (M.r0.injective h)
  have h23 : M.r2 c ≠ M.r0 (M.r2 c) := (M.free0 (M.r2 c)).symm
  rintro ⟨a, b⟩ ⟨d, e⟩ h
  cases a <;> cases b <;> cases d <;> cases e <;>
    simp_all [stripSquare]

/-- The four explicit strip flags give coordinates on the entire map. -/
noncomputable def oneVertex_degreeTwo_flagEquiv
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (c : α) :
    (Bool × Bool) ≃ α :=
  Equiv.ofBijective (M.stripSquare c) ⟨M.stripSquare_injective c, by
    intro f
    rcases M.oneVertex_degreeTwo_flag_cases hvertex hdegree c f with h | h | h | h
    · exact ⟨(false, false), h.symm⟩
    · exact ⟨(false, true), h.symm⟩
    · exact ⟨(true, false), h.symm⟩
    · exact ⟨(true, true), h.symm⟩⟩

@[simp] theorem oneVertex_degreeTwo_flagEquiv_apply
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (c : α) (b : Bool × Bool) :
    M.oneVertex_degreeTwo_flagEquiv hvertex hdegree c b = M.stripSquare c b := rfl

omit [Fintype α] in
theorem stripSquare_r0 (c : α) (b : Bool × Bool) :
    M.stripSquare c (b.1, !b.2) = M.r0 (M.stripSquare c b) := by
  rcases b with ⟨a, b⟩
  cases a <;> cases b <;>
    simp [stripSquare, M.involutive0 c, M.involutive0 (M.r2 c)]

omit [Fintype α] in
theorem stripSquare_r2 (c : α) (b : Bool × Bool) :
    M.stripSquare c (!b.1, b.2) = M.r2 (M.stripSquare c b) := by
  rcases b with ⟨a, b⟩
  cases a <;> cases b <;>
    simp [stripSquare, ← M.commute02 c, ← M.commute02 (M.r2 c), M.involutive2 c]

/-- The corner move has exactly the untwisted or twisted value at the base flag. -/
theorem oneVertex_degreeTwo_r1_cases
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (c : α) :
    M.r1 c = M.r0 c ∨ M.r1 c = M.r0 (M.r2 c) := by
  rcases M.oneVertex_degreeTwo_flag_cases hvertex hdegree c (M.r1 c) with
    h | h | h | h
  · exact (M.free1 c h).elim
  · exact Or.inl h
  · exact (M.r1_ne_r2_of_degree_two c (hdegree _) h).elim
  · exact Or.inr h

/-- In the untwisted case the corner and endpoint moves agree everywhere. -/
theorem oneVertex_degreeTwo_r1_eq_r0
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (c : α)
    (hc : M.r1 c = M.r0 c) (f : α) : M.r1 f = M.r0 f := by
  have h10 : M.r1 (M.r0 c) = c := by rw [← hc, M.involutive1]
  have h12 : M.r1 (M.r2 c) = M.r0 (M.r2 c) := by
    rw [M.commute12_of_degree_two c (hdegree _), hc, ← M.commute02 c]
  have h102 : M.r1 (M.r0 (M.r2 c)) = M.r2 c := by
    rw [← h12, M.involutive1]
  rcases M.oneVertex_degreeTwo_flag_cases hvertex hdegree c f with
    rfl | rfl | rfl | rfl
  · exact hc
  · rw [M.involutive0]
    exact h10
  · exact h12
  · rw [M.involutive0]
    exact h102

/-- In the twisted case the corner move is the product of the two strip moves. -/
theorem oneVertex_degreeTwo_r1_eq_r0_r2
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (c : α)
    (hc : M.r1 c = M.r0 (M.r2 c)) (f : α) :
    M.r1 f = M.r0 (M.r2 f) := by
  have h12 : M.r1 (M.r2 c) = M.r0 c := by
    rw [M.commute12_of_degree_two c (hdegree _), hc,
      ← M.commute02, M.involutive2]
  have h10 : M.r1 (M.r0 c) = M.r2 c := by rw [← h12, M.involutive1]
  have h102 : M.r1 (M.r0 (M.r2 c)) = c := by rw [← hc, M.involutive1]
  rcases M.oneVertex_degreeTwo_flag_cases hvertex hdegree c f with
    rfl | rfl | rfl | rfl
  · exact hc
  · rw [h10, ← M.commute02, M.involutive0]
  · rw [h12, M.involutive2]
  · rw [h102, ← M.commute02, M.involutive2, M.involutive0]

/-- The complete untwisted corner move in the explicit strip coordinates. -/
theorem oneVertex_degreeTwo_stripSquare_r1_untwisted
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (c : α)
    (hc : M.r1 c = M.r0 c) (b : Bool × Bool) :
    M.stripSquare c (b.1, !b.2) = M.r1 (M.stripSquare c b) := by
  rw [M.oneVertex_degreeTwo_r1_eq_r0 hvertex hdegree c hc]
  exact M.stripSquare_r0 c b

/-- The complete twisted corner move in the explicit strip coordinates. -/
theorem oneVertex_degreeTwo_stripSquare_r1_twisted
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (c : α)
    (hc : M.r1 c = M.r0 (M.r2 c)) (b : Bool × Bool) :
    M.stripSquare c (!b.1, !b.2) = M.r1 (M.stripSquare c b) := by
  rw [M.oneVertex_degreeTwo_r1_eq_r0_r2 hvertex hdegree c hc]
  calc
    M.stripSquare c (!b.1, !b.2) =
        M.r0 (M.stripSquare c (!b.1, b.2)) := M.stripSquare_r0 c (!b.1, b.2)
    _ = M.r0 (M.r2 (M.stripSquare c b)) := congrArg M.r0 (M.stripSquare_r2 c b)

/-- In the untwisted case the strip-side coordinate identifies the two
actual face classes. The inverse sends each Boolean to its explicit flag. -/
noncomputable def oneVertex_degreeTwo_faceEquiv_bool
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (c : α)
    (hc : M.r1 c = M.r0 c) : M.Face ≃ Bool := by
  let e := M.oneVertex_degreeTwo_flagEquiv hvertex hdegree c
  have h0 (b : Bool × Bool) : e (b.1, !b.2) = M.r0 (e b) :=
    M.stripSquare_r0 c b
  have hcoord (f : α) : (e.symm (M.r0 f)).1 = (e.symm f).1 := by
    have hh := congrArg e.symm (h0 (e.symm f))
    rw [e.symm_apply_apply, e.apply_symm_apply] at hh
    exact (congrArg Prod.fst hh).symm
  have hcoord1 (f : α) : (e.symm (M.r1 f)).1 = (e.symm f).1 := by
    rw [M.oneVertex_degreeTwo_r1_eq_r0 hvertex hdegree c hc]
    exact hcoord f
  let color : M.Face → Bool := Quotient.lift (fun f => (e.symm f).1) (by
    intro f g h
    change Relation.EqvGen (fun f g => M.r0 f = g ∨ M.r1 f = g) f g at h
    induction h with
    | rel f g h =>
        rcases h with rfl | rfl
        · exact (hcoord f).symm
        · exact (hcoord1 f).symm
    | refl f => rfl
    | symm f g _ ih => exact ih.symm
    | trans f g h _ _ hfg hgh => exact hfg.trans hgh)
  have hrep (b : Bool × Bool) :
      (Quotient.mk M.faceSetoid (e (b.1, false)) : M.Face) =
        Quotient.mk M.faceSetoid (e b) := by
    rcases b with ⟨a, b⟩
    cases b
    · rfl
    · apply Quotient.sound
      have hh := M.face_r0 (e (a, false))
      have he := h0 (a, false)
      change e (a, true) = M.r0 (e (a, false)) at he
      rw [← he] at hh
      exact hh
  refine
    { toFun := color
      invFun := fun b => Quotient.mk M.faceSetoid (e (b, false))
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    induction q using Quotient.inductionOn with
    | h f =>
      change (Quotient.mk M.faceSetoid (e ((e.symm f).1, false)) : M.Face) =
        Quotient.mk M.faceSetoid f
      exact (hrep (e.symm f)).trans
        (congrArg (fun x => (Quotient.mk M.faceSetoid x : M.Face))
          (e.apply_symm_apply f))
  · intro b
    change (e.symm (e (b, false))).1 = b
    rw [e.symm_apply_apply]

/-- In the twisted case every flag belongs to the base flag's face. -/
theorem oneVertex_degreeTwo_face_base_twisted
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (c : α)
    (hc : M.r1 c = M.r0 (M.r2 c)) (f : α) : M.faceSetoid c f := by
  have h02 : M.faceSetoid c (M.r0 (M.r2 c)) := by
    rw [← hc]
    exact M.face_r1 c
  have h2 : M.faceSetoid c (M.r2 c) := by
    have hstep := M.face_r0 (M.r0 (M.r2 c))
    rw [M.involutive0] at hstep
    exact M.faceSetoid.trans h02 hstep
  rcases M.oneVertex_degreeTwo_flag_cases hvertex hdegree c f with
    rfl | rfl | rfl | rfl
  · exact M.faceSetoid.refl _
  · exact M.face_r0 c
  · exact h2
  · exact h02

/-- The sole actual twisted face, with its base flag as explicit representative. -/
noncomputable def oneVertex_degreeTwo_faceEquiv_punit
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (c : α)
    (hc : M.r1 c = M.r0 (M.r2 c)) : M.Face ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := Quotient.mk M.faceSetoid c
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h f =>
      exact Quotient.sound
        (M.oneVertex_degreeTwo_face_base_twisted hvertex hdegree c hc f)
  right_inv q := by cases q; rfl

theorem oneVertex_degreeTwo_faceCard_untwisted
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (c : α)
    (hc : M.r1 c = M.r0 c) : Nat.card M.Face = 2 := by
  calc
    Nat.card M.Face = Nat.card Bool :=
      Nat.card_congr (M.oneVertex_degreeTwo_faceEquiv_bool hvertex hdegree c hc)
    _ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]

theorem oneVertex_degreeTwo_faceCard_twisted
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (c : α)
    (hc : M.r1 c = M.r0 (M.r2 c)) : Nat.card M.Face = 1 := by
  calc
    Nat.card M.Face = Nat.card PUnit.{1} :=
      Nat.card_congr (M.oneVertex_degreeTwo_faceEquiv_punit hvertex hdegree c hc)
    _ = 1 := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_unique

/-- The two real one-loop possibilities, classified using the actual face
quotient and the actual corner move at the chosen flag. -/
theorem oneVertex_degreeTwo_normal_form
    (hvertex : Fintype.card M.toMultigraph.Vertex = 1)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (c : α) :
    Fintype.card α = 4 ∧
      ((M.r1 c = M.r0 c ∧ Nat.card M.Face = 2) ∨
        (M.r1 c = M.r0 (M.r2 c) ∧ Nat.card M.Face = 1)) := by
  refine ⟨M.oneVertex_degreeTwo_card_flags hvertex hdegree c, ?_⟩
  rcases M.oneVertex_degreeTwo_r1_cases hvertex hdegree c with hc | hc
  · exact Or.inl ⟨hc, M.oneVertex_degreeTwo_faceCard_untwisted hvertex hdegree c hc⟩
  · exact Or.inr ⟨hc, M.oneVertex_degreeTwo_faceCard_twisted hvertex hdegree c hc⟩

end GinibreProducts.Ribbon.FlagMap
