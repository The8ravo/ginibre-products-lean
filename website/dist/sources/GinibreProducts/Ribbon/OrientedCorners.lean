import GinibreProducts.Ribbon.FaceOrientation

/-!
# Following-side ownership on an oriented flag map

A two-colouring reversed by an involution chooses exactly one representative
of every involution pair.  Applying this single construction to the corner
and side involutions assigns each corner to the side immediately following
it in the prescribed face direction.  It applies to arbitrary flag types,
including the surviving flags of a pruned map.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

namespace InvolutionPairColoring

variable {α : Type*}

/-- Choose the start-coloured representative of an involution pair. -/
def start (p : Equiv.Perm α) (endpoint : α → Bool) (f : α) : α :=
  if endpoint f then p f else f

theorem endpoint_start (p : Equiv.Perm α) (endpoint : α → Bool)
    (flip : ∀ f, endpoint (p f) = !(endpoint f)) (f : α) :
    endpoint (start p endpoint f) = false := by
  cases h : endpoint f <;> simp [start, h, flip]

theorem start_flip (p : Equiv.Perm α) (hp : Function.Involutive p)
    (endpoint : α → Bool) (flip : ∀ f, endpoint (p f) = !(endpoint f))
    (f : α) : start p endpoint (p f) = start p endpoint f := by
  cases h : endpoint f <;> simp [start, h, flip]
  exact hp f

theorem start_of_false (p : Equiv.Perm α) (endpoint : α → Bool)
    {f : α} (h : endpoint f = false) : start p endpoint f = f := by
  simp [start, h]

theorem start_of_true (p : Equiv.Perm α) (endpoint : α → Bool)
    {f : α} (h : endpoint f = true) : start p endpoint f = p f := by
  simp [start, h]

/-- Each pair has one and only one start-coloured endpoint occurrence. -/
def quotientStartEquiv (p : Equiv.Perm α) (hp : Function.Involutive p)
    (endpoint : α → Bool) (flip : ∀ f, endpoint (p f) = !(endpoint f)) :
    Quotient (involutionSetoid p hp) ≃ {f : α // endpoint f = false} where
  toFun := Quotient.lift
    (fun f => ⟨start p endpoint f, endpoint_start p endpoint flip f⟩) (by
      intro f g h
      apply Subtype.ext
      rcases h with rfl | h
      · rfl
      · subst g
        exact (start_flip p hp endpoint flip f).symm)
  invFun f := Quotient.mk (involutionSetoid p hp) f.val
  left_inv q := by
    refine Quotient.inductionOn q ?_
    intro f
    change Quotient.mk (involutionSetoid p hp) (start p endpoint f) =
      Quotient.mk (involutionSetoid p hp) f
    cases h : endpoint f
    · rw [start_of_false p endpoint h]
    · rw [start_of_true p endpoint h]
      exact Quotient.sound (Or.inr (hp f))
  right_inv f := by
    apply Subtype.ext
    exact start_of_false p endpoint f.property

@[simp] theorem quotientStartEquiv_mk_val (p : Equiv.Perm α)
    (hp : Function.Involutive p) (endpoint : α → Bool)
    (flip : ∀ f, endpoint (p f) = !(endpoint f)) (f : α) :
    (quotientStartEquiv p hp endpoint flip
      (Quotient.mk (involutionSetoid p hp) f)).val =
      start p endpoint f := rfl

@[simp] theorem quotientStartEquiv_symm_apply (p : Equiv.Perm α)
    (hp : Function.Involutive p) (endpoint : α → Bool)
    (flip : ∀ f, endpoint (p f) = !(endpoint f))
    (f : {f : α // endpoint f = false}) :
    (quotientStartEquiv p hp endpoint flip).symm f =
      Quotient.mk (involutionSetoid p hp) f.val := rfl

end InvolutionPairColoring

namespace FaceOrientation

variable {α : Type*} {M : FlagMap α} (O : FaceOrientation M)

/-- The unique start endpoint of an actual corner occurrence. -/
def cornerStartEquiv : M.Corner ≃ O.StartFlag :=
  InvolutionPairColoring.quotientStartEquiv M.r1 M.involutive1 O.endpoint O.corner

/-- The unique start endpoint of an actual side occurrence. -/
def sideStartEquiv : M.Side ≃ O.StartFlag :=
  InvolutionPairColoring.quotientStartEquiv M.r0 M.involutive0 O.endpoint O.along

@[simp] theorem cornerStartEquiv_symm_apply (f : O.StartFlag) :
    O.cornerStartEquiv.symm f = Quotient.mk M.cornerSetoid f.val := rfl

@[simp] theorem sideStartEquiv_symm_apply (f : O.StartFlag) :
    O.sideStartEquiv.symm f = Quotient.mk M.sideSetoid f.val := rfl

/-- Assign a corner to the side immediately following it in face orientation. -/
def cornerFollowingSideEquiv : M.Corner ≃ M.Side :=
  O.cornerStartEquiv.trans O.sideStartEquiv.symm

@[simp] theorem cornerFollowingSideEquiv_mk (f : α) :
    O.cornerFollowingSideEquiv (Quotient.mk M.cornerSetoid f) =
      Quotient.mk M.sideSetoid
        (InvolutionPairColoring.start M.r1 O.endpoint f) := rfl

@[simp] theorem cornerFollowingSideEquiv_symm_mk (f : α) :
    O.cornerFollowingSideEquiv.symm (Quotient.mk M.sideSetoid f) =
      Quotient.mk M.cornerSetoid
        (InvolutionPairColoring.start M.r0 O.endpoint f) := rfl

/-- At a side's start endpoint, ownership assigns the preceding corner to
that very side occurrence. -/
theorem cornerFollowingSideEquiv_start (f : O.StartFlag) :
    O.cornerFollowingSideEquiv (Quotient.mk M.cornerSetoid f.val) =
      Quotient.mk M.sideSetoid f.val := by
  rw [O.cornerFollowingSideEquiv_mk,
    InvolutionPairColoring.start_of_false M.r1 O.endpoint f.property]

/-- The corner after traversing a side belongs to the next oriented side. -/
theorem cornerFollowingSideEquiv_after_side (f : O.StartFlag) :
    O.cornerFollowingSideEquiv (Quotient.mk M.cornerSetoid (M.r0 f.val)) =
      Quotient.mk M.sideSetoid (O.boundaryStep f).val := by
  rw [O.cornerFollowingSideEquiv_mk]
  have h : O.endpoint (M.r0 f.val) = true := by
    rw [O.along, f.property]
    rfl
  rw [InvolutionPairColoring.start_of_true M.r1 O.endpoint h]
  rfl

/-- Following-side ownership remains on the actual face quotient. -/
theorem cornerFollowingSideEquiv_face (c : M.Corner) :
    M.sideFace (O.cornerFollowingSideEquiv c) = M.cornerFace c := by
  refine Quotient.inductionOn c ?_
  intro f
  change Quotient.mk M.faceSetoid
      (InvolutionPairColoring.start M.r1 O.endpoint f) =
    Quotient.mk M.faceSetoid f
  cases h : O.endpoint f
  · rw [InvolutionPairColoring.start_of_false M.r1 O.endpoint h]
  · rw [InvolutionPairColoring.start_of_true M.r1 O.endpoint h]
    exact Quotient.sound (M.faceSetoid.symm (M.face_r1 f))

theorem cornerFollowingSide_injective :
    Function.Injective O.cornerFollowingSideEquiv :=
  O.cornerFollowingSideEquiv.injective

/-- A prescribed side has exactly one retained corner in the ownership
convention.  Corners with equal supporting vertices stay distinct. -/
theorem existsUnique_corner_for_side (s : M.Side) :
    ∃! c : M.Corner, O.cornerFollowingSideEquiv c = s := by
  refine ⟨O.cornerFollowingSideEquiv.symm s,
    O.cornerFollowingSideEquiv.apply_symm_apply s, ?_⟩
  intro c hc
  apply O.cornerFollowingSideEquiv.injective
  simpa only [Equiv.apply_symm_apply] using hc

/-- Any collection of retained corners assigned to one side has at most
one member, independently of vertex identifications and loops. -/
theorem retainedCornerFiber_subsingleton (s : M.Side) :
    Subsingleton {c : M.Corner // O.cornerFollowingSideEquiv c = s} := by
  refine ⟨?_⟩
  intro c d
  apply Subtype.ext
  exact O.cornerFollowingSideEquiv.injective (c.property.trans d.property.symm)

end FaceOrientation

end GinibreProducts.Ribbon
