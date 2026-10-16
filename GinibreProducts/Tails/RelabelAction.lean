import GinibreProducts.Ribbon.VertexPresentation
import GinibreProducts.Ribbon.FlagOrbits
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Card

/-!
# Relabeling vertex presentations

The labels are the `2 E` dart occurrences.  A permutation transports the
vertex rotation and the edge involution by conjugation, pulls the twist back,
and transports each marked oriented flag.  The proofs work for an arbitrary
dart type; the final counting application takes `Dart = Fin (2 * E)`.
-/

set_option autoImplicit false

namespace GinibreProducts.Tails.RelabelAction

open Ribbon.VertexPresentation

variable {Dart : Type*} {s : ℕ}

/-- Transport a permutation along a change of dart labels. -/
def conjugate (p q : Equiv.Perm Dart) : Equiv.Perm Dart :=
  (p.symm.trans q).trans p

@[simp] theorem conjugate_apply (p q : Equiv.Perm Dart) (d : Dart) :
    conjugate p q d = p (q (p.symm d)) := rfl

@[simp] theorem conjugate_symm_apply (p q : Equiv.Perm Dart) (d : Dart) :
    (conjugate p q).symm d = p (q.symm (p.symm d)) := rfl

/-- A vertex presentation with individually indexed oriented flag marks. -/
structure MarkedData (Dart : Type*) (s : ℕ) where
  presentation : Data Dart
  marks : Fin s → Dart × Bool

/-- The dart relabeling also transports the Boolean flag over that dart. -/
def flagRelabel (p : Equiv.Perm Dart) : Equiv.Perm (Dart × Bool) :=
  p.prodCongr (Equiv.refl Bool)

@[simp] theorem flagRelabel_apply (p : Equiv.Perm Dart) (d : Dart) (b : Bool) :
    flagRelabel p (d, b) = (p d, b) := rfl

/-- Transport the rotation, pairing, and twist to new dart labels. -/
def relabelPresentation (p : Equiv.Perm Dart) (P : Data Dart) : Data Dart where
  rotation := conjugate p P.rotation
  partner := conjugate p P.partner
  partner_involutive := by
    intro d
    simp only [conjugate_apply, Equiv.symm_apply_apply]
    rw [P.partner_involutive, Equiv.apply_symm_apply]
  partner_free := by
    intro d h
    have h' : P.partner (p.symm d) = p.symm d := by
      apply p.injective
      simpa only [conjugate_apply, Equiv.apply_symm_apply] using h
    exact P.partner_free (p.symm d) h'
  twist d := P.twist (p.symm d)
  twist_partner := by
    intro d
    simp only [conjugate_apply, Equiv.symm_apply_apply, P.twist_partner]

/-- Relabel a marked presentation. -/
def relabel (p : Equiv.Perm Dart) (M : MarkedData Dart s) : MarkedData Dart s where
  presentation := relabelPresentation p M.presentation
  marks j := flagRelabel p (M.marks j)

@[simp] theorem relabel_marks (p : Equiv.Perm Dart)
    (M : MarkedData Dart s) (j : Fin s) :
    (relabel p M).marks j = flagRelabel p (M.marks j) := rfl

/-- Equality of raw presentations is determined by their three data fields;
the other fields are propositions. -/
theorem presentation_ext {P Q : Data Dart}
    (hrotation : P.rotation = Q.rotation)
    (hpartner : P.partner = Q.partner)
    (htwist : P.twist = Q.twist) : P = Q := by
  cases P with
  | mk rotation partner partner_involutive partner_free twist twist_partner =>
    cases Q with
    | mk rotation' partner' partner_involutive' partner_free' twist' twist_partner' =>
      dsimp at hrotation hpartner htwist
      cases hrotation
      cases hpartner
      cases htwist
      rfl

theorem marked_ext {M L : MarkedData Dart s}
    (hpresentation : M.presentation = L.presentation)
    (hmarks : M.marks = L.marks) : M = L := by
  cases M with
  | mk presentation marks =>
    cases L with
    | mk presentation' marks' =>
      cases hpresentation
      cases hmarks
      rfl

/-- Forget the axioms of a marked vertex presentation to obtain a finite
counting code: two permutations, one twist function, and the marked flags. -/
def code (M : MarkedData Dart s) :
    Equiv.Perm Dart × Equiv.Perm Dart × (Dart → Bool) × (Fin s → Dart × Bool) :=
  (M.presentation.rotation, M.presentation.partner,
    M.presentation.twist, M.marks)

theorem code_injective : Function.Injective (code (Dart := Dart) (s := s)) := by
  intro M L h
  apply marked_ext
  · apply presentation_ext
    · exact congrArg (fun x => x.1) h
    · exact congrArg (fun x => x.2.1) h
    · exact congrArg (fun x => x.2.2.1) h
  · exact congrArg (fun x => x.2.2.2) h

instance [Fintype Dart] : Finite (MarkedData Dart s) :=
  Finite.of_injective code code_injective

noncomputable instance [Fintype Dart] : Fintype (MarkedData Dart s) :=
  Fintype.ofFinite _

@[simp] theorem conjugate_refl (q : Equiv.Perm Dart) :
    conjugate (Equiv.refl Dart) q = q := by
  apply Equiv.ext
  intro d
  rfl

@[simp] theorem relabelPresentation_refl (P : Data Dart) :
    relabelPresentation (Equiv.refl Dart) P = P := by
  apply presentation_ext
  · exact conjugate_refl P.rotation
  · exact conjugate_refl P.partner
  · funext d
    rfl

@[simp] theorem relabel_refl (M : MarkedData Dart s) :
    relabel (Equiv.refl Dart) M = M := by
  apply marked_ext
  · exact relabelPresentation_refl M.presentation
  · funext j
    change flagRelabel (Equiv.refl Dart) (M.marks j) = M.marks j
    cases h : M.marks j with
    | mk d b => simp only [h, flagRelabel_apply, Equiv.refl_apply]

theorem conjugate_mul (p q r : Equiv.Perm Dart) :
    conjugate (p * q) r = conjugate p (conjugate q r) := by
  apply Equiv.ext
  intro d
  rfl

theorem relabelPresentation_mul (p q : Equiv.Perm Dart) (P : Data Dart) :
    relabelPresentation (p * q) P =
      relabelPresentation p (relabelPresentation q P) := by
  apply presentation_ext
  · exact conjugate_mul p q P.rotation
  · exact conjugate_mul p q P.partner
  · funext d
    rfl

@[simp] theorem relabelPresentation_symm (p : Equiv.Perm Dart)
    (P : Data Dart) :
    relabelPresentation p.symm (relabelPresentation p P) = P := by
  have hp : p.symm * p = Equiv.refl Dart := by
    apply Equiv.ext
    intro d
    simpa only [Equiv.Perm.mul_apply, Equiv.refl_apply] using p.symm_apply_apply d
  calc
    relabelPresentation p.symm (relabelPresentation p P) =
        relabelPresentation (p.symm * p) P :=
      (relabelPresentation_mul p.symm p P).symm
    _ = relabelPresentation (Equiv.refl Dart) P := by rw [hp]
    _ = P := relabelPresentation_refl P

theorem relabel_mul (p q : Equiv.Perm Dart) (M : MarkedData Dart s) :
    relabel (p * q) M = relabel p (relabel q M) := by
  apply marked_ext
  · exact relabelPresentation_mul p q M.presentation
  · funext j
    change flagRelabel (p * q) (M.marks j) =
      flagRelabel p (flagRelabel q (M.marks j))
    cases h : M.marks j with
    | mk d b => simp only [h, flagRelabel_apply, Equiv.Perm.mul_apply]

instance : MulAction (Equiv.Perm Dart) (MarkedData Dart s) where
  smul := relabel
  one_smul := relabel_refl
  mul_smul := relabel_mul

/-- Edge traversal is natural under dart relabeling. -/
theorem flagRelabel_edgeMove (p : Equiv.Perm Dart) (P : Data Dart)
    (f : Dart × Bool) :
    flagRelabel p (P.edgeMove f) =
      (relabelPresentation p P).edgeMove (flagRelabel p f) := by
  rcases f with ⟨d, b⟩
  simp [flagRelabel_apply, Data.edgeMove_apply,
    relabelPresentation, conjugate_apply]

/-- Vertex-corner traversal is natural under dart relabeling. -/
theorem flagRelabel_cornerMove (p : Equiv.Perm Dart) (P : Data Dart)
    (f : Dart × Bool) :
    flagRelabel p (P.cornerMove f) =
      (relabelPresentation p P).cornerMove (flagRelabel p f) := by
  rcases f with ⟨d, b⟩
  cases b <;>
    simp [flagRelabel_apply, Data.cornerMove_false, Data.cornerMove_true,
      relabelPresentation, conjugate_apply, conjugate_symm_apply]

/-- Exchanging the two flags over one dart is natural under relabeling. -/
theorem flagRelabel_halfedgeMove (p : Equiv.Perm Dart) (P : Data Dart)
    (f : Dart × Bool) :
    flagRelabel p (P.halfedgeMove f) =
      (relabelPresentation p P).halfedgeMove (flagRelabel p f) := by
  rcases f with ⟨d, b⟩
  rfl

theorem flagRelabel_generator (p : Equiv.Perm Dart) (P : Data Dart)
    (i : Fin 3) (f : Dart × Bool) :
    flagRelabel p (P.flagSystem.generator i f) =
      (relabelPresentation p P).flagSystem.generator i (flagRelabel p f) := by
  simp only [Data.flagSystem]
  split_ifs
  · exact flagRelabel_edgeMove p P f
  · exact flagRelabel_cornerMove p P f
  · exact flagRelabel_halfedgeMove p P f

@[simp] theorem flagRelabel_symm_apply (p : Equiv.Perm Dart)
    (f : Dart × Bool) :
    flagRelabel p.symm (flagRelabel p f) = f := by
  rcases f with ⟨d, b⟩
  simp only [flagRelabel_apply, Equiv.symm_apply_apply]

/-- A dart relabeling maps each face-circuit step to a face-circuit step. -/
theorem faceSetoid_map (p : Equiv.Perm Dart) (P : Data Dart)
    {f g : Dart × Bool} (h : (P.flagMap).faceSetoid f g) :
    ((relabelPresentation p P).flagMap).faceSetoid
      (flagRelabel p f) (flagRelabel p g) := by
  change Relation.EqvGen
    (fun a b : Dart × Bool => P.edgeMove a = b ∨ P.cornerMove a = b) f g at h
  change Relation.EqvGen
    (fun a b : Dart × Bool =>
      (relabelPresentation p P).edgeMove a = b ∨
        (relabelPresentation p P).cornerMove a = b)
      (flagRelabel p f) (flagRelabel p g)
  induction h with
  | rel a b hab =>
      rcases hab with hab | hab
      · apply Relation.EqvGen.rel
        exact Or.inl (by rw [← hab]; exact (flagRelabel_edgeMove p P a).symm)
      · apply Relation.EqvGen.rel
        exact Or.inr (by rw [← hab]; exact (flagRelabel_cornerMove p P a).symm)
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ hab hbc => exact Relation.EqvGen.trans _ _ _ hab hbc

/-- Relabeling identifies exactly the same pairs of face flags. -/
theorem faceSetoid_relabel_iff (p : Equiv.Perm Dart) (P : Data Dart)
    (f g : Dart × Bool) :
    (P.flagMap).faceSetoid f g ↔
      ((relabelPresentation p P).flagMap).faceSetoid
        (flagRelabel p f) (flagRelabel p g) := by
  constructor
  · exact faceSetoid_map p P
  · intro h
    have h' := faceSetoid_map p.symm (relabelPresentation p P) h
    rw [relabelPresentation_symm] at h'
    simpa only [flagRelabel_symm_apply] using h'

/-- No two indexed marks lie on the same polygon boundary circuit. -/
def DistinctMarkedFaces (M : MarkedData Dart s) : Prop :=
  ∀ i j : Fin s, i ≠ j →
    ¬ (M.presentation.flagMap).faceSetoid (M.marks i) (M.marks j)

/-- Every polygon boundary circuit contains one of the indexed marks. -/
def MarksEveryFace (M : MarkedData Dart s) : Prop :=
  ∀ f : Dart × Bool, ∃ j : Fin s,
    (M.presentation.flagMap).faceSetoid f (M.marks j)

theorem distinctMarkedFaces_relabel (p : Equiv.Perm Dart)
    (M : MarkedData Dart s) (h : DistinctMarkedFaces M) :
    DistinctMarkedFaces (relabel p M) := by
  intro i j hij hrel
  apply h i j hij
  exact (faceSetoid_relabel_iff p M.presentation (M.marks i) (M.marks j)).mpr hrel

theorem marksEveryFace_relabel (p : Equiv.Perm Dart)
    (M : MarkedData Dart s) (h : MarksEveryFace M) :
    MarksEveryFace (relabel p M) := by
  intro f
  obtain ⟨j, hj⟩ := h ((flagRelabel p).symm f)
  refine ⟨j, ?_⟩
  have hmap := faceSetoid_map p M.presentation hj
  change ((relabelPresentation p M.presentation).flagMap).faceSetoid
    f (flagRelabel p (M.marks j))
  simpa only [Equiv.apply_symm_apply] using hmap

/-- Distinct and exhaustive marked flags identify the face set with `Fin s`. -/
noncomputable def markedFaceEquiv (M : MarkedData Dart s)
    (hdistinct : DistinctMarkedFaces M)
    (hexhaustive : MarksEveryFace M) :
    Fin s ≃ (M.presentation.flagMap).Face :=
  Equiv.ofBijective
    (fun j => Quotient.mk (M.presentation.flagMap).faceSetoid (M.marks j))
    ⟨by
      intro i j h
      by_contra hij
      exact (hdistinct i j hij) (Quotient.exact h),
      by
      intro q
      refine Quotient.inductionOn q ?_
      intro f
      obtain ⟨j, hj⟩ := hexhaustive f
      exact ⟨j, (Quotient.sound hj).symm⟩⟩

theorem card_faces_eq_marks (M : MarkedData Dart s)
    (hdistinct : DistinctMarkedFaces M)
    (hexhaustive : MarksEveryFace M) :
    Nat.card ((M.presentation.flagMap).Face) = s := by
  calc
    Nat.card ((M.presentation.flagMap).Face) = Nat.card (Fin s) :=
      (Nat.card_congr (markedFaceEquiv M hdistinct hexhaustive)).symm
    _ = s := by simp

/-- Relabeling preserves connectedness of the three-move flag system. -/
theorem relabelPresentation_connected (p : Equiv.Perm Dart)
    (P : Data Dart) (hconnected : P.IsConnected) :
    (relabelPresentation p P).IsConnected := by
  intro f g
  have h := P.flagSystem.connected_map
    (relabelPresentation p P).flagSystem (flagRelabel p)
    (flagRelabel_generator p P)
    (hconnected ((flagRelabel p).symm f) ((flagRelabel p).symm g))
  simpa only [Equiv.apply_symm_apply] using h

/-- Conjugation transports the orbit relation generated by vertex rotation. -/
theorem rotationSetoid_map (p : Equiv.Perm Dart) (P : Data Dart)
    {d e : Dart} (h : P.rotationSetoid d e) :
    (relabelPresentation p P).rotationSetoid (p d) (p e) := by
  change Relation.EqvGen (fun a b : Dart => P.rotation a = b) d e at h
  change Relation.EqvGen
    (fun a b : Dart => (relabelPresentation p P).rotation a = b)
    (p d) (p e)
  induction h with
  | rel a b hab =>
      apply Relation.EqvGen.rel
      simpa only [relabelPresentation, conjugate_apply,
        Equiv.symm_apply_apply, hab]
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ hab hbc => exact Relation.EqvGen.trans _ _ _ hab hbc

/-- Vertex-rotation orbits are unchanged by renaming dart labels. -/
def rotationOrbitRelabelEquiv (p : Equiv.Perm Dart) (P : Data Dart) :
    P.RotationOrbit ≃ (relabelPresentation p P).RotationOrbit where
  toFun := Quotient.map p (fun _ _ h => rotationSetoid_map p P h)
  invFun := Quotient.map p.symm (by
    intro a b h
    have h' := rotationSetoid_map p.symm (relabelPresentation p P) h
    rw [relabelPresentation_symm] at h'
    exact h')
  left_inv q := by
    refine Quotient.inductionOn q ?_
    intro d
    change Quotient.mk P.rotationSetoid (p.symm (p d)) =
      Quotient.mk P.rotationSetoid d
    rw [Equiv.symm_apply_apply]
  right_inv q := by
    refine Quotient.inductionOn q ?_
    intro d
    change Quotient.mk (relabelPresentation p P).rotationSetoid
        (p (p.symm d)) =
      Quotient.mk (relabelPresentation p P).rotationSetoid d
    rw [Equiv.apply_symm_apply]

theorem rotationOrbit_card_relabel (p : Equiv.Perm Dart) (P : Data Dart) :
    Nat.card (relabelPresentation p P).RotationOrbit =
      Nat.card P.RotationOrbit :=
  (Nat.card_congr (rotationOrbitRelabelEquiv p P)).symm

/-- Every vertex-rotation cycle has at least three darts. For a finite
permutation, this is exactly the exclusion of one- and two-cycles. -/
def RotationMinThree (P : Data Dart) : Prop :=
  ∀ d, P.rotation d ≠ d ∧ P.rotation (P.rotation d) ≠ d

theorem rotationMinThree_relabel (p : Equiv.Perm Dart) (P : Data Dart)
    (h : RotationMinThree P) :
    RotationMinThree (relabelPresentation p P) := by
  intro d
  obtain ⟨hfixed, htwo⟩ := h (p.symm d)
  constructor
  · intro heq
    apply hfixed
    have h' := congrArg p.symm heq
    simpa only [relabelPresentation, conjugate_apply,
      Equiv.symm_apply_apply] using h'
  · intro heq
    apply htwo
    have h' := congrArg p.symm heq
    simpa only [relabelPresentation, conjugate_apply,
      Equiv.symm_apply_apply] using h'

/-- Any label permutation preserving a connected presentation and one marked
oriented flag is the identity on every dart. -/
theorem relabel_eq_one_of_fixed_mark (p : Equiv.Perm Dart)
    (M : MarkedData Dart s) (hconnected : M.presentation.IsConnected)
    (j : Fin s) (hfixed : relabel p M = M) : p = 1 := by
  have hP : relabelPresentation p M.presentation = M.presentation :=
    congrArg MarkedData.presentation hfixed
  have hmark : flagRelabel p (M.marks j) = M.marks j := by
    have h := congrArg (fun L : MarkedData Dart s => L.marks j) hfixed
    exact h
  have hcommute : ∀ i f,
      flagRelabel p (M.presentation.flagSystem.generator i f) =
        M.presentation.flagSystem.generator i (flagRelabel p f) := by
    intro i f
    have h := flagRelabel_generator p M.presentation i f
    rw [hP] at h
    exact h
  have hflag : flagRelabel p = Equiv.refl (Dart × Bool) :=
    M.presentation.flagSystem.automorphism_eq_refl_of_fixed
      hconnected (flagRelabel p) hcommute (M.marks j) hmark
  apply Equiv.ext
  intro d
  have hd := congrArg (fun q : Equiv.Perm (Dart × Bool) => q (d, false)) hflag
  have : p d = d := congrArg Prod.fst hd
  simpa using this

/-- The action is free on connected marked presentations with a chosen mark. -/
theorem relabel_free (j : Fin s)
    (M : MarkedData Dart s) (hconnected : M.presentation.IsConnected)
    (p : Equiv.Perm Dart) (hfixed : p • M = M) : p = 1 :=
  relabel_eq_one_of_fixed_mark p M hconnected j hfixed

/-- The counting case has `2 E` dart labels. -/
abbrev LabeledMap (E s : ℕ) := MarkedData (Fin (2 * E)) s

/-- Any additional enumeration restrictions can be packaged as a predicate
stable under dart relabeling. This includes vertex counts, minimum degrees,
and conditions on the indexed marked faces. -/
structure InvariantPredicate (Dart : Type*) (s : ℕ) where
  valid : MarkedData Dart s → Prop
  relabel_valid : ∀ p M, valid M → valid (relabel p M)

/-- The basic connected marked-face restrictions used by the map count. -/
def connectedMarkedFaces : InvariantPredicate Dart s where
  valid M :=
    M.presentation.IsConnected ∧ DistinctMarkedFaces M ∧ MarksEveryFace M
  relabel_valid p M h :=
    ⟨relabelPresentation_connected p M.presentation h.1,
      distinctMarkedFaces_relabel p M h.2.1,
      marksEveryFace_relabel p M h.2.2⟩

/-- A connected marked vertex presentation with `V` vertices and no
vertices of degree below three. Its face marks identify all boundary
circuits individually. -/
def reducedMarkedClass (V : ℕ) : InvariantPredicate Dart s where
  valid M :=
    M.presentation.IsConnected ∧
    Nat.card M.presentation.RotationOrbit = V ∧
    RotationMinThree M.presentation ∧
    DistinctMarkedFaces M ∧ MarksEveryFace M
  relabel_valid p M h := by
    rcases h with ⟨hconnected, hvertices, hdegree, hdistinct, hsurjective⟩
    exact ⟨relabelPresentation_connected p M.presentation hconnected,
      (rotationOrbit_card_relabel p M.presentation).trans hvertices,
      rotationMinThree_relabel p M.presentation hdegree,
      distinctMarkedFaces_relabel p M hdistinct,
      marksEveryFace_relabel p M hsurjective⟩

abbrev RestrictedData (C : InvariantPredicate Dart s) :=
  {M : MarkedData Dart s // C.valid M}

noncomputable instance [Fintype Dart] (C : InvariantPredicate Dart s) :
    Fintype (RestrictedData C) :=
  Fintype.ofFinite _

def relabelRestricted (C : InvariantPredicate Dart s)
    (p : Equiv.Perm Dart) (M : RestrictedData C) : RestrictedData C :=
  ⟨relabel p M.1, C.relabel_valid p M.1 M.2⟩

instance (C : InvariantPredicate Dart s) :
    MulAction (Equiv.Perm Dart) (RestrictedData C) where
  smul := relabelRestricted C
  one_smul x := by
    apply Subtype.ext
    exact relabel_refl x.1
  mul_smul p q x := by
    apply Subtype.ext
    exact relabel_mul p q x.1

/-- A relabel-invariant class of connected marked presentations carries a
free relabeling action as soon as one mark is chosen. -/
theorem restricted_relabel_free (C : InvariantPredicate Dart s)
    (hconnected : ∀ M, C.valid M → M.presentation.IsConnected)
    (j : Fin s) (M : RestrictedData C) (p : Equiv.Perm Dart)
    (hfixed : p • M = M) : p = 1 := by
  apply relabel_eq_one_of_fixed_mark p M.1 (hconnected M.1 M.2) j
  exact congrArg Subtype.val hfixed

end GinibreProducts.Tails.RelabelAction
