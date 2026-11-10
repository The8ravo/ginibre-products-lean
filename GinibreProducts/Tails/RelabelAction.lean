import GinibreProducts.Ribbon.VertexPresentationEquiv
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

/-- A vertex presentation with individually indexed oriented flag marks. -/
structure MarkedData (Dart : Type*) (s : ℕ) where
  presentation : Data Dart
  marks : Fin s → Dart × Bool

/-- The dart relabeling also transports the Boolean flag over that dart. -/
def flagRelabel (p : Equiv.Perm Dart) : Equiv.Perm (Dart × Bool) :=
  flagChart p

@[simp] theorem flagRelabel_apply (p : Equiv.Perm Dart) (d : Dart) (b : Bool) :
    flagRelabel p (d, b) = (p d, b) := rfl

/-- Transport the rotation, pairing, and twist to new dart labels. -/
def relabelPresentation (p : Equiv.Perm Dart) (P : Data Dart) : Data Dart :=
  transportPresentation p P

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
  cases P
  cases Q
  cases hrotation
  cases hpartner
  cases htwist
  rfl

theorem marked_ext {M L : MarkedData Dart s}
    (hpresentation : M.presentation = L.presentation)
    (hmarks : M.marks = L.marks) : M = L := by
  cases M
  cases L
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

@[simp] theorem relabelPresentation_refl (P : Data Dart) :
    relabelPresentation (Equiv.refl Dart) P = P := rfl

@[simp] theorem relabel_refl (M : MarkedData Dart s) :
    relabel (Equiv.refl Dart) M = M := rfl

theorem relabelPresentation_mul (p q : Equiv.Perm Dart) (P : Data Dart) :
    relabelPresentation (p * q) P =
      relabelPresentation p (relabelPresentation q P) := rfl

theorem relabel_mul (p q : Equiv.Perm Dart) (M : MarkedData Dart s) :
    relabel (p * q) M = relabel p (relabel q M) := rfl

instance : MulAction (Equiv.Perm Dart) (MarkedData Dart s) where
  smul := relabel
  one_smul := relabel_refl
  mul_smul := relabel_mul

private theorem flagRelabel_generator (p : Equiv.Perm Dart) (P : Data Dart)
    (i : Fin 3) (f : Dart × Bool) :
    flagRelabel p (P.flagSystem.generator i f) =
      (relabelPresentation p P).flagSystem.generator i (flagRelabel p f) := by
  rw [P.flagSystem_eq_system, (relabelPresentation p P).flagSystem_eq_system]
  change (transportIso p P).equiv (P.flagMap.system.generator i f) =
    (transportPresentation p P).flagMap.system.generator i ((transportIso p P).equiv f)
  exact (transportIso p P).map_generator i f

/-- Relabeling preserves connectedness of the three-move flag system. -/
theorem relabelPresentation_connected (p : Equiv.Perm Dart)
    (P : Data Dart) (hconnected : P.IsConnected) :
    (relabelPresentation p P).IsConnected :=
  (relabelPresentation p P).isConnected_iff_flagMap.mpr
    ((transportIso p P).isConnected_map (P.isConnected_iff_flagMap.mp hconnected))

/-- Vertex-rotation orbits have the same cardinality under relabeling. -/
theorem rotationOrbit_card_relabel (p : Equiv.Perm Dart) (P : Data Dart) :
    Nat.card (relabelPresentation p P).RotationOrbit = Nat.card P.RotationOrbit :=
  Nat.card_congr ((relabelPresentation p P).vertexEquiv.symm.trans
    ((transportIso p P).vertexEquiv.symm.trans P.vertexEquiv))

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

/-- Any additional enumeration restrictions can be packaged as a predicate
stable under dart relabeling. This includes vertex counts, minimum degrees,
and conditions on the indexed marked faces. -/
structure InvariantPredicate (Dart : Type*) (s : ℕ) where
  valid : MarkedData Dart s → Prop
  relabel_valid : ∀ p M, valid M → valid (relabel p M)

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
  one_smul x := Subtype.ext (relabel_refl x.1)
  mul_smul p q x := Subtype.ext (relabel_mul p q x.1)

/-- A relabel-invariant class of connected marked presentations carries a
free relabeling action as soon as one mark is chosen. -/
theorem restricted_relabel_free (C : InvariantPredicate Dart s)
    (hconnected : ∀ M, C.valid M → M.presentation.IsConnected)
    (j : Fin s) (M : RestrictedData C) (p : Equiv.Perm Dart)
    (hfixed : p • M = M) : p = 1 := by
  apply relabel_eq_one_of_fixed_mark p M.1 (hconnected M.1 M.2) j
  exact congrArg Subtype.val hfixed

end GinibreProducts.Tails.RelabelAction
