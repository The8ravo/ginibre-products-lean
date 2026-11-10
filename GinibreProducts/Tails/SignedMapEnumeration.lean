import GinibreProducts.Tails.MapCount
import GinibreProducts.Ribbon.VertexPresentationEquiv
import GinibreProducts.Ribbon.FlagMultigraph
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.BigOperators

/-! Counting connected marked signed maps by their labeled presentations. -/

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
  simp_all

theorem marked_ext {M L : MarkedData Dart s}
    (hpresentation : M.presentation = L.presentation)
    (hmarks : M.marks = L.marks) : M = L := by
  cases M
  cases L
  simp_all

/-- Forget the axioms of a marked vertex presentation to obtain a finite
counting code: two permutations, one twist function, and the marked flags. -/
def code (M : MarkedData Dart s) :
    Equiv.Perm Dart × Equiv.Perm Dart × (Dart → Bool) × (Fin s → Dart × Bool) :=
  (M.presentation.rotation, M.presentation.partner,
    M.presentation.twist, M.marks)

theorem code_injective : Function.Injective (code (Dart := Dart) (s := s)) := by
  intro M L h
  exact marked_ext
    (presentation_ext (congrArg (·.1) h) (congrArg (·.2.1) h) (congrArg (·.2.2.1) h))
    (congrArg (·.2.2.2) h)

instance [Fintype Dart] : Finite (MarkedData Dart s) :=
  Finite.of_injective code code_injective

noncomputable instance [Fintype Dart] : Fintype (MarkedData Dart s) :=
  Fintype.ofFinite _

@[simp] theorem relabelPresentation_refl (P : Data Dart) :
    relabelPresentation (Equiv.refl Dart) P = P := rfl

@[simp] theorem relabel_refl (M : MarkedData Dart s) :
    relabel (Equiv.refl Dart) M = M := rfl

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
  have hmark : flagRelabel p (M.marks j) = M.marks j :=
    congrArg (fun L : MarkedData Dart s => L.marks j) hfixed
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
  exact Equiv.ext fun d =>
    congrArg (fun q : Equiv.Perm (Dart × Bool) => (q (d, false)).1) hflag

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

namespace GinibreProducts.Tails

open RelabelAction

variable {E s : ℕ}

/-- Isomorphism classes of a relabel-invariant family of marked signed
vertex presentations with `2E` half-edges. -/
abbrev SignedMapClasses
    (C : InvariantPredicate (Fin (2 * E)) s) :=
  Quotient (MulAction.orbitRel
    (Equiv.Perm (Fin (2 * E))) (RestrictedData C))

/-- Connectedness and an indexed mark make the relabeling action free. -/
theorem card_signedMapClasses_mul_factorial
    (C : InvariantPredicate (Fin (2 * E)) s)
    (hs : 0 < s)
    (hconnected : ∀ M, C.valid M → M.presentation.IsConnected) :
    Fintype.card (RestrictedData C) =
      (2 * E).factorial * Nat.card (SignedMapClasses C) := by
  classical
  let G := Equiv.Perm (Fin (2 * E))
  let X := RestrictedData C
  letI : IsCancelSMul G X := isCancelSMul_iff_eq_one_of_smul_eq.mpr fun p M h =>
    restricted_relabel_free C hconnected ⟨0, hs⟩ M p h
  letI : Fintype (SignedMapClasses C) := Fintype.ofFinite _
  have e : X ≃ SignedMapClasses C × G :=
    MulAction.selfEquivOrbitsQuotientProd (fun b => IsCancelSMul.stabilizer_eq_bot b)
  simpa [X, G, Fintype.card_prod, Nat.card_eq_fintype_card, Fintype.card_perm, mul_comm]
    using Fintype.card_congr e

private theorem card_labeled_presentations_le
    (C : InvariantPredicate (Fin (2 * E)) s)
    (R P : Finset (Equiv.Perm (Fin (2 * E))))
    (hR : ∀ M : RestrictedData C, M.1.presentation.rotation ∈ R)
    (hP : ∀ M : RestrictedData C, M.1.presentation.partner ∈ P) :
    Fintype.card (RestrictedData C) ≤ R.card * P.card * (4 ^ E * (4 * E) ^ s) := by
  classical
  let Code := R × P × (Fin (2 * E) → Bool) × (Fin s → Fin (2 * E) × Bool)
  let encode (M : RestrictedData C) : Code :=
    (⟨M.1.presentation.rotation, hR M⟩, ⟨M.1.presentation.partner, hP M⟩,
      M.1.presentation.twist, M.1.marks)
  have hencode : Function.Injective encode := by
    intro M L h
    apply Subtype.ext
    exact code_injective (congrArg (fun c : Code => (c.1.1, c.2.1.1, c.2.2)) h)
  have htwist : 2 ^ (2 * E) = 4 ^ E := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, pow_mul]
  have hmark : (2 * E) * 2 = 4 * E := by omega
  calc
    _ ≤ Fintype.card Code := Fintype.card_le_of_injective encode hencode
    _ = _ := by simp [Code, Fintype.card_prod, Fintype.card_coe, htwist, hmark, mul_assoc]

/-- Bound the number of connected marked signed maps using the cardinalities
of the sets of admissible vertex rotations and edge pairings. -/
theorem card_signedMapClasses_le
    (C : InvariantPredicate (Fin (2 * E)) s)
    (R P : Finset (Equiv.Perm (Fin (2 * E))))
    (hs : 0 < s) (hE : 0 < E) {V h : ℕ} (hEV : V + h = E)
    (hconnected : ∀ M, C.valid M → M.presentation.IsConnected)
    (hR : ∀ M : RestrictedData C, M.1.presentation.rotation ∈ R)
    (hP : ∀ M : RestrictedData C, M.1.presentation.partner ∈ P)
    (hrotation : R.card * V.factorial ≤ 4 ^ E * (2 * E).factorial)
    (hpairing : P.card * E.factorial ≤ (2 * E).factorial) :
    Nat.card (SignedMapClasses C) ≤
      (64 * 4 ^ s) ^ E * E ^ (h + s) := by
  have hdescriptions : (2 * E).factorial * Nat.card (SignedMapClasses C) ≤
      R.card * P.card * (4 ^ E * (4 * E) ^ s) := by
    rw [← card_signedMapClasses_mul_factorial C hs hconnected]
    exact card_labeled_presentations_le C R P hR hP
  have hbase := orbit_count_transfer
    (Nat.factorial_pos _) (Nat.factorial_pos _) (Nat.factorial_pos _)
    hrotation hpairing hdescriptions (factorial_map_count_bound hEV)
  have hpower : (4 ^ E) ^ 2 * 4 ^ E = 64 ^ E := by
    calc
      _ = (4 ^ E) ^ 3 := by ring
      _ = (4 ^ 3) ^ E := by rw [← pow_mul, ← pow_mul, Nat.mul_comm E 3]
      _ = _ := by norm_num
  have hfixed : 4 ^ s ≤ (4 ^ s) ^ E := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (pow_pos (by decide : 0 < (4 : ℕ)) s) hE
  calc
    _ ≤ (4 ^ E) ^ 2 * E ^ h * (4 ^ E * (4 * E) ^ s) := hbase
    _ = ((4 ^ E) ^ 2 * 4 ^ E) * ((4 * E) ^ s * E ^ h) := by ac_rfl
    _ = 64 ^ E * 4 ^ s * E ^ (h + s) := by rw [hpower, mul_pow, pow_add]; ring
    _ ≤ 64 ^ E * (4 ^ s) ^ E * E ^ (h + s) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfixed)
    _ = _ := by rw [mul_pow]

end GinibreProducts.Tails
