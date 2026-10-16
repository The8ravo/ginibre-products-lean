import GinibreProducts.Ribbon.FlagIso
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

/-!
# Actual marked flag-map isomorphism classes

An object here is a three-involution flag map on a fixed set of `4 E` flags,
with indexed oriented flag marks. The restrictions are intrinsic to its flag
incidences. Isomorphisms preserve all three moves and each indexed mark.
The quotient therefore remembers the actual map, independently of a choice
of vertex rotations, local directions, or dart labels.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.ActualMapClass

/-- A convenient fixed flag set of cardinal `4 E`. -/
abbrev StandardFlags (E : ℕ) := Fin (2 * E) × Bool

theorem card_standardFlags (E : ℕ) :
    Fintype.card (StandardFlags E) = 4 * E := by
  simp [StandardFlags, Fintype.card_prod] <;> omega

/-- A connected reduced flag map with all boundary circuits marked by
distinct, indexed oriented flags. -/
structure MarkedMap (E s V : ℕ) where
  map : FlagMap (StandardFlags E)
  marks : Fin s → StandardFlags E
  connected : map.system.IsConnected
  vertexCount : Nat.card map.Vertex = V
  halfedgeCount : Nat.card map.Halfedge = 2 * E
  minDegree : ∀ v, 3 ≤ map.toMultigraph.degree v
  distinctMarks : ∀ i j : Fin s, i ≠ j →
    ¬ map.faceSetoid (marks i) (marks j)
  everyFaceMarked : ∀ f : StandardFlags E, ∃ j : Fin s,
    map.faceSetoid f (marks j)

private theorem flagMap_ext {α : Type*} {M N : FlagMap α}
    (h0 : M.r0 = N.r0) (h1 : M.r1 = N.r1) (h2 : M.r2 = N.r2) : M = N := by
  cases M with
  | mk r0 r1 r2 involutive0 involutive1 involutive2 free0 free1 free2
      commute02 separated02 =>
    cases N with
    | mk r0' r1' r2' involutive0' involutive1' involutive2' free0' free1'
        free2' commute02' separated02' =>
      dsimp at h0 h1 h2
      cases h0
      cases h1
      cases h2
      rfl

private theorem markedMap_ext {E s V : ℕ} {A B : MarkedMap E s V}
    (hmap : A.map = B.map) (hmarks : A.marks = B.marks) : A = B := by
  cases A with
  | mk map marks connected vertexCount halfedgeCount minDegree distinctMarks
      everyFaceMarked =>
    cases B with
    | mk map' marks' connected' vertexCount' halfedgeCount' minDegree'
        distinctMarks' everyFaceMarked' =>
      cases hmap
      cases hmarks
      rfl

/-- Forget the proof fields and retain the finite raw flag-map code. -/
def code {E s V : ℕ} (A : MarkedMap E s V) :
    Equiv.Perm (StandardFlags E) × Equiv.Perm (StandardFlags E) ×
      Equiv.Perm (StandardFlags E) × (Fin s → StandardFlags E) :=
  (A.map.r0, A.map.r1, A.map.r2, A.marks)

theorem code_injective {E s V : ℕ} :
    Function.Injective (code (E := E) (s := s) (V := V)) := by
  intro A B h
  apply markedMap_ext
  · apply flagMap_ext
    · exact congrArg (fun x => x.1) h
    · exact congrArg (fun x => x.2.1) h
    · exact congrArg (fun x => x.2.2.1) h
  · exact congrArg (fun x => x.2.2.2) h

instance {E s V : ℕ} : Finite (MarkedMap E s V) :=
  Finite.of_injective code code_injective

/-- Genuine marked flag-map isomorphism, with no presentation chart chosen. -/
def Isomorphic {E s V : ℕ} (A B : MarkedMap E s V) : Prop :=
  ∃ e : FlagIso A.map B.map,
    ∀ j : Fin s, e.equiv (A.marks j) = B.marks j

theorem isomorphic_refl {E s V : ℕ} (A : MarkedMap E s V) :
    Isomorphic A A :=
  ⟨FlagIso.refl A.map, fun _ => rfl⟩

theorem isomorphic_symm {E s V : ℕ} {A B : MarkedMap E s V}
    (h : Isomorphic A B) : Isomorphic B A := by
  obtain ⟨e, hm⟩ := h
  refine ⟨e.symm, ?_⟩
  intro j
  change e.equiv.symm (B.marks j) = A.marks j
  have hj := congrArg e.equiv.symm (hm j)
  simpa only [Equiv.symm_apply_apply] using hj.symm

theorem isomorphic_trans {E s V : ℕ} {A B C : MarkedMap E s V}
    (hAB : Isomorphic A B) (hBC : Isomorphic B C) : Isomorphic A C := by
  obtain ⟨e, he⟩ := hAB
  obtain ⟨f, hf⟩ := hBC
  refine ⟨e.trans f, ?_⟩
  intro j
  calc
    (e.trans f).equiv (A.marks j) = f.equiv (e.equiv (A.marks j)) := rfl
    _ = f.equiv (B.marks j) := by rw [he j]
    _ = C.marks j := hf j

/-- The equivalence relation uses actual flag isomorphisms. -/
def isomorphismSetoid (E s V : ℕ) : Setoid (MarkedMap E s V) where
  r := Isomorphic
  iseqv := ⟨fun A => isomorphic_refl A,
    fun {_ _} h => isomorphic_symm h,
    fun {_ _ _} hAB hBC => isomorphic_trans hAB hBC⟩

/-- Isomorphism classes of actual reduced flag maps with `4 E` flags. -/
abbrev Classes (E s V : ℕ) := Quotient (isomorphismSetoid E s V)

end GinibreProducts.Ribbon.ActualMapClass
