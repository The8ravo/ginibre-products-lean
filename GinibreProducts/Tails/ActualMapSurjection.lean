import GinibreProducts.Tails.ActualMapProjection
import GinibreProducts.Ribbon.VertexPresentationEquiv
import GinibreProducts.Ribbon.FlagIsoDegree
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Label charts for actual marked map classes

An actual flag map first yields a vertex presentation on its halfedges.
This file changes that dart type along an arbitrary equivalence.  For a
marked map with `2 E` halfedges, an equivalence to `Fin (2 E)` then provides
the labeled presentation needed for the map-count quotient.
-/

set_option autoImplicit false

namespace GinibreProducts.Tails.ActualMapSurjection

open Ribbon
open Ribbon.ActualMapClass
open Ribbon.VertexPresentation
open RelabelAction

variable {D D' : Type*}

/-- Conjugate a dart permutation along a change of label type. -/
def transportPerm (e : D ≃ D') (q : Equiv.Perm D) : Equiv.Perm D' :=
  (e.symm.trans q).trans e

@[simp] theorem transportPerm_apply (e : D ≃ D') (q : Equiv.Perm D)
    (d : D') : transportPerm e q d = e (q (e.symm d)) := rfl

@[simp] theorem transportPerm_symm_apply (e : D ≃ D') (q : Equiv.Perm D)
    (d : D') : (transportPerm e q).symm d = e (q.symm (e.symm d)) := rfl

/-- Transport vertex rotation, edge pairing, and twists to new dart labels. -/
def transportPresentation (e : D ≃ D') (P : Data D) : Data D' where
  rotation := transportPerm e P.rotation
  partner := transportPerm e P.partner
  partner_involutive := by
    intro d
    simp only [transportPerm_apply, Equiv.symm_apply_apply]
    rw [P.partner_involutive (e.symm d), Equiv.apply_symm_apply]
  partner_free := by
    intro d h
    have h' : P.partner (e.symm d) = e.symm d := by
      apply e.injective
      simpa only [transportPerm_apply, Equiv.apply_symm_apply] using h
    exact P.partner_free (e.symm d) h'
  twist d := P.twist (e.symm d)
  twist_partner := by
    intro d
    simp only [transportPerm_apply, Equiv.symm_apply_apply,
      P.twist_partner]

/-- The induced equivalence on both flags over a dart. -/
def flagChart (e : D ≃ D') : D × Bool ≃ D' × Bool :=
  e.prodCongr (Equiv.refl Bool)

@[simp] theorem flagChart_apply (e : D ≃ D') (d : D) (b : Bool) :
    flagChart e (d, b) = (e d, b) := rfl

/-- Relabeling darts gives an isomorphism of the full three-involution flag
maps, including twist data. -/
def transportIso (e : D ≃ D') (P : Data D) :
    FlagIso P.flagMap (transportPresentation e P).flagMap where
  equiv := flagChart e
  map0 := by
    rintro ⟨d, b⟩
    change (e (P.partner d), Bool.xor b (P.twist d)) =
      (e (P.partner (e.symm (e d))),
        Bool.xor b (P.twist (e.symm (e d))))
    simp only [Equiv.symm_apply_apply]
  map1 := by
    rintro ⟨d, b⟩
    cases b
    · change (e (P.rotation.symm d), true) =
        ((transportPerm e P.rotation).symm (e d), true)
      simp only [transportPerm_symm_apply, Equiv.symm_apply_apply]
    · change (e (P.rotation d), false) =
        (transportPerm e P.rotation (e d), false)
      simp only [transportPerm_apply, Equiv.symm_apply_apply]
  map2 := by
    rintro ⟨d, b⟩
    rfl

/-- A marked actual map has a noncomputable chart on exactly `2 E`
halfedges. The cardinality is part of the intrinsic marked-map data. -/
noncomputable def halfedgeChart {E s V : ℕ} (A : MarkedMap E s V) :
    A.map.Halfedge ≃ Fin (2 * E) := by
  classical
  letI : Fintype A.map.Halfedge := Quotient.fintype A.map.halfedgeSetoid
  have hcard : Fintype.card A.map.Halfedge = 2 * E := by
    have hNat := A.halfedgeCount
    rwa [Nat.card_eq_fintype_card] at hNat
  exact Fintype.equivFinOfCardEq hcard

/-- Every finite marked flag map with the prescribed intrinsic counts is
isomorphic to an object of the counted standard carrier. The original flag
type may be a survivor subtype produced by a reduction. -/
theorem exists_standardMarkedMap {α : Type} [Fintype α] {E s V : ℕ}
    (M : FlagMap α) (marks : Fin s → α)
    (hconnected : M.system.IsConnected) (hvertices : Nat.card M.Vertex = V)
    (hhalfedges : Nat.card M.Halfedge = 2 * E)
    (hdegree : ∀ v, 3 ≤ M.toMultigraph.degree v)
    (hdistinct : ∀ i j : Fin s, i ≠ j → ¬ M.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f : α, ∃ j : Fin s, M.faceSetoid f (marks j)) :
    ∃ A : MarkedMap E s V, ∃ e : FlagIso M A.map,
      ∀ j : Fin s, e.equiv (marks j) = A.marks j := by
  classical
  let c : M.Halfedge ≃ Fin (2 * E) := Finite.equivFinOfCardEq hhalfedges
  let P : Data (Fin (2 * E)) := transportPresentation c M.vertexPresentation
  let e : FlagIso M P.flagMap :=
    M.vertexPresentationIso.trans (transportIso c M.vertexPresentation)
  let L : MarkedData (Fin (2 * E)) s :=
    { presentation := P, marks := fun j => e.equiv (marks j) }
  have hvalid :
      (reducedMarkedClass (Dart := Fin (2 * E)) (s := s) V).valid L := by
    change P.IsConnected ∧ Nat.card P.RotationOrbit = V ∧
      RotationMinThree P ∧ DistinctMarkedFaces L ∧ MarksEveryFace L
    refine ⟨P.isConnected_iff_flagMap.mpr (e.isConnected_map hconnected), ?_,
      P.rotationMinThree_of_minDegreeThree (e.minDegreeThree_map hdegree), ?_, ?_⟩
    · calc
        Nat.card P.RotationOrbit = Nat.card P.flagMap.Vertex := P.card_vertex.symm
        _ = Nat.card M.Vertex := (Nat.card_congr e.vertexEquiv).symm
        _ = V := hvertices
    · intro i j hij hface
      apply hdistinct i j hij
      apply Quotient.exact
      apply e.faceEquiv.injective
      simpa only [FlagIso.faceEquiv_mk] using Quotient.sound hface
    · intro f
      obtain ⟨j, hj⟩ := hexhaustive (e.equiv.symm f)
      refine ⟨j, ?_⟩
      apply Quotient.exact
      have hq := congrArg e.faceEquiv (Quotient.sound hj)
      simpa only [FlagIso.faceEquiv_mk, Equiv.apply_symm_apply] using hq
  exact ⟨ActualMapProjection.ofPresentation ⟨L, hvalid⟩, e, fun _ => rfl⟩

/-- Every actual marked-map isomorphism class has a labeled vertex
presentation representative.  The chart is chosen on halfedges, while
local vertex directions are chosen by `vertexPresentation`. -/
theorem toActualClass_surjective {E s V : ℕ} :
    Function.Surjective
      (ActualMapProjection.toActualClass (E := E) (s := s) (V := V)) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro A
  let c : A.map.Halfedge ≃ Fin (2 * E) := halfedgeChart A
  let P : Data (Fin (2 * E)) :=
    transportPresentation c A.map.vertexPresentation
  let e : FlagIso A.map P.flagMap :=
    (A.map.vertexPresentationIso).trans
      (transportIso c A.map.vertexPresentation)
  let L : MarkedData (Fin (2 * E)) s :=
    { presentation := P, marks := fun j => e.equiv (A.marks j) }
  have hvalid :
      (reducedMarkedClass (Dart := Fin (2 * E)) (s := s) V).valid L := by
    change P.IsConnected ∧ Nat.card P.RotationOrbit = V ∧
      RotationMinThree P ∧ DistinctMarkedFaces L ∧ MarksEveryFace L
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact P.isConnected_iff_flagMap.mpr
        (e.isConnected_map A.connected)
    · calc
        Nat.card P.RotationOrbit = Nat.card P.flagMap.Vertex :=
          P.card_vertex.symm
        _ = Nat.card A.map.Vertex :=
          (Nat.card_congr e.vertexEquiv).symm
        _ = V := A.vertexCount
    · exact P.rotationMinThree_of_minDegreeThree
        (e.minDegreeThree_map A.minDegree)
    · intro i j hij hface
      apply A.distinctMarks i j hij
      apply Quotient.exact
      apply e.faceEquiv.injective
      simpa only [FlagIso.faceEquiv_mk] using
        (Quotient.sound hface)
    · intro f
      obtain ⟨j, hj⟩ := A.everyFaceMarked (e.equiv.symm f)
      refine ⟨j, ?_⟩
      apply Quotient.exact
      have hq := congrArg e.faceEquiv (Quotient.sound hj)
      simpa only [FlagIso.faceEquiv_mk, Equiv.apply_symm_apply] using hq
  let R : RestrictedData
      (reducedMarkedClass (Dart := Fin (2 * E)) (s := s) V) :=
    ⟨L, hvalid⟩
  refine ⟨Quotient.mk _ R, ?_⟩
  change Quotient.mk (isomorphismSetoid E s V)
      (ActualMapProjection.ofPresentation R) =
    Quotient.mk (isomorphismSetoid E s V) A
  apply Quotient.sound
  apply isomorphic_symm
  refine ⟨e, ?_⟩
  intro j
  rfl

/-- The concrete map-class count is bounded by the labeled-presentation
orbit count, even though different local vertex orientations may yield
different presentation orbits. -/
theorem card_actualClasses_le_signedMapClasses {E s V : ℕ} :
    Nat.card (Classes E s V) ≤
      Nat.card (SignedMapClasses
        (reducedMarkedClass (Dart := Fin (2 * E)) (s := s) V)) :=
  Nat.card_le_card_of_surjective
    (ActualMapProjection.toActualClass (E := E) (s := s) (V := V))
    toActualClass_surjective

/-- Choose a presentation orbit above an actual class. The choice is only
used to index uniform bounds, whose constants do not depend on the chart. -/
noncomputable def presentationClass {E s V : ℕ} (q : Classes E s V) :
    SignedMapClasses
      (reducedMarkedClass (Dart := Fin (2 * E)) (s := s) V) :=
  Classical.choose (toActualClass_surjective q)

theorem presentationClass_spec {E s V : ℕ} (q : Classes E s V) :
    ActualMapProjection.toActualClass (presentationClass q) = q :=
  Classical.choose_spec (toActualClass_surjective q)

/-- A concrete labeled vertex presentation above each actual map class. -/
noncomputable def presentationRepresentative {E s V : ℕ}
    (q : Classes E s V) :
    RestrictedData
      (reducedMarkedClass (Dart := Fin (2 * E)) (s := s) V) :=
  (presentationClass q).out

/-- Forgetting the chosen chart recovers exactly the original actual class. -/
theorem presentationRepresentative_spec {E s V : ℕ} (q : Classes E s V) :
    Quotient.mk (isomorphismSetoid E s V)
      (ActualMapProjection.ofPresentation (presentationRepresentative q)) = q := by
  change ActualMapProjection.toActualClass
      (Quotient.mk _ (presentationClass q).out) = q
  rw [Quotient.out_eq (presentationClass q)]
  exact presentationClass_spec q

end GinibreProducts.Tails.ActualMapSurjection
