import GinibreProducts.Tails.SignedMapEnumeration
import GinibreProducts.Ribbon.ActualMapClass

/-!
# Forgetting a vertex presentation

A reduced marked presentation defines an actual three-involution flag map.
Changing dart labels gives an isomorphic marked flag map, so the construction
descends to presentation orbit classes. Local reversal of vertex directions
can identify further presentations; the resulting class map is intentionally
not asserted to be injective.
-/

set_option autoImplicit false

namespace GinibreProducts.Tails.ActualMapProjection

open RelabelAction
open Ribbon
open Ribbon.ActualMapClass

variable {E s V : ℕ}

/-- Forget the chosen vertex-rotation presentation while retaining all
three moves, the oriented marks, and the intrinsic reduced-map properties. -/
noncomputable def ofPresentation
    (M : RestrictedData
      (reducedMarkedClass (Dart := Fin (2 * E)) (s := s) V)) :
    MarkedMap E s V where
  map := M.1.presentation.flagMap
  marks := M.1.marks
  connected :=
    M.1.presentation.isConnected_iff_flagMap.mp M.2.1
  vertexCount :=
    (M.1.presentation.card_vertex).trans M.2.2.1
  halfedgeCount := by
    calc
      Nat.card (M.1.presentation.flagMap).Halfedge =
          Nat.card (Fin (2 * E)) :=
        Nat.card_congr M.1.presentation.halfedgeEquiv
      _ = 2 * E := by simp
  minDegree :=
    M.1.presentation.minDegreeThree_of_rotationMinThree M.2.2.2.1
  distinctMarks := M.2.2.2.2.1
  everyFaceMarked := M.2.2.2.2.2

/-- Dart relabeling induces an isomorphism of the underlying actual flag
maps, transporting the full marked flags. -/
def presentationRelabelIso (p : Equiv.Perm (Fin (2 * E)))
    (P : VertexPresentation.Data (Fin (2 * E))) :
    FlagIso P.flagMap (relabelPresentation p P).flagMap where
  equiv := flagRelabel p
  map0 := flagRelabel_edgeMove p P
  map1 := flagRelabel_cornerMove p P
  map2 := flagRelabel_halfedgeMove p P

theorem ofPresentation_smul_isomorphic
    (p : Equiv.Perm (Fin (2 * E)))
    (M : RestrictedData
      (reducedMarkedClass (Dart := Fin (2 * E)) (s := s) V)) :
    Isomorphic (ofPresentation M) (ofPresentation (p • M)) := by
  refine ⟨presentationRelabelIso p M.1.presentation, ?_⟩
  intro j
  rfl

/-- The canonical forgetful map from labeled-presentation orbits to
isomorphism classes of actual marked maps. -/
noncomputable def toActualClass :
    SignedMapClasses
      (reducedMarkedClass (Dart := Fin (2 * E)) (s := s) V) →
      Classes E s V :=
  Quotient.lift
    (fun M => Quotient.mk (isomorphismSetoid E s V) (ofPresentation M))
    (by
      intro M N h
      change M ∈ MulAction.orbit
        (Equiv.Perm (Fin (2 * E))) N at h
      obtain ⟨p, hp⟩ := MulAction.mem_orbit_iff.mp h
      subst M
      apply Quotient.sound
      exact isomorphic_symm (ofPresentation_smul_isomorphic p N))

end GinibreProducts.Tails.ActualMapProjection
