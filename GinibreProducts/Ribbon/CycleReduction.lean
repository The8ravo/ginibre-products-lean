import GinibreProducts.Ribbon.FlagSuppressionReduction
import GinibreProducts.Ribbon.CycleNormalForm

/-!
Actual degree-two ribbon cycles contract to one loop.  The contractions
are the local three-involution splices, so the final four flags, their
endpoint roles, and the equivalences of face quotients come from the
original ribbon.  The two possible corner involutions then distinguish
one face from two faces, without an orientability assumption.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon

namespace FiniteMultigraph

/-- A zero-defect graph of minimum degree two has exact degree two at
every vertex, by its actual incidence handshaking identity. -/
theorem degree_eq_two_of_minDegree_two_of_defect_eq_zero
    (G : FiniteMultigraph) (hmin : ∀ v : G.Vertex, 2 ≤ G.degree v)
    (hdefect : G.defect = 0) (v : G.Vertex) : G.degree v = 2 := by
  have he : G.edgeCount = Fintype.card G.Vertex := by
    unfold defect at hdefect
    omega
  have hle : ∀ w ∈ (Finset.univ : Finset G.Vertex), (2 : ℕ) ≤ G.degree w :=
    fun w _ => hmin w
  have hsum : (∑ _ : G.Vertex, (2 : ℕ)) = ∑ w, G.degree w := by
    rw [G.handshaking, he]
    simp [Nat.mul_comm]
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum v (Finset.mem_univ v)).symm

end FiniteMultigraph

namespace FlagSuppressionReduction

variable {B C : FiniteOrientedRibbon}

/-- Exact degree two persists through the actual ribbon splices. -/
theorem all_degree_two_result (red : FlagSuppressionReduction B C)
    (hdegree : ∀ v : B.graph.Vertex, B.graph.degree v = 2) :
    ∀ v : C.graph.Vertex, C.graph.degree v = 2 := by
  induction red with
  | refl B => exact hdegree
  | step D E hcenter tail ih =>
      apply ih
      intro w
      change D.map.toMultigraph.degree w = 2
      rw [D.map_degree E hcenter]
      exact hdegree _

end FlagSuppressionReduction

namespace FiniteOrientedRibbon

/-- A finite connected ribbon whose vertices all have degree two admits
actual ribbon suppression to one degree-two vertex. -/
theorem exists_suppression_to_oneVertex_of_all_degree_two
    (B : FiniteOrientedRibbon) (hconn : B.graph.Connected)
    (hdegree : ∀ v : B.graph.Vertex, B.graph.degree v = 2) :
    ∃ C : FiniteOrientedRibbon, FlagSuppressionReduction B C ∧
      C.graph.Connected ∧ Fintype.card C.graph.Vertex = 1 ∧
      (∀ v : C.graph.Vertex, C.graph.degree v = 2) := by
  classical
  by_cases hone : Fintype.card B.graph.Vertex = 1
  · exact ⟨B, .refl B, hconn, hone, hdegree⟩
  · obtain ⟨v⟩ := hconn.1
    have hother : ∃ w : B.graph.Vertex, w ≠ v := by
      by_contra hn
      have hall : ∀ w : B.graph.Vertex, w = v := by
        intro w
        by_contra hw
        exact hn ⟨w, hw⟩
      letI : Unique B.graph.Vertex := { default := v, uniq := hall }
      exact hone Fintype.card_unique
    obtain ⟨D, hD, E, hE, _hiso, hconnD, _hdef, _hface, _hsystem⟩ :=
      B.map.exists_degreeTwo_flagSuppression_of_other v (hdegree v) hconn hother
    have hcenter : ∀ f, D.center f ↔
        (Quotient.mk B.map.vertexSetoid f : B.map.Vertex) = E.center := by
      intro f
      rw [hE]
      exact hD f
    have hdegreeD : ∀ w : (B.suppress D).graph.Vertex,
        (B.suppress D).graph.degree w = 2 := by
      intro w
      change D.map.toMultigraph.degree w = 2
      rw [D.map_degree E hcenter]
      exact hdegree _
    obtain ⟨C, red, hconnC, honeC, hdegreeC⟩ :=
      exists_suppression_to_oneVertex_of_all_degree_two
        (B.suppress D) hconnD hdegreeD
    exact ⟨C, .step D E hcenter red, hconnC, honeC, hdegreeC⟩
termination_by Fintype.card B.graph.Vertex
decreasing_by
  have hvcard := D.map_card_vertex_add_one E hcenter
  change Fintype.card D.map.toMultigraph.Vertex < Fintype.card B.map.toMultigraph.Vertex
  omega

/-- The one-loop result retains the actual face quotient and any full flag
connectivity of the original cycle. -/
theorem exists_suppression_to_oneVertex_with_faces
    (B : FiniteOrientedRibbon) (hconn : B.graph.Connected)
    (hdegree : ∀ v : B.graph.Vertex, B.graph.degree v = 2) :
    ∃ C : FiniteOrientedRibbon, FlagSuppressionReduction B C ∧
      C.graph.Connected ∧ Fintype.card C.graph.Vertex = 1 ∧
      (∀ v : C.graph.Vertex, C.graph.degree v = 2) ∧
      (B.map.system.IsConnected → C.map.system.IsConnected) ∧
      C.graph.defect = B.graph.defect ∧
      Nonempty (B.map.Face ≃ C.map.Face) := by
  obtain ⟨C, red, hconnC, honeC, hdegreeC⟩ :=
    B.exists_suppression_to_oneVertex_of_all_degree_two hconn hdegree
  exact ⟨C, red, hconnC, honeC, hdegreeC,
    red.system_connected_result, red.defect_eq, red.face_equiv⟩

/-- The final four flags are actual surviving flags.  Their corner move
is either the endpoint move or the product of endpoint and strip moves.
The corresponding Boolean or singleton coordinate identifies both the
final and the original actual face quotient. -/
theorem exists_cycle_normal_form
    (B : FiniteOrientedRibbon) (hconn : B.graph.Connected)
    (hdegree : ∀ v : B.graph.Vertex, B.graph.degree v = 2) :
    ∃ C : FiniteOrientedRibbon, FlagSuppressionReduction B C ∧
      C.graph.Connected ∧ Fintype.card C.graph.Vertex = 1 ∧
      (∀ v : C.graph.Vertex, C.graph.degree v = 2) ∧
      (B.map.system.IsConnected → C.map.system.IsConnected) ∧
      Nonempty (B.map.Face ≃ C.map.Face) ∧
      ∃ _c : C.Flag, Fintype.card C.Flag = 4 ∧
        Nonempty ((Bool × Bool) ≃ C.Flag) ∧
        (((∀ f : C.Flag, C.map.r1 f = C.map.r0 f) ∧
            Nonempty (C.map.Face ≃ Bool) ∧
            Nonempty (B.map.Face ≃ Bool) ∧ Nat.card B.map.Face = 2) ∨
          ((∀ f : C.Flag, C.map.r1 f = C.map.r0 (C.map.r2 f)) ∧
            Nonempty (C.map.Face ≃ PUnit.{1}) ∧
            Nonempty (B.map.Face ≃ PUnit.{1}) ∧ Nat.card B.map.Face = 1)) := by
  obtain ⟨C, red, hconnC, honeC, hdegreeC⟩ :=
    B.exists_suppression_to_oneVertex_of_all_degree_two hconn hdegree
  obtain ⟨v⟩ := hconnC.1
  obtain ⟨c, _hc⟩ := Quotient.exists_rep (show C.map.Vertex from v)
  obtain ⟨hcard, hcases⟩ :=
    C.map.oneVertex_degreeTwo_normal_form honeC hdegreeC c
  refine ⟨C, red, hconnC, honeC, hdegreeC, red.system_connected_result,
    red.face_equiv, c, hcard,
    ⟨C.map.oneVertex_degreeTwo_flagEquiv honeC hdegreeC c⟩, ?_⟩
  obtain ⟨e⟩ := red.face_equiv
  rcases hcases with ⟨hc, hfaces⟩ | ⟨hc, hfaces⟩
  · let finalFaces := C.map.oneVertex_degreeTwo_faceEquiv_bool honeC hdegreeC c hc
    exact Or.inl ⟨C.map.oneVertex_degreeTwo_r1_eq_r0 honeC hdegreeC c hc,
      ⟨finalFaces⟩, ⟨e.trans finalFaces⟩, red.card_face_eq.symm.trans hfaces⟩
  · let finalFaces := C.map.oneVertex_degreeTwo_faceEquiv_punit honeC hdegreeC c hc
    exact Or.inr ⟨C.map.oneVertex_degreeTwo_r1_eq_r0_r2 honeC hdegreeC c hc,
      ⟨finalFaces⟩, ⟨e.trans finalFaces⟩, red.card_face_eq.symm.trans hfaces⟩

/-- A connected degree-two ribbon has one or two actual face classes,
with an equivalence rather than only a face count. -/
theorem cycle_face_equiv_bool_or_punit
    (B : FiniteOrientedRibbon) (hconn : B.graph.Connected)
    (hdegree : ∀ v : B.graph.Vertex, B.graph.degree v = 2) :
    Nonempty (B.map.Face ≃ Bool) ∨ Nonempty (B.map.Face ≃ PUnit.{1}) := by
  obtain ⟨C, _red, _hconnC, _honeC, _hdegreeC, _hflags, _hfaces,
    c, _hcard, _hcoord, hcases⟩ := B.exists_cycle_normal_form hconn hdegree
  rcases hcases with ⟨_hcorner, _hfinal, hfaces, _hcard⟩ |
    ⟨_hcorner, _hfinal, hfaces, _hcard⟩
  · exact Or.inl hfaces
  · exact Or.inr hfaces

theorem cycle_card_face_eq_one_or_two
    (B : FiniteOrientedRibbon) (hconn : B.graph.Connected)
    (hdegree : ∀ v : B.graph.Vertex, B.graph.degree v = 2) :
    Nat.card B.map.Face = 1 ∨ Nat.card B.map.Face = 2 := by
  obtain ⟨C, _red, _hconnC, _honeC, _hdegreeC, _hflags, _hfaces,
    c, _hcard, _hcoord, hcases⟩ := B.exists_cycle_normal_form hconn hdegree
  rcases hcases with ⟨_hcorner, _hfinal, _hfaces, hcard⟩ |
    ⟨_hcorner, _hfinal, _hfaces, hcard⟩
  · exact Or.inr hcard
  · exact Or.inl hcard

/-- The actual zero-defect two-core contracts to one loop while preserving
its faces and prescribed endpoint roles. -/
theorem exists_suppression_to_oneVertex_of_minDegree_two_of_defect_eq_zero
    (B : FiniteOrientedRibbon) (hconn : B.graph.Connected)
    (hmin : ∀ v : B.graph.Vertex, 2 ≤ B.graph.degree v)
    (hdefect : B.graph.defect = 0) :
    ∃ C : FiniteOrientedRibbon, FlagSuppressionReduction B C ∧
      C.graph.Connected ∧ Fintype.card C.graph.Vertex = 1 ∧
      (∀ v : C.graph.Vertex, C.graph.degree v = 2) ∧
      (B.map.system.IsConnected → C.map.system.IsConnected) ∧
      C.graph.defect = B.graph.defect ∧
      Nonempty (B.map.Face ≃ C.map.Face) :=
  B.exists_suppression_to_oneVertex_with_faces hconn
    (B.graph.degree_eq_two_of_minDegree_two_of_defect_eq_zero hmin hdefect)

theorem cycle_face_equiv_bool_or_punit_of_minDegree_two_of_defect_eq_zero
    (B : FiniteOrientedRibbon) (hconn : B.graph.Connected)
    (hmin : ∀ v : B.graph.Vertex, 2 ≤ B.graph.degree v)
    (hdefect : B.graph.defect = 0) :
    Nonempty (B.map.Face ≃ Bool) ∨ Nonempty (B.map.Face ≃ PUnit.{1}) :=
  B.cycle_face_equiv_bool_or_punit hconn
    (B.graph.degree_eq_two_of_minDegree_two_of_defect_eq_zero hmin hdefect)

theorem cycle_card_face_eq_one_or_two_of_minDegree_two_of_defect_eq_zero
    (B : FiniteOrientedRibbon) (hconn : B.graph.Connected)
    (hmin : ∀ v : B.graph.Vertex, 2 ≤ B.graph.degree v)
    (hdefect : B.graph.defect = 0) :
    Nat.card B.map.Face = 1 ∨ Nat.card B.map.Face = 2 :=
  B.cycle_card_face_eq_one_or_two hconn
    (B.graph.degree_eq_two_of_minDegree_two_of_defect_eq_zero hmin hdefect)

end FiniteOrientedRibbon
end GinibreProducts.Ribbon
