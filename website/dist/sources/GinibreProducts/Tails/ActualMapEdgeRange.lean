import GinibreProducts.Tails.ActualMapBound
import GinibreProducts.Tails.PresentationEdgeRange
import GinibreProducts.Tails.ModerateEdgeRange
import GinibreProducts.Ribbon.Euler
import Mathlib.Data.Fintype.BigOperators

/-!
# The finite edge range of actual reduced maps

The carrier below is a finite disjoint union of genuine marked flag-map
isomorphism classes. Its edge interval follows from intrinsic incidence
degrees. The final bound combines that interval with the actual map-class
surjection bound; it does not define a map count by a numerical majorant.
-/

set_option autoImplicit false

open scoped BigOperators

namespace GinibreProducts.Ribbon.ActualMapClass

variable {E s V h : ℕ}

/-- The actual oriented face marks identify all face classes. -/
noncomputable def MarkedMap.markedFaceEquiv (A : MarkedMap E s V) :
    Fin s ≃ A.map.Face :=
  Equiv.ofBijective
    (fun j => Quotient.mk A.map.faceSetoid (A.marks j))
    ⟨by
      intro i j heq
      by_contra hij
      exact A.distinctMarks i j hij (Quotient.exact heq),
      by
      intro q
      refine Quotient.inductionOn q ?_
      intro f
      obtain ⟨j, hj⟩ := A.everyFaceMarked f
      exact ⟨j, (Quotient.sound hj).symm⟩⟩

theorem MarkedMap.faceCount_eq (A : MarkedMap E s V) :
    Nat.card A.map.Face = s := by
  calc
    Nat.card A.map.Face = Nat.card (Fin s) :=
      (Nat.card_congr A.markedFaceEquiv).symm
    _ = s := by simp

/-- The intrinsic graph of an actual map has its prescribed `E` edges. -/
theorem MarkedMap.edgeCount_eq (A : MarkedMap E s V) :
    A.map.toMultigraph.edgeCount = E := by
  have hhalf : Fintype.card A.map.toMultigraph.Dart = 2 * E := by
    have h := A.halfedgeCount
    change Nat.card A.map.toMultigraph.Dart = 2 * E at h
    rwa [Nat.card_eq_fintype_card] at h
  have h := A.map.toMultigraph.card_dart_eq_two_mul_edgeCount
  omega

/-- The incidence graph has the prescribed intrinsic vertex count. -/
theorem MarkedMap.vertexCount_eq (A : MarkedMap E s V) :
    Fintype.card A.map.toMultigraph.Vertex = V := by
  have h := A.vertexCount
  change Nat.card A.map.toMultigraph.Vertex = V at h
  rwa [Nat.card_eq_fintype_card] at h

/-- Euler's inequality bounds the marked face count by the defect. -/
theorem MarkedMap.face_le_defect_add_two (A : MarkedMap E s V)
    (hdefect : V + h = E) : s ≤ h + 2 := by
  by_cases hs : 0 < s
  · have heuler := A.map.euler_le A.connected (A.marks ⟨0, hs⟩)
    rw [A.vertexCount, A.faceCount_eq, A.map.natCard_edge_eq_edgeCount,
      A.edgeCount_eq] at heuler
    omega
  · omega

/-- Degree at least three bounds the edge count at fixed positive defect. -/
theorem MarkedMap.edge_range (A : MarkedMap E s V)
    (hdefect : V + h = E) (hpos : 0 < h) :
    h + 1 ≤ E ∧ E ≤ 3 * h := by
  have hEpos : 0 < E := by omega
  haveI : Nonempty A.map.toMultigraph.Vertex :=
    ⟨Quotient.mk A.map.vertexSetoid
      ((⟨0, by omega⟩ : Fin (2 * E)), false)⟩
  have hVpos : 0 < V := by
    have hc := Fintype.card_pos (α := A.map.toMultigraph.Vertex)
    rw [A.vertexCount_eq] at hc
    exact hc
  have hdegree := (A.map.toMultigraph.reducedDegreeData A.minDegree).edge_le_three_defect
  change (A.map.toMultigraph.edgeCount : ℤ) ≤
    3 * ((A.map.toMultigraph.edgeCount : ℤ) -
      (Fintype.card A.map.toMultigraph.Vertex : ℤ)) at hdegree
  rw [A.edgeCount_eq, A.vertexCount_eq] at hdegree
  omega

/-- Outside the intrinsic edge range there are no actual map classes. -/
theorem card_classes_eq_zero_of_not_edge_range
    (hdefect : V + h = E) (hpos : 0 < h)
    (hout : ¬ (h + 1 ≤ E ∧ E ≤ 3 * h)) :
    Nat.card (Classes E s V) = 0 := by
  apply Finite.card_eq_zero_iff.mpr
  exact ⟨fun q => Quotient.inductionOn q
    (fun A => hout (A.edge_range hdefect hpos))⟩

end GinibreProducts.Ribbon.ActualMapClass

namespace GinibreProducts.Tails

open Ribbon.ActualMapClass

/-- Actual reduced map classes of a given positive defect, with their edge
counts retained as part of the object. -/
abbrev ModerateActualMapClasses (s h : ℕ) :=
  Σ E : Finset.Icc (h + 1) (3 * h), Classes E.val s (E.val - h)

instance (s h : ℕ) : Finite (ModerateActualMapClasses s h) := by
  unfold ModerateActualMapClasses
  infer_instance

/-- Counting the disjoint union keeps the actual class cardinal in each
edge fiber. -/
theorem card_moderateActualMapClasses (s h : ℕ) :
    Nat.card (ModerateActualMapClasses s h) =
      ∑ E ∈ Finset.Icc (h + 1) (3 * h), Nat.card (Classes E s (E - h)) := by
  classical
  rw [Nat.card_sigma]
  exact Finset.sum_coe_sort (Finset.Icc (h + 1) (3 * h))
    (fun E : ℕ => Nat.card (Classes E s (E - h)))

/-- Summing over the actual finite map classes at fixed positive defect
costs one extra power of the defect and an exponential constant. -/
theorem card_moderateActualMapClasses_le (s h : ℕ)
    (hs : 0 < s) (hh : 0 < h) :
    (Nat.card (ModerateActualMapClasses s h) : ℝ) ≤
      (((64 * 4 ^ s : ℕ) : ℝ) ^ 3 * (3 : ℝ) ^ (s + 2)) ^ h *
        (h : ℝ) ^ (h + s + 1) := by
  classical
  have hCnat : 1 ≤ (64 * 4 ^ s : ℕ) :=
    Nat.succ_le_iff.mpr (by positivity)
  have hC : (1 : ℝ) ≤ ((64 * 4 ^ s : ℕ) : ℝ) := by exact_mod_cast hCnat
  calc
    (Nat.card (ModerateActualMapClasses s h) : ℝ) =
        ∑ E ∈ Finset.Icc (h + 1) (3 * h),
          (Nat.card (Classes E s (E - h)) : ℝ) := by
      rw [card_moderateActualMapClasses, Nat.cast_sum]
    _ ≤ ∑ E ∈ Finset.Icc (h + 1) (3 * h),
        ((64 * 4 ^ s : ℕ) : ℝ) ^ E * (E : ℝ) ^ (h + s) := by
      apply Finset.sum_le_sum
      intro E hE
      have hEpos : 0 < E := by have := (Finset.mem_Icc.mp hE).1; omega
      have hdefect : (E - h) + h = E := by
        have := (Finset.mem_Icc.mp hE).1
        omega
      exact_mod_cast card_actualMapClasses_le E s (E - h) h hs hEpos hdefect
    _ ≤ (((64 * 4 ^ s : ℕ) : ℝ) ^ 3 * (3 : ℝ) ^ (s + 2)) ^ h *
        (h : ℝ) ^ (h + s + 1) :=
      moderate_edge_sum_le_constant_pow _ h s hC hh

end GinibreProducts.Tails
