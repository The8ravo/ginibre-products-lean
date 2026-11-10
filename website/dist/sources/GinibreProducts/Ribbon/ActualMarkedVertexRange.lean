import GinibreProducts.Ribbon.ActualMarkedVertexMap

/-!
Intrinsic finite ranges for the actual retained-vertex map classes.

The actual edge count includes every marked degree-two vertex.  For fixed
positive defect `h` and face count `s` its range is `h + 1 ≤ E ≤ 3h + s`.
The sharper bound uses the actual number `b` of degree-two vertices.
No estimate for the cardinality of the old fully suppressed map classes is
silently transferred to this larger carrier.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.ActualMapClass

namespace RetainedMarkedMap

variable {E s V h : ℕ} (A : RetainedMarkedMap E s V)

include A

noncomputable def markedFaceEquiv : Fin s ≃ A.map.Face :=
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

theorem faceCount_eq : Nat.card A.map.Face = s := by
  calc
    Nat.card A.map.Face = Nat.card (Fin s) :=
      (Nat.card_congr A.markedFaceEquiv).symm
    _ = s := by simp

theorem edge_range_with_bivalent (hdefect : V + h = E) (hpos : 0 < h) :
    h + 1 ≤ E ∧ E ≤ 3 * h + A.bivalentCount := by
  have hEpos : 0 < E := by omega
  haveI : Nonempty A.map.toMultigraph.Vertex :=
    ⟨Quotient.mk A.map.vertexSetoid
      ((⟨0, by omega⟩ : Fin (2 * E)), false)⟩
  have hVpos : 0 < V := by
    have hc := Fintype.card_pos (α := A.map.toMultigraph.Vertex)
    rw [A.vertexCount_eq] at hc
    exact hc
  have hu := A.edge_le_three_defect_add_bivalent
  omega

theorem edge_range (hdefect : V + h = E) (hpos : 0 < h) :
    h + 1 ≤ E ∧ E ≤ 3 * h + s := by
  have hr := A.edge_range_with_bivalent hdefect hpos
  have hb := A.bivalentCount_le_marks
  omega

theorem trivalent_higher_iff (hdefect : V + h = E) :
    (∀ v, 3 ≤ A.map.toMultigraph.degree v → A.map.toMultigraph.degree v = 3) ↔
      E = 3 * h + A.bivalentCount := by
  have hz : (E : ℤ) - (V : ℤ) = (h : ℤ) := by omega
  rw [A.trivalent_higher_iff_edge_eq, hz]
  constructor <;> intro he <;> omega

/-- Saturating the edge bound forces one distinct bivalent vertex for
each face mark and degree three at every other vertex, and conversely. -/
theorem edge_eq_leading_iff (hdefect : V + h = E) :
    E = 3 * h + s ↔
      (∀ j, A.map.toMultigraph.degree (A.markVertex j) = 2) ∧
        Function.Injective A.markVertex ∧
        (∀ v, 3 ≤ A.map.toMultigraph.degree v → A.map.toMultigraph.degree v = 3) := by
  rw [← and_assoc, ← A.bivalentCount_eq_marks_iff, A.trivalent_higher_iff hdefect]
  have := A.bivalentCount_le_marks
  have := A.edge_le_three_defect_add_bivalent
  omega

omit A in
theorem vertex_eq_leading_of_edge_eq (hdefect : V + h = E)
    (hlead : E = 3 * h + s) : V = 2 * h + s := by
  omega

end RetainedMarkedMap

/-- Actual retained map classes at fixed positive defect, indexed by their
actual edge counts.  All three counts `s`, `h`, and `E` are intrinsic. -/
abbrev RetainedMapIndex (s h : ℕ) :=
  Σ E : Finset.Icc (h + 1) (3 * h + s), RetainedClasses E.val s (E.val - h)

instance (s h : ℕ) : Finite (RetainedMapIndex s h) := by
  unfold RetainedMapIndex
  infer_instance

theorem card_retainedMapIndex (s h : ℕ) :
    Nat.card (RetainedMapIndex s h) =
      ∑ E ∈ Finset.Icc (h + 1) (3 * h + s),
        Nat.card (RetainedClasses E s (E - h)) := by
  classical
  rw [Nat.card_sigma]
  exact Finset.sum_coe_sort (Finset.Icc (h + 1) (3 * h + s))
    (fun E : ℕ => Nat.card (RetainedClasses E s (E - h)))

end GinibreProducts.Ribbon.ActualMapClass
