import GinibreProducts.Ribbon.ActualMarkedVertexMap
import GinibreProducts.Ribbon.FlagIsoDegree

/-!
The number of retained degree-two vertices is intrinsic to an actual map
isomorphism class.  The corrected degree bounds therefore descend to the
actual quotient carrier, rather than depending on a chosen representative.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.ActualMapClass

namespace RetainedMarkedMap

variable {E s V : ℕ} {A B : RetainedMarkedMap E s V}

def bivalentVertexEquiv (e : FlagIso A.map B.map) :
    {v : A.map.toMultigraph.Vertex // A.map.toMultigraph.degree v = 2} ≃
      {v : B.map.toMultigraph.Vertex // B.map.toMultigraph.degree v = 2} where
  toFun v := ⟨e.vertexEquiv v.val, by rw [← e.degree_eq]; exact v.property⟩
  invFun w := ⟨e.vertexEquiv.symm w.val, by
    rw [e.degree_eq]
    simpa only [Equiv.apply_symm_apply] using w.property⟩
  left_inv v := by apply Subtype.ext; exact Equiv.symm_apply_apply _ _
  right_inv w := by apply Subtype.ext; exact Equiv.apply_symm_apply _ _

theorem bivalentCount_eq_of_flagIso (e : FlagIso A.map B.map) :
    A.bivalentCount = B.bivalentCount := by
  classical
  have hc := Fintype.card_congr (bivalentVertexEquiv e)
  simpa [bivalentCount, degreeData, FiniteMultigraph.markedVertexDegreeData,
    MarkedVertexDegreeData.bivalentCount, Fintype.card_subtype] using hc

theorem bivalentCount_eq_of_isomorphic (h : A.Isomorphic B) :
    A.bivalentCount = B.bivalentCount := by
  obtain ⟨e, _⟩ := h
  exact bivalentCount_eq_of_flagIso e

end RetainedMarkedMap

/-- The actual number of retained degree-two vertices of an isomorphism class. -/
noncomputable def retainedClassBivalentCount {E s V : ℕ} :
    RetainedClasses E s V → ℕ :=
  Quotient.lift RetainedMarkedMap.bivalentCount
    (fun _ _ h => RetainedMarkedMap.bivalentCount_eq_of_isomorphic h)

@[simp] theorem retainedClassBivalentCount_mk {E s V : ℕ}
    (A : RetainedMarkedMap E s V) :
    retainedClassBivalentCount (Quotient.mk (retainedIsomorphismSetoid E s V) A) =
      A.bivalentCount := rfl

theorem retainedClassBivalentCount_le_marks {E s V : ℕ}
    (q : RetainedClasses E s V) : retainedClassBivalentCount q ≤ s := by
  refine Quotient.inductionOn q ?_
  intro A
  exact A.bivalentCount_le_marks

theorem retainedClass_edge_le_three_defect_add_bivalent {E s V : ℕ}
    (q : RetainedClasses E s V) :
    (E : ℤ) ≤ 3 * ((E : ℤ) - (V : ℤ)) + (retainedClassBivalentCount q : ℤ) := by
  refine Quotient.inductionOn q ?_
  intro A
  exact A.edge_le_three_defect_add_bivalent

theorem retainedClass_vertex_le_two_defect_add_bivalent {E s V : ℕ}
    (q : RetainedClasses E s V) :
    (V : ℤ) ≤ 2 * ((E : ℤ) - (V : ℤ)) + (retainedClassBivalentCount q : ℤ) := by
  refine Quotient.inductionOn q ?_
  intro A
  exact A.vertex_le_two_defect_add_bivalent

end GinibreProducts.Ribbon.ActualMapClass
