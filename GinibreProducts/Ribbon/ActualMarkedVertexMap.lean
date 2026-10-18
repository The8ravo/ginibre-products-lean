import GinibreProducts.Ribbon.ActualMapClass
import GinibreProducts.Ribbon.MarkedVertexDegreeBounds

/-!
Actual marked flag maps with retained marked degree-two vertices.

A face mark is an indexed oriented flag, as in `MarkedMap`.  Its supporting
vertex is the actual vertex quotient of that flag.  Every degree-two vertex
must support a mark; unmarked vertices therefore have degree at least three.
Distinct marks lie on distinct faces, but they may have one supporting vertex.
This is a larger model than the fully suppressed `MarkedMap` model.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.ActualMapClass

/-- An actual map in which marked degree-two vertices remain in `E` and `V`. -/
structure RetainedMarkedMap (E s V : ℕ) where
  map : FlagMap (StandardFlags E)
  marks : Fin s → StandardFlags E
  connected : map.system.IsConnected
  vertexCount : Nat.card map.Vertex = V
  halfedgeCount : Nat.card map.Halfedge = 2 * E
  minDegree : ∀ v, 2 ≤ map.toMultigraph.degree v
  distinctMarks : ∀ i j : Fin s, i ≠ j →
    ¬ map.faceSetoid (marks i) (marks j)
  everyFaceMarked : ∀ f : StandardFlags E, ∃ j : Fin s,
    map.faceSetoid f (marks j)
  degreeTwoMarked : ∀ v, map.toMultigraph.degree v = 2 →
    ∃ j : Fin s, (Quotient.mk map.vertexSetoid (marks j) : map.Vertex) = v

namespace RetainedMarkedMap

variable {E s V : ℕ} (A : RetainedMarkedMap E s V)

include A

/-- A mark retains its actual corner occurrence, not only this vertex. -/
def markVertex (j : Fin s) : A.map.toMultigraph.Vertex :=
  Quotient.mk A.map.vertexSetoid (A.marks j)

noncomputable def degreeData : MarkedVertexDegreeData A.map.toMultigraph.Vertex :=
  A.map.toMultigraph.markedVertexDegreeData A.minDegree

noncomputable def bivalentCount : ℕ := A.degreeData.bivalentCount

theorem edgeCount_eq : A.map.toMultigraph.edgeCount = E := by
  have hhalf : Fintype.card A.map.toMultigraph.Dart = 2 * E := by
    have h := A.halfedgeCount
    change Nat.card A.map.toMultigraph.Dart = 2 * E at h
    rwa [Nat.card_eq_fintype_card] at h
  have h := A.map.toMultigraph.card_dart_eq_two_mul_edgeCount
  omega

theorem vertexCount_eq : Fintype.card A.map.toMultigraph.Vertex = V := by
  have h := A.vertexCount
  change Nat.card A.map.toMultigraph.Vertex = V at h
  rwa [Nat.card_eq_fintype_card] at h

theorem defect_eq : A.degreeData.defect = (E : ℤ) - (V : ℤ) := by
  change (A.map.toMultigraph.edgeCount : ℤ) -
    (Fintype.card A.map.toMultigraph.Vertex : ℤ) = _
  rw [A.edgeCount_eq, A.vertexCount_eq]

/-- Every bivalent vertex consumes at least one indexed face mark. -/
theorem bivalentCount_le_marks : A.bivalentCount ≤ s :=
  A.degreeData.bivalentCount_le_of_support A.markVertex A.degreeTwoMarked

/-- A vertex supporting no indexed mark has degree at least three. -/
theorem unmarked_minDegree_three (v : A.map.Vertex)
    (hunmarked : ∀ j, A.markVertex j ≠ v) : 3 ≤ A.map.toMultigraph.degree v := by
  have hmin := A.minDegree v
  by_contra h
  have htwo : A.map.toMultigraph.degree v = 2 := by omega
  obtain ⟨j, hj⟩ := A.degreeTwoMarked v htwo
  exact hunmarked j hj

theorem defect_nonneg : 0 ≤ (E : ℤ) - (V : ℤ) := by
  have h := A.degreeData.defect_nonneg
  rwa [A.defect_eq] at h

theorem defect_eq_zero_iff :
    (E : ℤ) - (V : ℤ) = 0 ↔ ∀ v, A.map.toMultigraph.degree v = 2 := by
  have h := A.degreeData.defect_eq_zero_iff
  rw [A.defect_eq] at h
  exact h

/-- A connected noncycle map has positive defect; the excluded sector is
stated by its actual incidence degrees. -/
theorem defect_pos_of_not_all_degree_two
    (hnoncycle : ¬ ∀ v, A.map.toMultigraph.degree v = 2) :
    0 < (E : ℤ) - (V : ℤ) := by
  have h := A.degreeData.defect_pos_iff_not_all_degree_two.mpr hnoncycle
  rwa [A.defect_eq] at h

theorem edge_le_three_defect_add_bivalent :
    (E : ℤ) ≤ 3 * ((E : ℤ) - (V : ℤ)) + (A.bivalentCount : ℤ) := by
  have h := A.degreeData.edge_le_three_defect_add_bivalent
  change (A.map.toMultigraph.edgeCount : ℤ) ≤ _ at h
  rwa [A.edgeCount_eq, A.defect_eq] at h

theorem vertex_le_two_defect_add_bivalent :
    (V : ℤ) ≤ 2 * ((E : ℤ) - (V : ℤ)) + (A.bivalentCount : ℤ) := by
  have h := A.degreeData.vertex_le_two_defect_add_bivalent
  rwa [A.vertexCount_eq, A.defect_eq] at h

theorem edge_le_three_defect_add_marks :
    (E : ℤ) ≤ 3 * ((E : ℤ) - (V : ℤ)) + s := by
  have h := A.edge_le_three_defect_add_bivalent
  have hb := A.bivalentCount_le_marks
  omega

theorem vertex_le_two_defect_add_marks :
    (V : ℤ) ≤ 2 * ((E : ℤ) - (V : ℤ)) + s := by
  have h := A.vertex_le_two_defect_add_bivalent
  have hb := A.bivalentCount_le_marks
  omega

theorem deficit_identity :
    3 * ((E : ℤ) - (V : ℤ)) + (A.bivalentCount : ℤ) - E =
      ∑ v ∈ A.degreeData.higherVertices, ((A.map.toMultigraph.degree v : ℤ) - 3) := by
  have h := A.degreeData.three_defect_add_bivalent_sub_edge_eq_sum
  change 3 * A.degreeData.defect + (A.bivalentCount : ℤ) -
    (A.map.toMultigraph.edgeCount : ℤ) = _ at h
  rwa [A.defect_eq, A.edgeCount_eq] at h

theorem trivalent_higher_iff_edge_eq :
    (∀ v, 3 ≤ A.map.toMultigraph.degree v → A.map.toMultigraph.degree v = 3) ↔
      (E : ℤ) = 3 * ((E : ℤ) - (V : ℤ)) + (A.bivalentCount : ℤ) := by
  have h := A.degreeData.edge_eq_three_defect_add_bivalent_iff
  change (A.map.toMultigraph.edgeCount : ℤ) =
    3 * A.degreeData.defect + (A.bivalentCount : ℤ) ↔ _ at h
  rw [A.edgeCount_eq, A.defect_eq] at h
  exact h.symm

/-- The old fully suppressed model embeds by retaining its actual flags. -/
def ofFullySuppressed (B : MarkedMap E s V) : RetainedMarkedMap E s V where
  map := B.map
  marks := B.marks
  connected := B.connected
  vertexCount := B.vertexCount
  halfedgeCount := B.halfedgeCount
  minDegree v := Nat.le_trans (by decide : 2 ≤ 3) (B.minDegree v)
  distinctMarks := B.distinctMarks
  everyFaceMarked := B.everyFaceMarked
  degreeTwoMarked v hv := by have h := B.minDegree v; omega

/-- If no degree-two vertex remains, this is literally an old `MarkedMap`. -/
def toFullySuppressed (hno : ∀ v, A.map.toMultigraph.degree v ≠ 2) :
    MarkedMap E s V where
  map := A.map
  marks := A.marks
  connected := A.connected
  vertexCount := A.vertexCount
  halfedgeCount := A.halfedgeCount
  minDegree v := by have hm := A.minDegree v; have hn := hno v; omega
  distinctMarks := A.distinctMarks
  everyFaceMarked := A.everyFaceMarked

omit A in
private theorem map_ext {α : Type*} {M N : FlagMap α}
    (h0 : M.r0 = N.r0) (h1 : M.r1 = N.r1) (h2 : M.r2 = N.r2) : M = N := by
  cases M
  cases N
  cases h0
  cases h1
  cases h2
  rfl

theorem ext {B : RetainedMarkedMap E s V}
    (hmap : A.map = B.map) (hmarks : A.marks = B.marks) : A = B := by
  cases A
  cases B
  cases hmap
  cases hmarks
  rfl

/-- The finite raw code stores all three moves and every corner mark. -/
def code : Equiv.Perm (StandardFlags E) × Equiv.Perm (StandardFlags E) ×
    Equiv.Perm (StandardFlags E) × (Fin s → StandardFlags E) :=
  (A.map.r0, A.map.r1, A.map.r2, A.marks)

omit A in
theorem code_injective :
    Function.Injective (code (E := E) (s := s) (V := V)) := by
  intro B C h
  apply B.ext
  · apply map_ext
    · exact congrArg (fun x => x.1) h
    · exact congrArg (fun x => x.2.1) h
    · exact congrArg (fun x => x.2.2.1) h
  · exact congrArg (fun x => x.2.2.2) h

omit A in
instance : Finite (RetainedMarkedMap E s V) :=
  Finite.of_injective code code_injective

/-- Isomorphisms preserve the full map and each indexed corner flag. -/
def Isomorphic (B : RetainedMarkedMap E s V) : Prop :=
  ∃ e : FlagIso A.map B.map, ∀ j : Fin s, e.equiv (A.marks j) = B.marks j

theorem isomorphic_refl : A.Isomorphic A :=
  ⟨FlagIso.refl A.map, fun _ => rfl⟩

theorem isomorphic_symm {B : RetainedMarkedMap E s V}
    (h : A.Isomorphic B) : B.Isomorphic A := by
  obtain ⟨e, hm⟩ := h
  refine ⟨e.symm, ?_⟩
  intro j
  change e.equiv.symm (B.marks j) = A.marks j
  have hj := congrArg e.equiv.symm (hm j)
  simpa only [Equiv.symm_apply_apply] using hj.symm

theorem isomorphic_trans {B C : RetainedMarkedMap E s V}
    (hAB : A.Isomorphic B) (hBC : B.Isomorphic C) : A.Isomorphic C := by
  obtain ⟨e, he⟩ := hAB
  obtain ⟨f, hf⟩ := hBC
  refine ⟨e.trans f, ?_⟩
  intro j
  calc
    (e.trans f).equiv (A.marks j) = f.equiv (e.equiv (A.marks j)) := rfl
    _ = f.equiv (B.marks j) := by rw [he j]
    _ = C.marks j := hf j

end RetainedMarkedMap

def retainedIsomorphismSetoid (E s V : ℕ) : Setoid (RetainedMarkedMap E s V) where
  r := RetainedMarkedMap.Isomorphic
  iseqv := ⟨RetainedMarkedMap.isomorphic_refl,
    fun {_ _} h => RetainedMarkedMap.isomorphic_symm _ h,
    fun {_ _ _} hAB hBC => RetainedMarkedMap.isomorphic_trans _ hAB hBC⟩

/-- Genuine actual-map classes with the marked degree-two vertices retained. -/
abbrev RetainedClasses (E s V : ℕ) := Quotient (retainedIsomorphismSetoid E s V)

instance (E s V : ℕ) : Finite (RetainedClasses E s V) := inferInstance

end GinibreProducts.Ribbon.ActualMapClass
