import GinibreProducts.Ribbon.FlagIso
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Actual marked flag maps with retained marked degree-two vertices.

A face mark is an indexed oriented flag. Its supporting
vertex is the actual vertex quotient of that flag.  Every degree-two vertex
must support a mark; unmarked vertices therefore have degree at least three.
Distinct marks lie on distinct faces, but they may have one supporting vertex.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.ActualMapClass

/-- A convenient fixed flag set of cardinal `4 E`. -/
abbrev StandardFlags (E : ℕ) := Fin (2 * E) × Bool

theorem card_standardFlags (E : ℕ) :
    Fintype.card (StandardFlags E) = 4 * E := by
  simp [StandardFlags, Fintype.card_prod]; omega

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

private noncomputable def bivalentVertices : Finset A.map.toMultigraph.Vertex := by
  classical
  exact Finset.univ.filter (fun v => A.map.toMultigraph.degree v = 2)

noncomputable def bivalentCount : ℕ := A.bivalentVertices.card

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

private theorem degree_sum_int :
    ∑ v : A.map.toMultigraph.Vertex, (A.map.toMultigraph.degree v : ℤ) = 2 * (E : ℤ) := by
  calc
    _ = 2 * (A.map.toMultigraph.edgeCount : ℤ) := by exact_mod_cast A.map.toMultigraph.handshaking
    _ = _ := congrArg (fun n : ℕ => (2 : ℤ) * n) A.edgeCount_eq

private theorem sum_degree_sub_two :
    (∑ v : A.map.toMultigraph.Vertex, ((A.map.toMultigraph.degree v : ℤ) - 2)) =
      2 * ((E : ℤ) - V) := by
  rw [Finset.sum_sub_distrib, A.degree_sum_int]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A.vertexCount_eq]
  omega

private theorem degree_sub_two_nonneg (v : A.map.toMultigraph.Vertex) :
    0 ≤ (A.map.toMultigraph.degree v : ℤ) - 2 :=
  sub_nonneg.mpr (by exact_mod_cast A.minDegree v)

private noncomputable def markedVertices : Finset A.map.toMultigraph.Vertex := by
  classical
  exact Finset.univ.image A.markVertex

private theorem bivalentVertices_subset_markedVertices :
    A.bivalentVertices ⊆ A.markedVertices := by
  classical
  intro v hv
  obtain ⟨j, hj⟩ := A.degreeTwoMarked v (Finset.mem_filter.mp hv).2
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩

private theorem markedVertices_card_le : A.markedVertices.card ≤ s := by
  classical
  simpa only [markedVertices, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_image_le (s := Finset.univ) (f := A.markVertex))

/-- Every bivalent vertex consumes at least one indexed face mark. -/
theorem bivalentCount_le_marks : A.bivalentCount ≤ s :=
  (Finset.card_le_card A.bivalentVertices_subset_markedVertices).trans A.markedVertices_card_le

theorem bivalentCount_eq_marks_iff : A.bivalentCount = s ↔
    (∀ j, A.map.toMultigraph.degree (A.markVertex j) = 2) ∧
      Function.Injective A.markVertex := by
  classical
  have hsubset := A.bivalentVertices_subset_markedVertices
  constructor
  · intro hb
    have hcard : A.markedVertices.card = s := by
      have := Finset.card_le_card hsubset
      have := A.markedVertices_card_le
      unfold bivalentCount at hb
      omega
    have hsets : A.bivalentVertices = A.markedVertices :=
      Finset.eq_of_subset_of_card_le hsubset (by simpa only [hcard, bivalentCount] using hb.ge)
    have hinj := (Finset.card_image_iff (s := Finset.univ) (f := A.markVertex)).mp
      (by simpa only [markedVertices, Finset.card_univ, Fintype.card_fin] using hcard)
    refine ⟨fun j => ?_, fun i j h => hinj (Finset.mem_univ i) (Finset.mem_univ j) h⟩
    have hj : A.markVertex j ∈ A.bivalentVertices := by
      rw [hsets]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    exact (Finset.mem_filter.mp hj).2
  · rintro ⟨htwo, hinj⟩
    have heq : A.bivalentVertices = A.markedVertices := by
      apply Finset.Subset.antisymm hsubset
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htwo j⟩
    rw [bivalentCount, heq, markedVertices, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]

/-- A vertex supporting no indexed mark has degree at least three. -/
theorem unmarked_minDegree_three (v : A.map.Vertex)
    (hunmarked : ∀ j, A.markVertex j ≠ v) : 3 ≤ A.map.toMultigraph.degree v := by
  by_contra h
  have := A.minDegree v
  obtain ⟨j, hj⟩ := A.degreeTwoMarked v (by omega)
  exact hunmarked j hj

theorem defect_nonneg : 0 ≤ (E : ℤ) - (V : ℤ) := by
  have h : 0 ≤ ∑ v : A.map.toMultigraph.Vertex, ((A.map.toMultigraph.degree v : ℤ) - 2) :=
    Finset.sum_nonneg fun v _ => A.degree_sub_two_nonneg v
  rw [A.sum_degree_sub_two] at h
  omega

theorem defect_eq_zero_iff :
    (E : ℤ) - (V : ℤ) = 0 ↔ ∀ v, A.map.toMultigraph.degree v = 2 := by
  have h := Finset.sum_eq_zero_iff_of_nonneg
    (s := (Finset.univ : Finset A.map.toMultigraph.Vertex)) (fun v _ => A.degree_sub_two_nonneg v)
  rw [A.sum_degree_sub_two] at h
  constructor
  · intro hz v
    have := h.mp (by omega) v (Finset.mem_univ v)
    omega
  · intro htwo
    have := h.mpr (fun v _ => by simp [htwo v])
    omega

/-- Positive defect is the sector with some vertex of degree greater than two. -/
theorem defect_pos_of_not_all_degree_two
    (hnoncycle : ¬ ∀ v, A.map.toMultigraph.degree v = 2) :
    0 < (E : ℤ) - (V : ℤ) :=
  lt_of_le_of_ne A.defect_nonneg (fun h => hnoncycle (A.defect_eq_zero_iff.mp h.symm))

/-- The deficit counts the excess of the higher vertex degrees over three. -/
theorem deficit_identity :
    3 * ((E : ℤ) - (V : ℤ)) + (A.bivalentCount : ℤ) - E =
      ∑ v ∈ Finset.univ.filter (fun v : A.map.toMultigraph.Vertex => 3 ≤ A.map.toMultigraph.degree v),
        ((A.map.toMultigraph.degree v : ℤ) - 3) := by
  classical
  have hpoint (v : A.map.toMultigraph.Vertex) :
      (if 3 ≤ A.map.toMultigraph.degree v then (A.map.toMultigraph.degree v : ℤ) - 3 else 0) =
        ((A.map.toMultigraph.degree v : ℤ) - 3) +
          (if A.map.toMultigraph.degree v = 2 then 1 else 0) := by
    by_cases hv : A.map.toMultigraph.degree v = 2
    · simp [hv]
    · have := A.minDegree v
      simp [hv, show 3 ≤ A.map.toMultigraph.degree v by omega]
  have hb : (∑ v : A.map.toMultigraph.Vertex, if A.map.toMultigraph.degree v = 2 then (1 : ℤ) else 0) =
      (A.bivalentCount : ℤ) := by
    rw [← Finset.sum_filter]
    simp [bivalentCount, bivalentVertices]
  rw [Finset.sum_filter]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, A.degree_sum_int, hb]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A.vertexCount_eq]
  omega

private theorem deficitTerm_nonneg {v : A.map.toMultigraph.Vertex} (hv : 3 ≤ A.map.toMultigraph.degree v) :
    0 ≤ (A.map.toMultigraph.degree v : ℤ) - 3 :=
  sub_nonneg.mpr (by exact_mod_cast hv)

theorem edge_le_three_defect_add_bivalent :
    (E : ℤ) ≤ 3 * ((E : ℤ) - (V : ℤ)) + (A.bivalentCount : ℤ) := by
  rw [← sub_nonneg, A.deficit_identity]
  exact Finset.sum_nonneg fun _ hv => A.deficitTerm_nonneg (Finset.mem_filter.mp hv).2

theorem vertex_le_two_defect_add_bivalent :
    (V : ℤ) ≤ 2 * ((E : ℤ) - (V : ℤ)) + (A.bivalentCount : ℤ) := by
  have := A.edge_le_three_defect_add_bivalent
  omega

theorem edge_le_three_defect_add_marks :
    (E : ℤ) ≤ 3 * ((E : ℤ) - (V : ℤ)) + s := by
  have := A.edge_le_three_defect_add_bivalent
  have := A.bivalentCount_le_marks
  omega

theorem vertex_le_two_defect_add_marks :
    (V : ℤ) ≤ 2 * ((E : ℤ) - (V : ℤ)) + s := by
  have := A.vertex_le_two_defect_add_bivalent
  have := A.bivalentCount_le_marks
  omega

theorem trivalent_higher_iff_edge_eq :
    (∀ v, 3 ≤ A.map.toMultigraph.degree v → A.map.toMultigraph.degree v = 3) ↔
      (E : ℤ) = 3 * ((E : ℤ) - (V : ℤ)) + (A.bivalentCount : ℤ) := by
  classical
  let S := Finset.univ.filter (fun v : A.map.toMultigraph.Vertex => 3 ≤ A.map.toMultigraph.degree v)
  have hterm : ∀ v ∈ S, 0 ≤ (A.map.toMultigraph.degree v : ℤ) - 3 :=
    fun _ hv => A.deficitTerm_nonneg (Finset.mem_filter.mp hv).2
  have hs := Finset.sum_eq_zero_iff_of_nonneg hterm
  have hdef := A.deficit_identity
  change _ = ∑ v ∈ S, ((A.map.toMultigraph.degree v : ℤ) - 3) at hdef
  constructor
  · intro h
    have := hs.mpr (fun v hv => by simp [h v (Finset.mem_filter.mp hv).2])
    omega
  · intro h v hv
    have := hs.mp (by omega) v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    omega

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
