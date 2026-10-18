import GinibreProducts.Ribbon.Multigraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
Degree bounds for a graph whose marked degree-two vertices are retained.

The degree counts incidences, so a loop contributes two.  Write `b` for the
number of degree-two vertices and `h = E - V` for the integer defect.  The
bounds are `V ≤ 2h + b` and `E ≤ 3h + b`.  The all-degree-two case has `h = 0`;
positivity requires, and is equivalent to, the existence of a higher vertex.
No assertion about marks, connectedness, suppression, or reconstruction is
encoded in the arithmetic interface.  An actual marked map must supply them.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon

/-- Incidence degrees of a finite graph, retaining degree-two vertices. -/
structure MarkedVertexDegreeData (Vertex : Type*) [Fintype Vertex] where
  degree : Vertex → ℕ
  edgeCount : ℕ
  minDegree : ∀ v, 2 ≤ degree v
  handshaking : ∑ v, degree v = 2 * edgeCount

namespace MarkedVertexDegreeData

variable {Vertex : Type*} [Fintype Vertex] (D : MarkedVertexDegreeData Vertex)

/-- The defect uses all retained vertices and edges. -/
def defect : ℤ := (D.edgeCount : ℤ) - (Fintype.card Vertex : ℤ)

/-- The number of actual degree-two vertices. -/
noncomputable def bivalentCount : ℕ := by
  classical
  exact (Finset.univ.filter fun v => D.degree v = 2).card

/-- The vertices that remain after suppressing all degree-two vertices. -/
noncomputable def higherVertices : Finset Vertex := by
  classical
  exact Finset.univ.filter fun v => 3 ≤ D.degree v

theorem handshaking_int : ∑ v, (D.degree v : ℤ) = 2 * (D.edgeCount : ℤ) := by
  exact_mod_cast D.handshaking

theorem sum_degree_sub_two :
    (∑ v, ((D.degree v : ℤ) - 2)) = 2 * D.defect := by
  rw [Finset.sum_sub_distrib, D.handshaking_int]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold defect
  ring

theorem defect_nonneg : 0 ≤ D.defect := by
  have hsum : 0 ≤ ∑ v, ((D.degree v : ℤ) - 2) := by
    apply Finset.sum_nonneg
    intro v _
    have hd : (2 : ℤ) ≤ (D.degree v : ℤ) := by exact_mod_cast D.minDegree v
    omega
  rw [D.sum_degree_sub_two] at hsum
  omega

/-- Zero defect is exactly the degree-two sector.  For a nonempty connected
incidence graph this is the cycle sector, including loops and double edges. -/
theorem defect_eq_zero_iff : D.defect = 0 ↔ ∀ v, D.degree v = 2 := by
  constructor
  · intro hz
    have hsum : ∑ v, ((D.degree v : ℤ) - 2) = 0 := by
      rw [D.sum_degree_sub_two, hz]
      simp
    have hn : ∀ v ∈ (Finset.univ : Finset Vertex),
        0 ≤ (D.degree v : ℤ) - 2 := by
      intro v _
      have hd : (2 : ℤ) ≤ (D.degree v : ℤ) := by exact_mod_cast D.minDegree v
      omega
    have hp := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hsum
    intro v
    have hv := hp v (Finset.mem_univ v)
    omega
  · intro hd
    have hsum : ∑ v, ((D.degree v : ℤ) - 2) = 0 := by simp [hd]
    rw [D.sum_degree_sub_two] at hsum
    omega

theorem defect_pos_iff_not_all_degree_two :
    0 < D.defect ↔ ¬ ∀ v, D.degree v = 2 := by
  have hn := D.defect_nonneg
  rw [← D.defect_eq_zero_iff]
  omega

theorem defect_pos_iff_exists_higher_vertex :
    0 < D.defect ↔ ∃ v, 3 ≤ D.degree v := by
  rw [D.defect_pos_iff_not_all_degree_two]
  constructor
  · intro hn
    by_contra h
    apply hn
    intro v
    have hv : ¬ 3 ≤ D.degree v := fun hv => h ⟨v, hv⟩
    have hm := D.minDegree v
    omega
  · rintro ⟨v, hv⟩ hall
    have htwo := hall v
    omega

theorem sum_bivalent_indicator :
    (∑ v, if D.degree v = 2 then (1 : ℤ) else 0) = (D.bivalentCount : ℤ) := by
  classical
  rw [← Finset.sum_filter]
  simp [bivalentCount]

/-- The exact deficit counts only the excess above three at higher vertices. -/
theorem three_defect_add_bivalent_sub_edge_eq_sum :
    3 * D.defect + (D.bivalentCount : ℤ) - (D.edgeCount : ℤ) =
      ∑ v ∈ D.higherVertices, ((D.degree v : ℤ) - 3) := by
  classical
  have hpoint : ∀ v, (if 3 ≤ D.degree v then (D.degree v : ℤ) - 3 else 0) =
      ((D.degree v : ℤ) - 3) + if D.degree v = 2 then (1 : ℤ) else 0 := by
    intro v
    by_cases ht : D.degree v = 2
    · simp [ht]
    · have hd : 3 ≤ D.degree v := by
        have hm := D.minDegree v
        omega
      simp [ht, hd]
  calc
    3 * D.defect + (D.bivalentCount : ℤ) - (D.edgeCount : ℤ) =
        (∑ v, ((D.degree v : ℤ) - 3)) +
          ∑ v, if D.degree v = 2 then (1 : ℤ) else 0 := by
      rw [D.sum_bivalent_indicator, Finset.sum_sub_distrib, D.handshaking_int]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      unfold defect
      ring
    _ = ∑ v, if 3 ≤ D.degree v then (D.degree v : ℤ) - 3 else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun v _ => (hpoint v).symm)
    _ = ∑ v ∈ D.higherVertices, ((D.degree v : ℤ) - 3) := by
      simp only [higherVertices, Finset.sum_filter]

theorem three_defect_add_bivalent_sub_edge_nonneg :
    0 ≤ 3 * D.defect + (D.bivalentCount : ℤ) - (D.edgeCount : ℤ) := by
  rw [D.three_defect_add_bivalent_sub_edge_eq_sum]
  apply Finset.sum_nonneg
  intro v hv
  have hd : 3 ≤ D.degree v := (Finset.mem_filter.mp hv).2
  have hcast : (3 : ℤ) ≤ (D.degree v : ℤ) := by exact_mod_cast hd
  omega

theorem edge_le_three_defect_add_bivalent :
    (D.edgeCount : ℤ) ≤ 3 * D.defect + (D.bivalentCount : ℤ) := by
  have h := D.three_defect_add_bivalent_sub_edge_nonneg
  omega

theorem vertex_le_two_defect_add_bivalent :
    (Fintype.card Vertex : ℤ) ≤ 2 * D.defect + (D.bivalentCount : ℤ) := by
  have h := D.edge_le_three_defect_add_bivalent
  unfold defect at *
  omega

/-- Equality holds exactly when every nonbivalent vertex is trivalent. -/
theorem edge_eq_three_defect_add_bivalent_iff :
    (D.edgeCount : ℤ) = 3 * D.defect + (D.bivalentCount : ℤ) ↔
      ∀ v, 3 ≤ D.degree v → D.degree v = 3 := by
  classical
  constructor
  · intro he
    have hsum : ∑ v ∈ D.higherVertices, ((D.degree v : ℤ) - 3) = 0 := by
      rw [← D.three_defect_add_bivalent_sub_edge_eq_sum, ← he]
      omega
    have hn : ∀ v ∈ D.higherVertices, 0 ≤ (D.degree v : ℤ) - 3 := by
      intro v hv
      have hd : 3 ≤ D.degree v := (Finset.mem_filter.mp hv).2
      omega
    have hp := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hsum
    intro v hv
    have hz := hp v (by simp [higherVertices, hv])
    omega
  · intro ht
    have hsum : ∑ v ∈ D.higherVertices, ((D.degree v : ℤ) - 3) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have hd : 3 ≤ D.degree v := (Finset.mem_filter.mp hv).2
      simp [ht v hd]
    rw [← D.three_defect_add_bivalent_sub_edge_eq_sum] at hsum
    omega

theorem vertex_eq_two_defect_add_bivalent_of_trivalent
    (ht : ∀ v, 3 ≤ D.degree v → D.degree v = 3) :
    (Fintype.card Vertex : ℤ) = 2 * D.defect + (D.bivalentCount : ℤ) := by
  have he := D.edge_eq_three_defect_add_bivalent_iff.mpr ht
  unfold defect at *
  omega

/-- Any injective assignment of bivalent vertices to marks proves `b ≤ s`. -/
theorem bivalentCount_le_of_support {s : ℕ} (marks : Fin s → Vertex)
    (hmark : ∀ v, D.degree v = 2 → ∃ j, marks j = v) :
    D.bivalentCount ≤ s := by
  classical
  let B := {v : Vertex // D.degree v = 2}
  let chooseMark : B → Fin s := fun v => Classical.choose (hmark v.val v.property)
  have hchoose : ∀ v : B, marks (chooseMark v) = v.val := fun v =>
    Classical.choose_spec (hmark v.val v.property)
  have hinj : Function.Injective chooseMark := by
    intro v w h
    apply Subtype.ext
    exact (hchoose v).symm.trans ((congrArg marks h).trans (hchoose w))
  have hc := Fintype.card_le_of_injective chooseMark hinj
  simpa [B, bivalentCount, Fintype.card_subtype] using hc

theorem edge_le_three_defect_add_marks {s : ℕ} (marks : Fin s → Vertex)
    (hmark : ∀ v, D.degree v = 2 → ∃ j, marks j = v) :
    (D.edgeCount : ℤ) ≤ 3 * D.defect + s := by
  have hb := D.bivalentCount_le_of_support marks hmark
  have he := D.edge_le_three_defect_add_bivalent
  omega

theorem vertex_le_two_defect_add_marks {s : ℕ} (marks : Fin s → Vertex)
    (hmark : ∀ v, D.degree v = 2 → ∃ j, marks j = v) :
    (Fintype.card Vertex : ℤ) ≤ 2 * D.defect + s := by
  have hb := D.bivalentCount_le_of_support marks hmark
  have hv := D.vertex_le_two_defect_add_bivalent
  omega

end MarkedVertexDegreeData

namespace FiniteMultigraph

/-- The degree data is supplied by the actual incidence multigraph. -/
noncomputable def markedVertexDegreeData (G : FiniteMultigraph)
    (hmin : ∀ v, 2 ≤ G.degree v) : MarkedVertexDegreeData G.Vertex where
  degree := G.degree
  edgeCount := G.edgeCount
  minDegree := hmin
  handshaking := G.handshaking

@[simp] theorem markedVertexDegreeData_defect (G : FiniteMultigraph)
    (hmin : ∀ v, 2 ≤ G.degree v) :
    (G.markedVertexDegreeData hmin).defect = G.defect := rfl

end FiniteMultigraph
end GinibreProducts.Ribbon
