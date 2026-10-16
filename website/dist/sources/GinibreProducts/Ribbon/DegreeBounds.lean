import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

/-! Arithmetic consequences of the handshaking identity for a finite set of
vertices with minimum degree three. No construction of a ribbon graph or its
reduction is asserted in this module. Degrees count incidences, so this interface
allows loops to contribute twice. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon

/-- Finite degree data satisfying the hypotheses used for a reduced graph. -/
structure ReducedDegreeData (Vertex : Type*) [Fintype Vertex] where
  degree : Vertex → ℕ
  edgeCount : ℕ
  minDegree : ∀ v, 3 ≤ degree v
  handshaking : ∑ v, degree v = 2 * edgeCount

namespace ReducedDegreeData

variable {Vertex : Type*} [Fintype Vertex] (D : ReducedDegreeData Vertex)

/-- The excess of edges over vertices, in integers. -/
def defect : ℤ := (D.edgeCount : ℤ) - (Fintype.card Vertex : ℤ)

/-- Handshaking after casting the natural degrees to integers. -/
theorem handshaking_int : ∑ v, (D.degree v : ℤ) = 2 * (D.edgeCount : ℤ) := by
  exact_mod_cast D.handshaking

/-- The sum of degrees minus two equals twice the defect. -/
theorem sum_degree_sub_two :
    (∑ v, ((D.degree v : ℤ) - 2)) = 2 * D.defect := by
  rw [Finset.sum_sub_distrib, D.handshaking_int]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold defect
  ring

/-- Minimum degree three gives the vertex bound `V ≤ 2h`. -/
theorem vertex_le_two_defect : (Fintype.card Vertex : ℤ) ≤ 2 * D.defect := by
  have hsum : (∑ _ : Vertex, (1 : ℤ)) ≤ ∑ v, ((D.degree v : ℤ) - 2) := by
    apply Finset.sum_le_sum
    intro v _
    have hd : (3 : ℤ) ≤ (D.degree v : ℤ) := by exact_mod_cast D.minDegree v
    omega
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, D.sum_degree_sub_two] using hsum

/-- Minimum degree three gives the edge bound `E ≤ 3h`. -/
theorem edge_le_three_defect : (D.edgeCount : ℤ) ≤ 3 * D.defect := by
  have hv := D.vertex_le_two_defect
  unfold defect at *
  omega

/-- The cubic-degree deficit equals the sum of excess degrees. -/
theorem three_defect_sub_edge_eq_sum :
    3 * D.defect - (D.edgeCount : ℤ) = ∑ v, ((D.degree v : ℤ) - 3) := by
  rw [Finset.sum_sub_distrib, D.handshaking_int]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold defect
  ring

/-- The cubic-degree deficit is nonnegative. -/
theorem three_defect_sub_edge_nonneg : 0 ≤ 3 * D.defect - (D.edgeCount : ℤ) := by
  have he := D.edge_le_three_defect
  omega

/-- A nonempty vertex set implies `h > 0`. -/
theorem defect_pos [Nonempty Vertex] : 0 < D.defect := by
  have hv := D.vertex_le_two_defect
  have hc : 0 < (Fintype.card Vertex : ℤ) := by
    exact_mod_cast Fintype.card_pos
  omega

/-- A nonempty vertex set implies the lower edge bound `h + 1 ≤ E`. -/
theorem defect_add_one_le_edge [Nonempty Vertex] : D.defect + 1 ≤ (D.edgeCount : ℤ) := by
  have hc : 0 < (Fintype.card Vertex : ℤ) := by
    exact_mod_cast Fintype.card_pos
  unfold defect
  omega

/-- Equality in the edge bound holds exactly when all degrees are three. -/
theorem edge_eq_three_defect_iff :
    (D.edgeCount : ℤ) = 3 * D.defect ↔ ∀ v, D.degree v = 3 := by
  constructor
  · intro he
    have hsum : ∑ v, ((D.degree v : ℤ) - 3) = 0 := by
      rw [← D.three_defect_sub_edge_eq_sum, ← he]
      omega
    have hnonneg : ∀ v ∈ (Finset.univ : Finset Vertex),
        0 ≤ (D.degree v : ℤ) - 3 := by
      intro v _
      have hd : (3 : ℤ) ≤ (D.degree v : ℤ) := by exact_mod_cast D.minDegree v
      omega
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
    intro v
    have hv := hz v (Finset.mem_univ v)
    have hcast : (D.degree v : ℤ) = 3 := by omega
    exact_mod_cast hcast
  · intro hd
    have hsum : ∑ v, ((D.degree v : ℤ) - 3) = 0 := by simp [hd]
    rw [← D.three_defect_sub_edge_eq_sum] at hsum
    omega

/-- In the trivalent case, `V = 2h`. -/
theorem vertex_eq_two_defect_of_trivalent (hd : ∀ v, D.degree v = 3) :
    (Fintype.card Vertex : ℤ) = 2 * D.defect := by
  have he := D.edge_eq_three_defect_iff.mpr hd
  unfold defect at *
  omega

end ReducedDegreeData
end GinibreProducts.Ribbon
