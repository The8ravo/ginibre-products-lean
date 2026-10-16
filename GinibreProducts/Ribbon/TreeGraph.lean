import GinibreProducts.Ribbon.Core

/-! Degree facts for the tree sector of finite incidence multigraphs. The
integer condition `defect = -1` is the exact edge--vertex balance. Connectivity
then supplies the positive degrees needed to produce a leaf. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.FiniteMultigraph

variable (G : FiniteMultigraph)

/-- The tree balance, expressed without truncated subtraction. -/
theorem vertexCard_eq_edgeCount_add_one_of_defect_eq_neg_one
    (hdefect : G.defect = -1) :
    Fintype.card G.Vertex = G.edgeCount + 1 := by
  unfold defect at hdefect
  omega

/-- A vertex connected to a different vertex has an incident dart. -/
theorem degree_pos_of_connected_of_ne (hconn : G.Connected)
    {v w : G.Vertex} (hne : v ≠ w) : 0 < G.degree v := by
  have hpath := hconn.2 v w
  change Relation.ReflTransGen G.Adjacent v w at hpath
  rcases Relation.ReflTransGen.cases_head hpath with heq | ⟨z, hvz, _⟩
  · exact False.elim (hne heq)
  · rcases hvz with ⟨d, hd, _⟩
    unfold degree
    exact Finset.card_pos.mpr
      ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩

/-- A connected graph with at least two vertices has no isolated vertices. -/
theorem degree_pos_of_connected_of_one_lt_vertexCard
    (hconn : G.Connected) (hcard : 1 < Fintype.card G.Vertex)
    (v : G.Vertex) : 0 < G.degree v := by
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card hcard v
  exact G.degree_pos_of_connected_of_ne hconn hw.symm

/-- A nontrivial connected tree has a leaf. The positive-edge hypothesis
excludes the connected graph consisting of one isolated vertex. -/
theorem exists_degree_one_of_connected_of_defect_eq_neg_one
    (hconn : G.Connected) (hdefect : G.defect = -1)
    (hedge : 0 < G.edgeCount) : ∃ v : G.Vertex, G.degree v = 1 := by
  have hcard := G.vertexCard_eq_edgeCount_add_one_of_defect_eq_neg_one hdefect
  have hcardgt : 1 < Fintype.card G.Vertex := by omega
  by_contra hleaf
  have hmin : ∀ v : G.Vertex, 2 ≤ G.degree v := by
    intro v
    have hpos := G.degree_pos_of_connected_of_one_lt_vertexCard hconn hcardgt v
    have hne : G.degree v ≠ 1 := fun hv => hleaf ⟨v, hv⟩
    omega
  have hsum : (∑ _ : G.Vertex, (2 : ℕ)) ≤ ∑ v, G.degree v := by
    exact Finset.sum_le_sum (fun v _ => hmin v)
  have hsumConst : (∑ _ : G.Vertex, (2 : ℕ)) =
      2 * Fintype.card G.Vertex := by
    simp [Nat.mul_comm]
  rw [hsumConst, G.handshaking] at hsum
  omega

/-- The tree balance with at least two edges forces a vertex of degree at
least two, even without a connectivity hypothesis. -/
theorem exists_degree_ge_two_of_defect_eq_neg_one
    (hdefect : G.defect = -1) (hedge : 2 ≤ G.edgeCount) :
    ∃ v : G.Vertex, 2 ≤ G.degree v := by
  have hcard := G.vertexCard_eq_edgeCount_add_one_of_defect_eq_neg_one hdefect
  by_contra hhigh
  have hmax : ∀ v : G.Vertex, G.degree v ≤ 1 := by
    intro v
    have hn : ¬ 2 ≤ G.degree v := fun hv => hhigh ⟨v, hv⟩
    omega
  have hsum : (∑ v, G.degree v) ≤ ∑ _ : G.Vertex, (1 : ℕ) := by
    exact Finset.sum_le_sum (fun v _ => hmax v)
  have hsumConst : (∑ _ : G.Vertex, (1 : ℕ)) = Fintype.card G.Vertex := by
    simp
  rw [G.handshaking, hsumConst] at hsum
  omega

/-- A connected tree with at least two edges has a nonleaf vertex. -/
theorem exists_degree_ge_two_of_connected_of_defect_eq_neg_one
    (_hconn : G.Connected) (hdefect : G.defect = -1)
    (hedge : 2 ≤ G.edgeCount) : ∃ v : G.Vertex, 2 ≤ G.degree v :=
  G.exists_degree_ge_two_of_defect_eq_neg_one hdefect hedge

/-- A one-edge graph with tree balance has exactly two vertices. -/
theorem vertexCard_eq_two_of_edgeCount_eq_one_of_defect_eq_neg_one
    (hedge : G.edgeCount = 1) (hdefect : G.defect = -1) :
    Fintype.card G.Vertex = 2 := by
  have hcard := G.vertexCard_eq_edgeCount_add_one_of_defect_eq_neg_one hdefect
  omega

/-- Both vertices of a connected one-edge tree have degree one. -/
theorem degree_eq_one_of_connected_of_edgeCount_eq_one_of_defect_eq_neg_one
    (hconn : G.Connected) (hedge : G.edgeCount = 1)
    (hdefect : G.defect = -1) (v : G.Vertex) : G.degree v = 1 := by
  have hcard :=
    G.vertexCard_eq_two_of_edgeCount_eq_one_of_defect_eq_neg_one hedge hdefect
  have hmin : ∀ w ∈ (Finset.univ : Finset G.Vertex), (1 : ℕ) ≤ G.degree w := by
    intro w _
    have hpos := G.degree_pos_of_connected_of_one_lt_vertexCard hconn
      (by omega) w
    omega
  have hsum : (∑ _ : G.Vertex, (1 : ℕ)) = ∑ w, G.degree w := by
    rw [G.handshaking]
    simp [hcard, hedge]
  exact ((Finset.sum_eq_sum_iff_of_le hmin).mp hsum v (Finset.mem_univ v)).symm

end GinibreProducts.Ribbon.FiniteMultigraph
