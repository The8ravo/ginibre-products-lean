import GinibreProducts.Ribbon.BivalentMarkedMaps
import GinibreProducts.Ribbon.AnnulusEndpointCharts
import GinibreProducts.Ribbon.FlagSuppression

set_option autoImplicit false
set_option quotPrecheck false

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section

open ActualMapClass

variable (q : RetainedMapIndex 2 0)
local notation "P" => presentation q
local notation "M" => (presentation q).flagMap

local instance loopChartHalfedgeFintype : Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

/-- A one-edge annulus has two darts and one side of each face label. -/
def loopEndpointChartOf_edge_eq_one (hE : q.1.val = 1) : LoopEndpointChart q := by
  classical
  letI : Fintype (P).Pair := Fintype.ofFinite _
  let edges : (P).Pair ≃ PUnit := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, presentation_pair_natCard q, hE]
    simp)
  let darts : (representative q).map.Halfedge ≃ Bool := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, (representative q).halfedgeCount, hE]
    decide)
  let sides (e : (P).Pair) : Bool ≃ Bool := Equiv.ofBijective
    (fun b => finTwoEquiv (endpointSideLabel q (e, b))) (by
      apply (Fintype.bijective_iff_surjective_and_card _).mpr
      refine ⟨?_, rfl⟩
      intro b
      let p := diagramMark q (finTwoEquiv.symm b)
      refine ⟨p.2, ?_⟩
      have hp : (e, p.2) = p := Prod.ext (edges.injective (Subsingleton.elim _ _)) rfl
      change finTwoEquiv (endpointSideLabel q (e, p.2)) = b
      rw [hp]
      simp [p])
  have hdegree (v : (M).toMultigraph.Vertex) : (M).toMultigraph.degree v = 2 := by
    have hd := (representative q).bivalent_degree
      ((presentationChart q).vertexEquiv.symm v)
    simpa only [(presentationChart q).degree_eq, Equiv.apply_symm_apply] using hd
  refine ⟨edges, darts, sides, ?_, ?_, ?_, ?_⟩
  · intro d
    apply Bool.eq_not_of_ne
    intro he
    exact (M).r1_ne_r2_of_degree_two (d, true) (hdegree _)
      (Prod.ext (darts.injective he) rfl)
  · intro p
    exact (finTwoEquiv.symm_apply_apply (endpointSideLabel q p)).symm
  · intro e
    apply Bool.eq_not_of_ne
    intro he
    have hd : (P).pairEndpointEquiv (e, true) = (P).pairEndpointEquiv (e, false) := by
      simpa only [(P).pairEndpointEquiv_apply] using darts.injective he
    exact (by decide : true ≠ false) (congrArg Prod.snd ((P).pairEndpointEquiv.injective hd))
  · intro p
    let a := (pairSideRows q p).val
    apply Bool.eq_not_of_ne
    intro he
    apply (M).r1_ne_r2_of_degree_two a (hdegree _)
    exact Prod.ext (darts.injective he) (by obtain ⟨d, b⟩ := a; cases b <;> rfl)

end
end GinibreProducts.Ribbon.RetainedTracePacket
