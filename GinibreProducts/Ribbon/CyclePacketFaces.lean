import GinibreProducts.Ribbon.CycleRootedPackets

/-! Exact labelled owners and actual top-occurrence counts of cycle packets. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.CyclePacketFaces
noncomputable section
attribute [local instance] Classical.propDecidable

open CycleColoredContours CycleTraceDecoding SignedPairing

variable {K N : ℕ} [NeZero K]

theorem cycleFaceEquivBool_coordinate (hN : 0 < N) (i : Fin N) (c : Bool) :
    CycleClosure.cycleFaceEquivBool hN
      (Quotient.mk _ (i, false, c)) = c := by
  let M := CycleClosure.cycleMap hN false
  let e := M.degreeTwoCycleFlagEquiv (CycleClosure.cycleMap_degree_two hN false)
    (CycleClosure.cycleMap_connected hN false) (CycleClosure.cycleRoot hN)
  let j : Fin (Fintype.card M.toMultigraph.Vertex) :=
    ⟨i.val, by rw [CycleClosure.cycleMap_vertex_card]; exact i.isLt⟩
  have he : e (j, false, c) = (i, false, c) := by
    change M.degreeTwoVertexSquare
      (((M.r1 * M.r0) ^ i.val) (CycleClosure.cycleRoot hN)) (false, c) = _
    dsimp only [M, CycleClosure.cycleRoot]
    rw [CycleClosure.cycleMap_forward_power hN false false i.val i.isLt]
    cases c <;> rfl
  change (e.symm (i, false, c)).2.2 = c
  rw [← he, e.symm_apply_apply]

omit [NeZero K] in
/-- The two labelled faces are exactly the original strip-side bit. -/
theorem faceLabel_false_startEquiv (W : HeightWord K N) (a : CycleColoredContours.Coordinate N) :
    faceLabel W false (W.startEquiv false a) = finTwoEquiv.symm a.2 := by
  change finTwoEquiv.symm
    (CycleClosure.cycleFaceEquivBool W.length_pos
      (Quotient.mk _ (a.1, a.2 && false, a.2))) = _
  simp only [Bool.and_false, cycleFaceEquivBool_coordinate]

omit [NeZero K] in
theorem faceLabel_true_startEquiv (W : HeightWord K N) (a : CycleColoredContours.Coordinate N) :
    faceLabel W true (W.startEquiv true a) = (0 : Fin 1) := by
  apply Fin.ext
  have h := (faceLabel W true (W.startEquiv true a)).isLt
  change (faceLabel W true (W.startEquiv true a)).val < 1 at h
  exact Nat.lt_one_iff.mp h

/-- The count does not depend on the chosen mark or on the contour matching. -/
def boundaryPowers (W : HeightWord K N) (τ : Bool) (sizes : CycleColoredContours.Coordinate N → ℕ)
    (j : Fin (faceCount τ)) : ℕ :=
  Nat.card (OwnedBoundaryMark (W.length τ sizes) (W.phase τ) (faceLabel W τ) j)

def packetTopEquivMark {W : HeightWord K N} {τ : Bool}
    (P : Packet W τ) (j : Fin (faceCount τ)) :
    {x : P.data.Face j // P.data.facePhase j x = (K : ZMod (2 * K))} ≃
      OwnedBoundaryMark (W.length τ P.sizes) (W.phase τ) (faceLabel W τ) j where
  toFun x := ⟨x.val.val, x.val.property, x.property⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

theorem packet_powers_eq_boundaryPowers {W : HeightWord K N} {τ : Bool}
    (P : Packet W τ) (j : Fin (faceCount τ)) :
    P.powers j = boundaryPowers W τ P.sizes j :=
  Nat.card_congr (packetTopEquivMark P j)

omit [NeZero K] in
/-- All labelled choices are independent actual top occurrences. -/
theorem natCard_marks (W : HeightWord K N) (τ : Bool) (sizes : CycleColoredContours.Coordinate N → ℕ) :
    Nat.card (Marks W τ sizes) = ∏ j, boundaryPowers W τ sizes j := by
  exact Nat.card_pi

end
end GinibreProducts.Ribbon.CyclePacketFaces
