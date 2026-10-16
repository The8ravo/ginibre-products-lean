import GinibreProducts.Ribbon.EdgeSubdivisionLevels

/-! # Original raw endpoint signs of the independently colored paths -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.EdgeSubdivisionColors.Plan
noncomputable section

open ColorChain SignedPairing

variable {Dart : Type} [Fintype Dart] {P : VertexPresentation.Data Dart} {K : ℕ}
  (D : EdgeSubdivisionColors.Plan P K) (O : FaceOrientation P.flagMap)
  (S : RawEndpointColoring P.flagMap)

theorem endpointEmbedding_corner (f : P.Flag) :
    D.endpointEmbedding O S (P.flagMap.r1 f) =
      (D.subdivision O S).map.r1 (D.endpointEmbedding O S f) := by
  change edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O)
      ((O.literalStartPairingFlagIso S).equiv (P.flagMap.r1 f)) = _
  rw [(O.literalStartPairingFlagIso S).map1]
  exact (O.startPairing S).edgeSubdivisionFlagEmbedding_corner (D.sideLength O)
    (D.pairLength O S) (D.sidePositive O) O.boundaryStep (D.sigma O) _

theorem endpointEmbedding_strip (f : P.Flag) :
    D.endpointEmbedding O S (P.flagMap.r2 f) =
      (D.subdivision O S).map.r2 (D.endpointEmbedding O S f) := by
  change edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O)
      ((O.literalStartPairingFlagIso S).equiv (P.flagMap.r2 f)) = _
  rw [(O.literalStartPairingFlagIso S).map2]
  exact (O.startPairing S).edgeSubdivisionFlagEmbedding_strip (D.sideLength O)
    (D.pairLength O S) (D.sidePositive O) (D.sigma O) (D.sigmaSigns O S) _

theorem outwardNeighborLevel (f : P.Flag) :
    ((D.levelData O S).level
      (Quotient.mk (D.subdivision O S).map.vertexSetoid
        ((D.subdivision O S).map.r0 (D.endpointEmbedding O S f)))).val =
      D.dartHeight f.1 1 := by
  let e := O.literalStartPairingFlagIso S
  obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.symm.surjective f
  cases b with
  | false =>
      change ((D.levelData O S).level (Quotient.mk _
        ((D.subdivision O S).map.r0
          (edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O)
            (e.equiv (e.equiv.symm (a, false))))))).val = _
      rw [e.equiv.apply_symm_apply, O.literalStartPairingFlagIso_symm_start]
      rfl
  | true =>
      change ((D.levelData O S).level (Quotient.mk _
        ((D.subdivision O S).map.r0
          (edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O)
            (e.equiv (e.equiv.symm (a, true))))))).val = _
      rw [e.equiv.apply_symm_apply, O.literalStartPairingFlagIso_symm_end]
      change D.dartHeight a.val.1 (D.sideLength O a - 1) =
        D.dartHeight (P.partner a.val.1) 1
      have hpos : 0 < D.dartLength a.val.1 := D.sidePositive O a
      exact (D.dartHeight_partner a.val.1 1 (Nat.succ_le_of_lt hpos)).symm

def outwardSign (d : Dart) : Bool := decide (D.dartHeight d 1 < D.dartHeight d 0)

theorem raw_eq_outwardSign (f : P.Flag) :
    (D.levelData O S).rawColoring.raw (D.endpointEmbedding O S f) = D.outwardSign f.1 := by
  rw [(D.levelData O S).raw_eq_level, D.outwardNeighborLevel O S,
    D.levelData_endpoint O S]
  unfold outwardSign
  rw [D.dartHeight_zero]

omit [Fintype Dart] in
theorem outward_first (e : P.Pair) :
    D.outwardSign (P.pairEndpoint e false) =
      decide ((D.word e).val.extend 1 < (D.word e).val.extend 0) := by
  unfold outwardSign dartHeight
  rw [D.endpointBit_pairEndpoint]
  simp only [Bool.false_eq_true, if_false]
  rw [P.pairOfDart_pairEndpoint]
  rfl

omit [Fintype Dart] in
theorem outward_last (e : P.Pair) :
    D.outwardSign (P.pairEndpoint e true) =
      decide ((D.word e).val.extend (D.length e - 1) <
        (D.word e).val.extend (D.length e)) := by
  unfold outwardSign dartHeight
  rw [D.endpointBit_pairEndpoint]
  simp only [if_true, dartLength, Nat.sub_zero]
  rw [P.pairOfDart_pairEndpoint]
  rfl

theorem raw_first (e : P.Pair) (b : Bool) :
    (D.levelData O S).rawColoring.raw (D.endpointEmbedding O S (P.pairEndpoint e false, b)) =
      decide ((D.word e).val.extend 1 < (D.word e).val.extend 0) := by
  rw [D.raw_eq_outwardSign O S, D.outward_first]

theorem raw_last (e : P.Pair) (b : Bool) :
    (D.levelData O S).rawColoring.raw (D.endpointEmbedding O S (P.pairEndpoint e true, b)) =
      decide ((D.word e).val.extend (D.length e - 1) <
        (D.word e).val.extend (D.length e)) := by
  rw [D.raw_eq_outwardSign O S, D.outward_last]

end
end GinibreProducts.Ribbon.EdgeSubdivisionColors.Plan
