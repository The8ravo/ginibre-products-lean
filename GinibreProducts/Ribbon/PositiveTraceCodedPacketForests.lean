import GinibreProducts.Ribbon.PositiveTracePlanRows
import GinibreProducts.Ribbon.PositiveTracePlanDefaults
import GinibreProducts.Ribbon.PositiveTraceCodedEdgeForests
import GinibreProducts.Ribbon.PositiveTraceFiniteReindex

/-!
# Finite graded forest carriers for the actual positive packet

The actual owner rows are reindexed by the independent literal edge codes.
Their unbounded middle choices are collected inside each graded edge fibre.
The full edge counts prove that this constrained carrier is finite.
-/

set_option autoImplicit false
set_option quotPrecheck false
open scoped BigOperators

namespace GinibreProducts.Ribbon.PositiveTracePacket
noncomputable section
attribute [local instance] Classical.propDecidable

open ActualMapClass Limits.ActualModerateGraphSum Estimates
open Decorations CornerFactors OpenChainBlocks PositiveTracePlanCoding
open PositiveTraceCodedEdgeForests PositiveTraceFiniteReindex

variable {E s V K : ℕ} [NeZero K] {q : Classes E s V} {n : Fin s → ℕ}

local notation "P" => presentation q
local notation "S" => (markedSideData q).incidence
local notation "C" => (markedSideData q).cornerOwner

local instance codedPacketPairFintype : Fintype (P).Pair := Fintype.ofFinite _
local instance codedPacketVertexFintype : Fintype (P).RotationOrbit := Fintype.ofFinite _
local instance codedPacketCornerFintype : Fintype (P).flagMap.Corner := Fintype.ofFinite _

def codedRetained {mode : (P).Pair → Bool} (δ : MixedGraphDecoration P K mode)
    (e : (P).Pair) (side : Bool) : LiteralRetainedCorner K :=
  graphLiteralCorner P δ.1 δ.2.1 ((C) (e, side))

omit [NeZero K] in
/-- Every finite outer decoration is realized by an actual plan, so its
retained corners inherit admissibility from the colored ribbon itself. -/
theorem codedRetained_admissible (hs : 0 < s) {mode : (P).Pair → Bool}
    (δ : MixedGraphDecoration P K mode) (e : (P).Pair) (side : Bool) :
    Admissible K (codedRetained δ e side).corner := by
  let D := planFromDecoration P K mode δ
  have h := PositiveTracePlanCorners.retained_corner_admissible hs D (e, side)
  have he : (graphLiteralCorner P D.colors D.outwardSign ((C) (e, side))).corner =
      (codedRetained δ e side).corner :=
    congrArg₂ (fun colors sign => (graphLiteralCorner P colors sign ((C) (e, side))).corner)
      (planFromDecoration_colors P K mode δ) (planFromDecoration_sign P K mode δ)
  exact he ▸ h

abbrev codedMiddleFibre (m : LiteralSideCounts (markedSideData q).d n)
    (mode : (P).Pair → Bool) (δ : MixedGraphDecoration P K mode) (e : (P).Pair)
    (middle : MiddleChoice (mixedGraphEndpointColor P δ.1 e false)
      (mixedGraphEndpointColor P δ.1 e true)
      (δ.2.1 ((P).pairEndpoint e false)) (δ.2.1 ((P).pairEndpoint e true))
      (mode e) (δ.2.2 e)) :=
  fixedEdgeForests (mixedGraphEndpointColor P δ.1 e false)
    (mixedGraphEndpointColor P δ.1 e true)
    (δ.2.1 ((P).pairEndpoint e false)) (δ.2.1 ((P).pairEndpoint e true))
    (mode e) (δ.2.2 e) middle (codedRetained δ e)
    (m.val ((S).sides (e, false))) (m.val ((S).sides (e, true)))

abbrev codedRowForests (m : LiteralSideCounts (markedSideData q).d n) (d : CodedData P K) :=
  MarkSlots m × (∀ e : (P).Pair, codedMiddleFibre m d.1 d.2.1 e (d.2.2 e))

abbrev codedEdgeForests (m : LiteralSideCounts (markedSideData q).d n)
    (mode : (P).Pair → Bool) (δ : MixedGraphDecoration P K mode) (e : (P).Pair) :=
  fullEdgeForests (mixedGraphEndpointColor P δ.1 e false)
    (mixedGraphEndpointColor P δ.1 e true)
    (δ.2.1 ((P).pairEndpoint e false)) (δ.2.1 ((P).pairEndpoint e true))
    (mode e) (δ.2.2 e) (codedRetained δ e)
    (m.val ((S).sides (e, false))) (m.val ((S).sides (e, true)))

abbrev codedOuterForests (m : LiteralSideCounts (markedSideData q).d n)
    (mode : (P).Pair → Bool) (δ : MixedGraphDecoration P K mode) :=
  MarkSlots m × (∀ e : (P).Pair, codedEdgeForests m mode δ e)

def assembledForests (m : LiteralSideCounts (markedSideData q).d n) :=
  Σ mode : (P).Pair → Bool, Σ δ : MixedGraphDecoration P K mode, codedOuterForests m mode δ

instance codedRowForestsFinite (m : LiteralSideCounts (markedSideData q).d n)
    (d : CodedData P K) : Finite (codedRowForests m d) := by
  unfold codedRowForests codedMiddleFibre fixedEdgeForests MarkSlots
  infer_instance

instance codedOuterForestsFinite (m : LiteralSideCounts (markedSideData q).d n)
    (mode : (P).Pair → Bool) (δ : MixedGraphDecoration P K mode) :
    Finite (codedOuterForests m mode δ) := by
  unfold codedOuterForests codedEdgeForests MarkSlots
  infer_instance

instance assembledForestsFinite (m : LiteralSideCounts (markedSideData q).d n) :
    Finite (assembledForests (K := K) m) := by
  unfold assembledForests
  infer_instance

/-- This is equality of the complete two ordered side lists, including
their separately assigned original retained corner occurrences. -/
theorem planEdgeForests_eq_codedMiddleFibre (D : EdgeSubdivisionColors.Plan P K)
    (m : LiteralSideCounts (markedSideData q).d n) (e : (P).Pair) :
    planEdgeForests D m e =
      codedMiddleFibre m (planCodingEquiv P K D).1 (planCodingEquiv P K D).2.1 e
        ((planCodingEquiv P K D).2.2 e) := by
  let d := planCodingEquiv P K D
  have h0 : codedSideCorners P C K d e false = planSideCorners D (e, false) :=
    codedSideCorners_encode P C K D (e, false)
  have h1 : codedSideCorners P C K d e true = planSideCorners D (e, true) :=
    codedSideCorners_encode P C K D (e, true)
  change Decorations.LiteralOpenChainCounting.ActualTwoSideForests K
      (planSideCorners D (e, false)) (planSideCorners D (e, true))
      (fun _ => 0) (fun _ => 0)
      (m.val ((S).sides (e, false))) (m.val ((S).sides (e, true))) =
    Decorations.LiteralOpenChainCounting.ActualTwoSideForests K
      (codedSideCorners P C K d e false) (codedSideCorners P C K d e true)
      (fun _ => 0) (fun _ => 0)
      (m.val ((S).sides (e, false))) (m.val ((S).sides (e, true)))
  exact (congrArg₂ (fun cs0 cs1 : List Corner =>
    Decorations.LiteralOpenChainCounting.ActualTwoSideForests K cs0 cs1
      (fun _ => 0) (fun _ => 0)
      (m.val ((S).sides (e, false))) (m.val ((S).sides (e, true)))) h0 h1).symm

def planRowsEquivCodedRowForests (hs : 0 < s) (D : EdgeSubdivisionColors.Plan P K)
    (m : LiteralSideCounts (markedSideData q).d n) :
    PlanRows hs D m ≃ codedRowForests m (planCodingEquiv P K D) :=
  (planRowsEquivMarksEdges hs D m).trans
    (Equiv.prodCongr (Equiv.refl (MarkSlots m))
      (Equiv.piCongrRight (fun e => Equiv.cast (planEdgeForests_eq_codedMiddleFibre D m e))))

private def unnestCodedRows (m : LiteralSideCounts (markedSideData q).d n) :
    (Σ d : CodedData P K, codedRowForests m d) ≃
      (Σ mode : (P).Pair → Bool, Σ δ : MixedGraphDecoration P K mode,
        Σ middle : MiddleChoices P K mode δ, codedRowForests m ⟨mode, δ, middle⟩) where
  toFun x := ⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1, x.2.2.1⟩, x.2.2.2⟩
  left_inv := by rintro ⟨⟨mode, δ, middle⟩, rows⟩; rfl
  right_inv := by rintro ⟨mode, δ, middle, rows⟩; rfl

/-- Unrestricted middles are collected inside the independent graded edges. -/
def codedRowsEquivAssembled (m : LiteralSideCounts (markedSideData q).d n) :
    (Σ d : CodedData P K, codedRowForests m d) ≃ assembledForests (K := K) m :=
  (unnestCodedRows m).trans
    (Equiv.sigmaCongrRight (fun mode => Equiv.sigmaCongrRight (fun δ =>
      sigmaMarksPiEquiv
        (fun e : (P).Pair => MiddleChoice (mixedGraphEndpointColor P δ.1 e false)
          (mixedGraphEndpointColor P δ.1 e true)
          (δ.2.1 ((P).pairEndpoint e false)) (δ.2.1 ((P).pairEndpoint e true))
          (mode e) (δ.2.2 e))
        (fun e middle => codedMiddleFibre m mode δ e middle) (MarkSlots m))))

def planRowsEquivAssembled (hs : 0 < s) (m : LiteralSideCounts (markedSideData q).d n) :
    (Σ D : EdgeSubdivisionColors.Plan P K, PlanRows hs D m) ≃ assembledForests (K := K) m :=
  (Equiv.sigmaCongr (planCodingEquiv P K) (fun D => planRowsEquivCodedRowForests hs D m)).trans
    (codedRowsEquivAssembled (K := K) m)

theorem finite_sigmaPlanRows (hs : 0 < s) (m : LiteralSideCounts (markedSideData q).d n) :
    Finite (Σ D : EdgeSubdivisionColors.Plan P K, PlanRows hs D m) :=
  Finite.of_equiv (assembledForests (K := K) m) (planRowsEquivAssembled (K := K) hs m).symm

omit [NeZero K] in
private theorem edgeDataSeries_eq_graph (colors : (P).RotationOrbit → Fin (K + 1))
    (sign : Fin (2 * E) → Bool) (e : (P).Pair) (mode : Bool)
    (data : MixedEdgeData K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign ((P).pairEndpoint e false)) (sign ((P).pairEndpoint e true)) mode) :
    edgeDataSeries (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign ((P).pairEndpoint e false)) (sign ((P).pairEndpoint e true)) mode data
      (fun side => graphLiteralCorner P colors sign ((C) (e, side))) =
      graphLiteralFullEdgeSeries P C colors sign e mode data := by
  cases mode <;> rfl

theorem cast_natCard_codedEdgeForests (hs : 0 < s)
    (m : LiteralSideCounts (markedSideData q).d n) (mode : (P).Pair → Bool)
    (δ : MixedGraphDecoration P K mode) (e : (P).Pair) :
    (Nat.card (codedEdgeForests m mode δ e) : ℝ) =
      bivariateCoeff (m.val ((S).sides (e, false))) (m.val ((S).sides (e, true)))
        (graphLiteralFullEdgeSeries P C δ.1 δ.2.1 e (mode e) (δ.2.2 e)) := by
  rw [show codedEdgeForests m mode δ e =
      fullEdgeForests (mixedGraphEndpointColor P δ.1 e false)
        (mixedGraphEndpointColor P δ.1 e true)
        (δ.2.1 ((P).pairEndpoint e false)) (δ.2.1 ((P).pairEndpoint e true))
        (mode e) (δ.2.2 e) (codedRetained δ e)
        (m.val ((S).sides (e, false))) (m.val ((S).sides (e, true))) from rfl]
  rw [cast_natCard_fullEdgeForests _ _ _ _ _ _ _
    (codedRetained_admissible hs δ e false) (codedRetained_admissible hs δ e true)]
  exact congrArg (bivariateCoeff (m.val ((S).sides (e, false)))
    (m.val ((S).sides (e, true)))) (edgeDataSeries_eq_graph δ.1 δ.2.1 e (mode e) (δ.2.2 e))

end
end GinibreProducts.Ribbon.PositiveTracePacket
