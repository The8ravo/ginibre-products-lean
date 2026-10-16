import GinibreProducts.Ribbon.PositiveTraceCodedPacketForests

/-!
# The exact cardinality of the actual positive trace packet

The unbounded subdivision plans are first reindexed by independently
coded edges. Their graded forest fibres are finite by the actual upper
turn bound. The resulting finite sums are exactly the canonical unsplit
graph count, with the original labelled marked-side factors.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
open scoped BigOperators

namespace GinibreProducts.Ribbon.PositiveTracePacket
noncomputable section
attribute [local instance] Classical.propDecidable

open ActualMapClass Limits.ActualModerateGraphSum Estimates Decorations

variable {E s V K : ℕ} [NeZero K] {q : Classes E s V} {n : Fin s → ℕ}

local notation "P" => presentation q
local notation "S" => (markedSideData q).incidence
local notation "C" => (markedSideData q).cornerOwner

local instance packetCountingPairFintype : Fintype (P).Pair := Fintype.ofFinite _
local instance packetCountingVertexFintype : Fintype (P).RotationOrbit := Fintype.ofFinite _
local instance packetCountingCornerFintype : Fintype (P).flagMap.Corner := Fintype.ofFinite _

/-- All infinite middle indices have been absorbed into finite graded edges. -/
def CountedPacketForests (q : Classes E s V) (n : Fin s → ℕ) :=
  Σ m : LiteralSideCounts (markedSideData q).d n,
    assembledForests (q := q) (n := n) (K := K) m

instance countedPacketForestsFinite (q : Classes E s V) (n : Fin s → ℕ) :
    Finite (CountedPacketForests (K := K) q n) := by
  unfold CountedPacketForests
  infer_instance

/-- This reindexing extracts the actual row grades before summing plans. -/
def packetAtEquivCountedForests (hs : 0 < s) (q : Classes E s V) (n : Fin s → ℕ) :
    PacketAt hs q K n ≃ CountedPacketForests (K := K) q n :=
  (packetAtEquivGradedPlans (K := K) hs q n).trans
    (Equiv.sigmaCongrRight (fun m =>
      planRowsEquivAssembled (q := q) (n := n) (K := K) hs m))

theorem finite_packetAt (hs : 0 < s) (q : Classes E s V) (n : Fin s → ℕ) :
    Finite (PacketAt hs q K n) :=
  Finite.of_equiv (CountedPacketForests (K := K) q n)
    (packetAtEquivCountedForests (K := K) hs q n).symm

theorem cast_natCard_assembledForests (hs : 0 < s)
    (m : LiteralSideCounts (markedSideData q).d n) :
    (Nat.card (assembledForests (q := q) (n := n) (K := K) m) : ℝ) =
      (∏ j : Fin s, (m.val ⟨j, none⟩ : ℝ)) *
        ∑ mode : (P).Pair → Bool, ∑ δ : MixedGraphDecoration P K mode,
          ∏ e : (P).Pair,
            bivariateCoeff (m.val ((S).sides (e, false))) (m.val ((S).sides (e, true)))
              (graphLiteralFullEdgeSeries P C δ.1 δ.2.1 e (mode e) (δ.2.2 e)) := by
  change (Nat.card (Σ mode : (P).Pair → Bool,
    Σ δ : MixedGraphDecoration P K mode, codedOuterForests m mode δ) : ℝ) = _
  rw [Nat.card_sigma, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mode _
  rw [Nat.card_sigma, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro δ _
  change (Nat.card (MarkSlots m × (∀ e : (P).Pair, codedEdgeForests m mode δ e)) : ℝ) = _
  rw [Nat.card_prod, Nat.cast_mul, natCard_markSlots, Nat.cast_prod]
  apply congrArg (fun z : ℝ => (∏ j : Fin s, (m.val ⟨j, none⟩ : ℝ)) * z)
  rw [Nat.card_pi, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro e _
  exact cast_natCard_codedEdgeForests (q := q) (n := n) hs m mode δ e

/-- The canonical literal count is derived from the actual finite packet. -/
theorem natCard_packetAt_eq_literalUnsplitGraphCount_of_class (hs : 0 < s) :
    letI : Fintype (presentation q).RotationOrbit := Fintype.ofFinite _
    letI : Fintype (presentation q).Pair := Fintype.ofFinite _
    letI : DecidableEq (presentation q).Pair := Classical.decEq _
    letI : Fintype (presentation q).flagMap.Corner := Fintype.ofFinite _
    (Nat.card (PacketAt hs q K n) : ℝ) =
      Limits.literalUnsplitGraphCount (presentation q) (markedSideData q).cornerOwner K
        (markedSideData q).d n (markedSideData q).incidence := by
  letI : Fintype (presentation q).RotationOrbit := Fintype.ofFinite _
  letI : Fintype (presentation q).Pair := Fintype.ofFinite _
  letI : DecidableEq (presentation q).Pair := Classical.decEq _
  letI : Fintype (presentation q).flagMap.Corner := Fintype.ofFinite _
  rw [Nat.card_congr (packetAtEquivCountedForests (K := K) hs q n)]
  change (Nat.card (Σ m : LiteralSideCounts (markedSideData q).d n,
    assembledForests (q := q) (n := n) (K := K) m) : ℝ) = _
  rw [Nat.card_sigma, Nat.cast_sum]
  unfold Limits.literalUnsplitGraphCount
  apply Finset.sum_congr
  · ext m
    simp only [Finset.mem_univ]
  · intro m _
    have hm := cast_natCard_assembledForests (q := q) (n := n) (K := K) hs m
    refine hm.trans ?_
    apply congrArg (fun z : ℝ => (∏ j : Fin s, (m.val ⟨j, none⟩ : ℝ)) * z)
    apply Finset.sum_congr
    · ext mode
      simp only [Finset.mem_univ]
    · intro mode _
      apply Finset.sum_congr
      · ext δ
        simp only [Finset.mem_univ]
      · intro δ _
        apply Finset.prod_congr
        · ext e
          simp only [Finset.mem_univ]
        · intro e _
          rfl

end

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The exact packet count on the actual moderate class index used by Main. -/
theorem natCard_packetAt_eq_literalUnsplitGraphCount {s h K : ℕ} [NeZero K] {n : Fin s → ℕ}
    (hs : 0 < s) (hK : 0 < K) (_hn : ∀ j, 0 < n j)
    (q : TracePositiveClassFibre.ClassIndex s h) :
    letI : Fintype (Limits.ActualModerateGraphSum.presentation q.2).RotationOrbit :=
      Fintype.ofFinite _
    letI : Fintype (Limits.ActualModerateGraphSum.presentation q.2).Pair := Fintype.ofFinite _
    letI : DecidableEq (Limits.ActualModerateGraphSum.presentation q.2).Pair := Classical.decEq _
    letI : Fintype (Limits.ActualModerateGraphSum.presentation q.2).flagMap.Corner :=
      Fintype.ofFinite _
    (Nat.card (PacketAt hs q.2 K n) : ℝ) =
      Limits.literalUnsplitGraphCount (Limits.ActualModerateGraphSum.presentation q.2)
        (Limits.ActualModerateGraphSum.markedSideData q.2).cornerOwner K
        (Limits.ActualModerateGraphSum.markedSideData q.2).d n
        (Limits.ActualModerateGraphSum.markedSideData q.2).incidence := by
  letI : NeZero K := ⟨hK.ne'⟩
  letI : Fintype (Limits.ActualModerateGraphSum.presentation q.2).RotationOrbit := Fintype.ofFinite _
  letI : Fintype (Limits.ActualModerateGraphSum.presentation q.2).Pair := Fintype.ofFinite _
  letI : DecidableEq (Limits.ActualModerateGraphSum.presentation q.2).Pair := Classical.decEq _
  letI : Fintype (Limits.ActualModerateGraphSum.presentation q.2).flagMap.Corner := Fintype.ofFinite _
  exact natCard_packetAt_eq_literalUnsplitGraphCount_of_class
    (K := K) (q := q.2) (n := n) hs

end
end GinibreProducts.Ribbon.PositiveTracePacket
