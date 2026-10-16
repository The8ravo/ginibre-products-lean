import GinibreProducts.Ribbon.PositiveTracePacketGraded
import GinibreProducts.Ribbon.PositiveTracePlanCorners
import GinibreProducts.Decorations.LiteralOpenChainCounting
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Actual fixed-plan rows and marked edge forests

The side list contains every original internal word corner and the
retained corner assigned by the marked map.  Its actual contour count
is the same coefficient as the proved owner-fibre row product.  The
finite row/edge equivalence follows from this derived count identity.
-/

set_option autoImplicit false
set_option quotPrecheck false
open scoped BigOperators

namespace GinibreProducts.Ribbon.PositiveTracePacket
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] SuppressedForestGrading.startFintype

open ActualMapClass Limits.ActualModerateGraphSum Estimates
open ColorChain CornerFactors OpenChainCornerLists OwnedCornerSeries
open Decorations Decorations.LiteralOpenChainCounting PowerSeries Series.TreeContour

variable {E s V K : ℕ} [NeZero K] {q : Classes E s V} {n : Fin s → ℕ}

local notation "P" => presentation q
local notation "S" => (markedSideData q).incidence

local instance planRowsPairFintype : Fintype (P).Pair := Fintype.ofFinite _

local instance planRowsSideDecidableEq (d : Fin s → ℕ) : DecidableEq (FaceSide d) :=
  Classical.decEq _

/-- Internal corners keep their actual word positions, followed by the
one retained corner belonging to this exact marked graph side. -/
def planSideCorners (D : EdgeSubdivisionColors.Plan P K) (p : (P).Pair × Bool) : List Corner :=
  actualCorners (D.word p.1).val ++
    [(graphLiteralCorner P D.colors D.outwardSign ((markedSideData q).cornerOwner p)).corner]

omit [NeZero K] in
theorem planSideCorners_admissible (hs : 0 < s)
    (D : EdgeSubdivisionColors.Plan P K) (p : (P).Pair × Bool) :
    ∀ c ∈ planSideCorners D p, Admissible K c := by
  intro c hc
  rcases List.mem_append.mp hc with hi | hr
  · exact PositiveTracePlanCorners.actualCorners_word_admissible hs D p.1 c hi
  · have he := List.mem_singleton.mp hr
    subst c
    exact PositiveTracePlanCorners.retained_corner_admissible hs D p

/-- The two actual graded side-forest carriers at one paired edge. -/
abbrev planEdgeForests (D : EdgeSubdivisionColors.Plan P K)
    (m : LiteralSideCounts (markedSideData q).d n) (e : (P).Pair) :=
  ActualTwoSideForests K (planSideCorners D (e, false)) (planSideCorners D (e, true))
    (fun _ => 0) (fun _ => 0) (m.val ((S).sides (e, false))) (m.val ((S).sides (e, true)))

/-- Literal labelled marks are independent of the per-edge forest choices. -/
abbrev planMarksEdges (D : EdgeSubdivisionColors.Plan P K)
    (m : LiteralSideCounts (markedSideData q).d n) :=
  MarkSlots m × (∀ e : (P).Pair, planEdgeForests D m e)

instance planEdgeForestsFinite (D : EdgeSubdivisionColors.Plan P K)
    (m : LiteralSideCounts (markedSideData q).d n) (e : (P).Pair) :
    Finite (planEdgeForests D m e) := by
  unfold planEdgeForests ActualTwoSideForests
  infer_instance

instance planMarksEdgesFinite (D : EdgeSubdivisionColors.Plan P K)
    (m : LiteralSideCounts (markedSideData q).d n) : Finite (planMarksEdges D m) := by
  unfold planMarksEdges MarkSlots
  infer_instance

theorem finite_planRows (hs : 0 < s) (D : EdgeSubdivisionColors.Plan P K)
    (m : LiteralSideCounts (markedSideData q).d n) : Finite (PlanRows hs D m) := by
  unfold PlanRows
  infer_instance

theorem natCard_planMarksEdges (D : EdgeSubdivisionColors.Plan P K)
    (m : LiteralSideCounts (markedSideData q).d n) :
    Nat.card (planMarksEdges D m) =
      (∏ j : Fin s, m.val ⟨j, none⟩) * ∏ e : (P).Pair, Nat.card (planEdgeForests D m e) := by
  unfold planMarksEdges
  rw [Nat.card_prod, natCard_markSlots, Nat.card_pi]

theorem natCard_planEdgeForests (hs : 0 < s) (D : EdgeSubdivisionColors.Plan P K)
    (m : LiteralSideCounts (markedSideData q).d n) (e : (P).Pair) :
    Nat.card (planEdgeForests D m e) =
      coeff (m.val ((S).sides (e, false)))
          (sidePieceFactor K X (fussCatalanSeries K) (planSideCorners D (e, false))) *
        coeff (m.val ((S).sides (e, true)))
          (sidePieceFactor K X (fussCatalanSeries K) (planSideCorners D (e, true))) := by
  unfold planEdgeForests ActualTwoSideForests
  rw [Nat.card_prod,
    natCard_actualSideForests K (planSideCorners D (e, false)) (fun _ => 0)
      (planSideCorners_admissible hs D (e, false)),
    natCard_actualSideForests K (planSideCorners D (e, true)) (fun _ => 0)
      (planSideCorners_admissible hs D (e, true))]

omit [NeZero K] in
/-- The owner series is the natural-count series of the actual side list. -/
theorem planSideCorners_owner_product (hs : 0 < s) (D : EdgeSubdivisionColors.Plan P K)
    (p : (P).Pair × Bool) :
    (∏ a : OwnerFibre (frame hs D).owner ((S).sides p),
      sideFactor K X (fussCatalanSeries K) ((levels D).corner a.val)) =
      sidePieceFactor K X (fussCatalanSeries K) (planSideCorners D p) := by
  have h := PositiveTracePlanCorners.owner_product_word_append hs D p X (fussCatalanSeries K)
  refine Eq.trans ?_ h
  apply Finset.prod_congr
  · ext a
    simp only [Finset.mem_univ]
  · intro a _
    rfl

/-- Reindex the actual owner coefficients by the two incidences of each
paired edge.  The side `false` is first in the edge-forest product. -/
theorem prod_planOwner_coeff_eq_edges (hs : 0 < s) (D : EdgeSubdivisionColors.Plan P K)
    (m : LiteralSideCounts (markedSideData q).d n) :
    (∏ b : FaceSide (markedSideData q).d,
      coeff (m.val b) (∏ a : OwnerFibre (frame hs D).owner b,
        sideFactor K X (fussCatalanSeries K) ((levels D).corner a.val))) =
      ∏ e : (P).Pair, Nat.card (planEdgeForests D m e) := by
  calc
    _ = ∏ p : (P).Pair × Bool,
        coeff (m.val ((S).sides p)) (∏ a : OwnerFibre (frame hs D).owner ((S).sides p),
          sideFactor K X (fussCatalanSeries K) ((levels D).corner a.val)) :=
      ((S).sides.prod_comp (fun b => coeff (m.val b)
        (∏ a : OwnerFibre (frame hs D).owner b,
          sideFactor K X (fussCatalanSeries K) ((levels D).corner a.val)))).symm
    _ = ∏ p : (P).Pair × Bool,
        coeff (m.val ((S).sides p))
          (sidePieceFactor K X (fussCatalanSeries K) (planSideCorners D p)) := by
      apply Finset.prod_congr rfl
      intro p _
      rw [planSideCorners_owner_product hs D p]
    _ = ∏ e : (P).Pair,
        (coeff (m.val ((S).sides (e, false)))
            (sidePieceFactor K X (fussCatalanSeries K) (planSideCorners D (e, false))) *
          coeff (m.val ((S).sides (e, true)))
            (sidePieceFactor K X (fussCatalanSeries K) (planSideCorners D (e, true)))) := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro e _
      rw [Fintype.prod_bool, mul_comm]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro e _
      exact (natCard_planEdgeForests hs D m e).symm

/-- Both sides count the actual finite local data, with the same derived
marked-owner factors and the same natural side coefficients. -/
theorem natCard_planRows_eq_marks_edges (hs : 0 < s)
    (D : EdgeSubdivisionColors.Plan P K) (m : LiteralSideCounts (markedSideData q).d n) :
    Nat.card (PlanRows hs D m) = Nat.card (planMarksEdges D m) := by
  rw [natCard_planRows hs D m, natCard_planMarksEdges D m,
    prod_planOwner_coeff_eq_edges hs D m]

/-- The fixed-plan finite identification follows from the local enumeration. -/
def planRowsEquivMarksEdges (hs : 0 < s) (D : EdgeSubdivisionColors.Plan P K)
    (m : LiteralSideCounts (markedSideData q).d n) :
    PlanRows hs D m ≃ planMarksEdges D m := by
  letI : Finite (PlanRows hs D m) := finite_planRows hs D m
  exact (Finite.equivFinOfCardEq (natCard_planRows_eq_marks_edges hs D m)).trans
    (Finite.equivFin (planMarksEdges D m)).symm

@[simp] theorem planRowsEquivMarksEdges_decode_encode (hs : 0 < s)
    (D : EdgeSubdivisionColors.Plan P K) (m : LiteralSideCounts (markedSideData q).d n)
    (r : PlanRows hs D m) :
    (planRowsEquivMarksEdges hs D m).symm (planRowsEquivMarksEdges hs D m r) = r :=
  (planRowsEquivMarksEdges hs D m).symm_apply_apply r

@[simp] theorem planRowsEquivMarksEdges_encode_decode (hs : 0 < s)
    (D : EdgeSubdivisionColors.Plan P K) (m : LiteralSideCounts (markedSideData q).d n)
    (r : planMarksEdges D m) :
    planRowsEquivMarksEdges hs D m ((planRowsEquivMarksEdges hs D m).symm r) = r :=
  (planRowsEquivMarksEdges hs D m).apply_symm_apply r

end
end GinibreProducts.Ribbon.PositiveTracePacket
