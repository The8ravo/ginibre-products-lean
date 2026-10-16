import GinibreProducts.Ribbon.PositiveTracePacketIndices
import GinibreProducts.Ribbon.SuppressedForestGrading

/-!
# The actual side-graded fibres of positive trace packets

The original packet is reindexed by its literal side totals and its
subdivision plan.  The point factor is the grade on the canonical marked
owner.  The row coefficient is converted from natural counts to real
power series by the proved cast homomorphism.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.PositiveTracePacket
noncomputable section

open TraceExpansion ActualMapClass Limits.ActualModerateGraphSum
open OwnedCornerSeries Estimates PowerSeries Series.TreeContour

attribute [local instance] Classical.propDecidable
attribute [local instance] SuppressedForestGrading.startFintype

variable {E s V K : ℕ} [NeZero K] {q : Classes E s V} {n : Fin s → ℕ}

local instance sideSlotDecidableEq (d : Fin s → ℕ) : DecidableEq (FaceSide d) :=
  Classical.decEq _

abbrev PlanRows (hs : 0 < s) (D : EdgeSubdivisionColors.Plan (presentation q) K)
    (m : LiteralSideCounts (markedSideData q).d n) :=
  PointedOwnedContours K (frame hs D).owner (levels D).incomingPhase (levels D).corner
    m.val (frame hs D).marked

abbrev MarkSlots (m : LiteralSideCounts (markedSideData q).d n) :=
  (j : Fin s) → Fin (m.val ⟨j, none⟩)

theorem natCard_markSlots (m : LiteralSideCounts (markedSideData q).d n) :
    Nat.card (MarkSlots m) = ∏ j : Fin s, m.val ⟨j, none⟩ := by
  simp only [MarkSlots, Nat.card_pi, Nat.card_fin]

def GradedPlans (hs : 0 < s) (q : Classes E s V) (n : Fin s → ℕ) :=
  Σ m : LiteralSideCounts (markedSideData q).d n,
    Σ D : EdgeSubdivisionColors.Plan (presentation q) K, PlanRows hs D m

/-- The side totals are extracted from the actual rows of the same packet. -/
def packetAtEquivGradedPlans (hs : 0 < s) (q : Classes E s V) (n : Fin s → ℕ) :
    PacketAt hs q K n ≃ GradedPlans (K := K) hs q n :=
  (packetAtEquivSigmaPlan hs q n).trans
    ((Equiv.sigmaCongrRight fun D =>
      SuppressedForestGrading.packetAtEquivPointedOwnedContours (frame hs D) (levels D) n).trans
        { toFun := fun x => ⟨x.2.1, x.1, x.2.2⟩
          invFun := fun x => ⟨x.2.1, x.1, x.2.2⟩
          left_inv := by rintro ⟨D, m, r⟩; rfl
          right_inv := by rintro ⟨m, D, r⟩; rfl })

theorem natCard_packetAt_eq_natCard_gradedPlans (hs : 0 < s) (q : Classes E s V)
    (n : Fin s → ℕ) :
    Nat.card (PacketAt hs q K n) = Nat.card (GradedPlans (K := K) hs q n) :=
  Nat.card_congr (packetAtEquivGradedPlans hs q n)

/-- The canonical omitted owner gives the exact labelled mark factor. -/
theorem natCard_planRows (hs : 0 < s) (D : EdgeSubdivisionColors.Plan (presentation q) K)
    (m : LiteralSideCounts (markedSideData q).d n) :
    Nat.card (PlanRows hs D m) =
      (∏ j : Fin s, m.val ⟨j, none⟩) *
        ∏ b : FaceSide (markedSideData q).d,
          coeff (m.val b) (∏ a : OwnerFibre (frame hs D).owner b,
            CornerFactors.sideFactor K X (fussCatalanSeries K) ((levels D).corner a.val)) :=
  natCard_pointedOwnedContours K (frame hs D).owner (levels D).incomingPhase
    (levels D).corner m.val (frame hs D).marked (levels D).corner_admissible

theorem natCard_planRows_real (hs : 0 < s)
    (D : EdgeSubdivisionColors.Plan (presentation q) K)
    (m : LiteralSideCounts (markedSideData q).d n) :
    (Nat.card (PlanRows hs D m) : ℝ) =
      (∏ j : Fin s, (m.val ⟨j, none⟩ : ℝ)) *
        ∏ b : FaceSide (markedSideData q).d,
          coeff (m.val b) (∏ a : OwnerFibre (frame hs D).owner b,
            CornerFactors.sideFactor K X (fussCatalanSeriesOver ℝ K) ((levels D).corner a.val)) := by
  calc
    _ = (∏ j : Fin s, (m.val ⟨j, none⟩ : ℝ)) *
        ∏ b : FaceSide (markedSideData q).d,
          ((coeff (m.val b) (∏ a : OwnerFibre (frame hs D).owner b,
            CornerFactors.sideFactor K X (fussCatalanSeries K) ((levels D).corner a.val)) : ℕ) : ℝ) := by
      exact_mod_cast natCard_planRows hs D m
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro b _
      exact CornerFactors.natCast_coeff_sideFactor_prod K (m.val b)
        (fun a : OwnerFibre (frame hs D).owner b => (levels D).corner a.val)

end
end GinibreProducts.Ribbon.PositiveTracePacket
