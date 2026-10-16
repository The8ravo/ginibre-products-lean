import GinibreProducts.Ribbon.PositiveTracePacket
import GinibreProducts.Limits.LiteralFullSeries

/-!
# Exact indices of the actual positive trace packets

The packet structure is separated into its independent subdivision plan
and its actual forest fibre.  This equivalence does not assume that the
unbounded collection of plans is finite.  The coefficient conversion below
is induced by the natural-number cast homomorphism.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.PositiveTracePacket
noncomputable section

open TraceExpansion ActualMapClass Limits.ActualModerateGraphSum

variable {E s V K : ℕ} [NeZero K] (hs : 0 < s) (q : Classes E s V)
    (n : Fin s → ℕ)

/-- The exact actual forest fibre, with no finiteness assumption on plans. -/
def packetAtEquivSigmaPlan :
    PacketAt hs q K n ≃
      (Σ D : EdgeSubdivisionColors.Plan (presentation q) K,
        SuppressedForestDecoder.PacketAt (frame hs D) (levels D) n) where
  toFun P := ⟨P.val.plan, ⟨P.val.forests, P.property⟩⟩
  invFun P := ⟨⟨P.1, P.2.val⟩, P.2.property⟩
  left_inv P := by
    rcases P with ⟨⟨D, F⟩, h⟩
    rfl
  right_inv P := by
    rcases P with ⟨D, F, h⟩
    rfl

@[simp] theorem packetAtEquivSigmaPlan_plan (P : PacketAt hs q K n) :
    (packetAtEquivSigmaPlan hs q n P).1 = P.val.plan := rfl

@[simp] theorem packetAtEquivSigmaPlan_forests (P : PacketAt hs q K n) :
    (packetAtEquivSigmaPlan hs q n P).2.val = P.val.forests := rfl

theorem natCard_packetAt_eq_natCard_sigmaPlan :
    Nat.card (PacketAt hs q K n) =
      Nat.card (Σ D : EdgeSubdivisionColors.Plan (presentation q) K,
        SuppressedForestDecoder.PacketAt (frame hs D) (levels D) n) :=
  Nat.card_congr (packetAtEquivSigmaPlan hs q n)

end
end GinibreProducts.Ribbon.PositiveTracePacket

namespace GinibreProducts.Ribbon.CornerFactors
noncomputable section

open PowerSeries Series.TreeContour

theorem map_natCast_sideFactor (K : ℕ) (F : PowerSeries ℕ) (c : Corner) :
    PowerSeries.map (Nat.castRingHom ℝ) (sideFactor K X F c) =
      sideFactor K X (PowerSeries.map (Nat.castRingHom ℝ) F) c := by
  simp only [sideFactor, map_mul, map_pow, PowerSeries.map_X]

/-- The actual natural owned-row coefficient becomes its genuine real series. -/
theorem natCast_coeff_sideFactor_prod {α : Type*} [Fintype α]
    (K m : ℕ) (c : α → Corner) :
    ((coeff m (∏ a : α, sideFactor K X (fussCatalanSeries K) (c a)) : ℕ) : ℝ) =
      coeff m (∏ a : α, sideFactor K X (fussCatalanSeriesOver ℝ K) (c a)) := by
  calc
    _ = coeff m (PowerSeries.map (Nat.castRingHom ℝ)
        (∏ a : α, sideFactor K X (fussCatalanSeries K) (c a))) :=
      (PowerSeries.coeff_map (Nat.castRingHom ℝ) m _).symm
    _ = _ := by
      congr 1
      simp only [map_prod, map_natCast_sideFactor, fussCatalanSeriesOver]

end
end GinibreProducts.Ribbon.CornerFactors
