import GinibreProducts.Ribbon.RetainedTracePacketEquiv
import GinibreProducts.Ribbon.RetainedCornerForestCounting

/-!
# Direct graph counts from independently restored edges and corners

The original retained marked graph is the only graph index. Its independent
edge plans form a finite support at fixed original face powers. In each
plan, the prescribed marked corners are pointed locally before any edge
decoration is summed. No second graph or grouped diagram count is used.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section
attribute [local instance] Classical.propDecidable

open ActualMapClass Series.TreeContour PowerSeries

local instance startFintype (F : FiniteOrientedRibbon) :
    Fintype F.orientation.StartFlag := Fintype.ofFinite _

variable {s h K : ℕ} [NeZero K] (hs : 0 < s) (hh : 0 < h)
    (q : RetainedMapIndex s h) (n : Fin s → ℕ)

/-- A genuine edge plan is retained only when its original face grades occur. -/
def RealizedPlans :=
  {D : EdgeSubdivisionColors.Plan (presentation q) K //
    Nonempty (RetainedCornerForestDecoder.PacketAt (frame hs hh q D) (levels q D) n)}

def packetAtEquivRealizedPlans :
    PacketAt hs hh q K n ≃
      (Σ D : RealizedPlans (K := K) hs hh q n,
        RetainedCornerForestDecoder.PacketAt (frame hs hh q D.val) (levels q D.val) n) where
  toFun P := ⟨⟨P.val.plan, ⟨⟨P.val.forests, P.property⟩⟩⟩, ⟨P.val.forests, P.property⟩⟩
  invFun P := ⟨⟨P.1.val, P.2.val⟩, P.2.property⟩
  left_inv P := by rcases P with ⟨⟨D, F⟩, hn⟩; rfl
  right_inv P := by rcases P with ⟨⟨D, hD⟩, ⟨F, hn⟩⟩; rfl

instance realizedPlansFinite [Finite (PacketAt hs hh q K n)] :
    Finite (RealizedPlans (K := K) hs hh q n) := by
  let f : PacketAt hs hh q K n → RealizedPlans (K := K) hs hh q n :=
    fun P => (packetAtEquivRealizedPlans (K := K) hs hh q n P).1
  exact Finite.of_surjective f (by
    rintro ⟨D, ⟨F⟩⟩
    exact ⟨⟨⟨D, F.val⟩, F.property⟩, rfl⟩)

instance realizedPlansFintype [Finite (PacketAt hs hh q K n)] :
    Fintype (RealizedPlans (K := K) hs hh q n) := Fintype.ofFinite _

/-- Every coefficient and pointing factor comes from the independent packet.
The finite plan support is a consequence of the literal matching bijection. -/
theorem natCard_packetAt (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    letI := TraceRetainedClassFibre.finite_packetAt hs hK hn hh q
    Nat.card (PacketAt hs hh q K n) =
      ∑ D : RealizedPlans (K := K) hs hh q n,
        ∑ m : RetainedCornerForestDecoder.CornerGrades (frame hs hh q D.val) n,
          (∏ j : Fin s, m.val ((frame hs hh q D.val).mark j)) *
            ∏ a : (ribbon q D.val).orientation.StartFlag,
              coeff (m.val a) (CornerFactors.sideFactor K X (fussCatalanSeries K)
                ((levels q D.val).corner a)) := by
  letI := TraceRetainedClassFibre.finite_packetAt hs hK hn hh q
  rw [Nat.card_congr (packetAtEquivRealizedPlans (K := K) hs hh q n), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro D _
  exact RetainedCornerForestDecoder.natCard_packetAt (frame hs hh q D.val) (levels q D.val) n

/-- The direct retained graph fibre has the independently derived local count. -/
theorem natCard_fibre (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    letI := TraceRetainedClassFibre.finite_packetAt hs hK hn hh q
    Nat.card (TraceRetainedClassFibre.Fibre hs hK hn hh q) =
      ∑ D : RealizedPlans (K := K) hs hh q n,
        ∑ m : RetainedCornerForestDecoder.CornerGrades (frame hs hh q D.val) n,
          (∏ j : Fin s, m.val ((frame hs hh q D.val).mark j)) *
            ∏ a : (ribbon q D.val).orientation.StartFlag,
              coeff (m.val a) (CornerFactors.sideFactor K X (fussCatalanSeries K)
                ((levels q D.val).corner a)) := by
  letI := TraceRetainedClassFibre.finite_packetAt hs hK hn hh q
  rw [Nat.card_congr (TraceRetainedClassFibre.fibreEquivPacketAt hs hK hn hh q)]
  exact natCard_packetAt hs hh q n hK hn

end
end GinibreProducts.Ribbon.RetainedTracePacket
