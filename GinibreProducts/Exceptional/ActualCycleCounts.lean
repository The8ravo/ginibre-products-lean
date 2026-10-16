import GinibreProducts.Exceptional.ActualCycleCountReduction
import GinibreProducts.Ribbon.CycleCutPacketEquiv
import GinibreProducts.Ribbon.CycleRootedPacketCounting

/-!
# The original one-face and two-face zero-defect coefficients

Every actual lower cut is identified with its rooted packet at the same
extracted lower count. Counting those packets supplies the geometric fibre
identities needed by the finite cut-sum theorem. Neither periodic words
nor distinct original cut occurrences are quotiented out.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace GinibreProducts.ActualCycleCounts
noncomputable section

open Ribbon Ribbon.TraceCycleFiniteCuts Ribbon.CycleRootedPacketCounting

theorem oneFaceCycleCount (K n : ℕ) (hK : 0 < K) (hn : 0 < n) :
    (connectedGraphDefectCount K (fun _ : Fin 1 => n) (0 : ℤ) : ℚ) =
      oneFaceCycleCoefficient K n := by
  letI : NeZero K := ⟨hK.ne'⟩
  apply ActualCycleCountReduction.oneFaceCycleCount_of_actual_cut_fibres K n hK hn
  intro r hr
  have hcard : Nat.card (OneCutFibre hK hn r) =
      Nat.card (RootedPacketAtLowerCount K true r (fun _ : Fin 1 => n)) :=
    Nat.card_congr (CycleCutPacketEquiv.oneCutFibrePacketEquiv (K := K) (fun _ => hn) r)
  rw [hcard]
  exact natCard_oneRootedPacket (K := K) hr n

theorem twoFaceCycleCount (K : ℕ) (n : Fin 2 → ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (connectedGraphDefectCount K n (0 : ℤ) : ℚ) =
      twoFaceCycleCoefficient K (n 0) (n 1) := by
  letI : NeZero K := ⟨hK.ne'⟩
  apply ActualCycleCountReduction.twoFaceCycleCount_of_actual_cut_fibres K n hK hn
  intro r hr
  have hcard : Nat.card (FalseCutFibre hK hn r) =
      Nat.card (RootedPacketAtLowerCount K false r n) :=
    Nat.card_congr (CycleCutPacketEquiv.twoFalseCutFibrePacketEquiv (K := K) hn r)
  rw [hcard]
  simpa only [bivariateCoeff] using natCard_twoRootedPacket_function (K := K) hr n

end
end GinibreProducts.ActualCycleCounts
