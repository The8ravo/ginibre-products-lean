import GinibreProducts.Main.TraceTransfer
import GinibreProducts.Cumulants.TraceRelabeling
import Mathlib.Data.Fintype.EquivFin

/-!
# Reducing moment comparison to full connected trace families

The analytic estimates may be proved for families indexed by `Fin r` with all
faces retained.  The exact relabeling identities for the actual Gaussian
cumulants transfer those estimates to every nonempty block in moment--cumulant
inversion.  Every bound below is uniform on the entire moving power window.

The analytic comparison and boundedness are explicit hypotheses.  This module
does not assert that the missing graph estimates have been proved.
-/

set_option autoImplicit false
open Filter

namespace GinibreProducts
noncomputable section

/-- Restricting the face labels preserves the entire admissible power window. -/
theorem powerWindow_reindex {r s N K : ℕ} {ε M : ℝ}
    {n : Fin s → ℕ} (hn : powerWindow N K ε M n) (f : Fin r → Fin s) :
    powerWindow N K ε M (fun a => n (f a)) :=
  fun a => hn (f a)

/-- Full-family connected estimates for each possible block cardinality imply
the original comparison of actual mixed Gaussian trace moments. -/
theorem wishartComparisonUniform_of_fullConnectedSums
    (K : ℕ → ℕ) (s : ℕ) (ε M : ℝ)
    (hclose : ∀ r : ℕ, 0 < r → r ≤ s →
      UniformAssembly.UniformlyCloseOn atTop (tracePowerWindow K r ε M)
        (fun N n => Cumulants.traceConnectedSum N (K N) n Finset.univ)
        (fun N n => Cumulants.traceConnectedSum N 1
          (matchedPowers (K N) n) Finset.univ))
    (hboundK : ∀ r : ℕ, 0 < r → r ≤ s →
      UniformAssembly.EventuallyBoundedOn atTop (tracePowerWindow K r ε M)
        (fun N n => Cumulants.traceConnectedSum N (K N) n Finset.univ))
    (hboundOne : ∀ r : ℕ, 0 < r → r ≤ s →
      UniformAssembly.EventuallyBoundedOn atTop (tracePowerWindow K r ε M)
        (fun N n => Cumulants.traceConnectedSum N 1
          (matchedPowers (K N) n) Finset.univ)) :
    WishartComparisonUniform K s ε M := by
  classical
  apply wishartComparisonUniform_of_connectedSums K s ε M
  · intro B hB
    let e : Fin B.card ≃ B := B.equivFin.symm
    have hpos : 0 < B.card := Finset.card_pos.mpr hB
    have hle : B.card ≤ s := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ B
    intro η hη
    filter_upwards [hclose B.card hpos hle η hη] with N hN
    intro n hn
    rw [Cumulants.traceConnectedSum_subset_relabeling N (K N) n B e hB,
      Cumulants.traceConnectedSum_subset_relabeling N 1
        (matchedPowers (K N) n) B e hB]
    exact hN (fun a => n (e a).1)
      (powerWindow_reindex hn (fun a => (e a).1))
  · intro B hB
    let e : Fin B.card ≃ B := B.equivFin.symm
    have hpos : 0 < B.card := Finset.card_pos.mpr hB
    have hle : B.card ≤ s := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ B
    obtain ⟨C, hC, hbound⟩ := hboundK B.card hpos hle
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound] with N hN
    intro n hn
    rw [Cumulants.traceConnectedSum_subset_relabeling N (K N) n B e hB]
    exact hN (fun a => n (e a).1)
      (powerWindow_reindex hn (fun a => (e a).1))
  · intro B hB
    let e : Fin B.card ≃ B := B.equivFin.symm
    have hpos : 0 < B.card := Finset.card_pos.mpr hB
    have hle : B.card ≤ s := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ B
    obtain ⟨C, hC, hbound⟩ := hboundOne B.card hpos hle
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound] with N hN
    intro n hn
    rw [Cumulants.traceConnectedSum_subset_relabeling N 1
      (matchedPowers (K N) n) B e hB]
    exact hN (fun a => n (e a).1)
      (powerWindow_reindex hn (fun a => (e a).1))

end
end GinibreProducts
