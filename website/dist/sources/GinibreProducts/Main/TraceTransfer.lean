import GinibreProducts.Main.CumulantTransfer
import GinibreProducts.Cumulants.TraceCumulants
import GinibreProducts.Model.Definitions

/-!
# Applying finite cumulant transfer to the original Gaussian model

The connected sums below are the actual finite Wick sums already proved to
equal cumulants of Gaussian trace integrals.  The hypotheses of the final
transfer theorem are analytic comparison and boundedness statements about
these sums on the full moving power window.
-/

set_option autoImplicit false
open Filter

namespace GinibreProducts
noncomputable section

/-- The entire admissible window for the varying-factor ensemble. -/
def tracePowerWindow (K : ℕ → ℕ) (s : ℕ) (ε M : ℝ) :
    ℕ → Set (Fin s → ℕ) :=
  fun N => {n | powerWindow N (K N) ε M n}

theorem wishartComparisonUniform_iff_uniformlyCloseOn
    (K : ℕ → ℕ) (s : ℕ) (ε M : ℝ) :
    WishartComparisonUniform K s ε M ↔
      UniformAssembly.UniformlyCloseOn atTop (tracePowerWindow K s ε M)
        (fun N n => mixedTraceMoment N (K N) n)
        (fun N n => mixedTraceMoment N 1 (matchedPowers (K N) n)) := by
  simp only [WishartComparisonUniform, UniformAssembly.UniformlyCloseOn,
    tracePowerWindow, Set.mem_setOf_eq, Real.norm_eq_abs]

/-- The exact finite partition identity for the model's mixed trace moment. -/
theorem mixedTraceMoment_eq_partitionSum {s : ℕ}
    (N K : ℕ) (n : Fin s → ℕ) :
    mixedTraceMoment N K n =
      Cumulants.partitionSum (Cumulants.traceConnectedSum N K n) Finset.univ := by
  exact (Cumulants.traceSubsetMoment_univ_eq_mixedTraceMoment N K n).symm.trans
    (Cumulants.traceSubsetMoment_eq_partitionSum N K n Finset.univ)

/-- The remaining analytic inputs imply the manuscript's original uniform
mixed-moment comparison.  All connected quantities refer to actual Gaussian
trace cumulants through `jointCumulant_traceSubsetMoment_eq_connectedSum`. -/
theorem wishartComparisonUniform_of_connectedSums
    (K : ℕ → ℕ) (s : ℕ) (ε M : ℝ)
    (hclose : ∀ B : Finset (Fin s), B.Nonempty →
      UniformAssembly.UniformlyCloseOn atTop (tracePowerWindow K s ε M)
        (fun N n => Cumulants.traceConnectedSum N (K N) n B)
        (fun N n => Cumulants.traceConnectedSum N 1 (matchedPowers (K N) n) B))
    (hboundK : ∀ B : Finset (Fin s), B.Nonempty →
      UniformAssembly.EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
        (fun N n => Cumulants.traceConnectedSum N (K N) n B))
    (hboundOne : ∀ B : Finset (Fin s), B.Nonempty →
      UniformAssembly.EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
        (fun N n => Cumulants.traceConnectedSum N 1 (matchedPowers (K N) n) B)) :
    WishartComparisonUniform K s ε M := by
  apply (wishartComparisonUniform_iff_uniformlyCloseOn K s ε M).mpr
  apply CumulantTransfer.uniformlyCloseOn_moments_of_cumulants s
    (κ := fun B N n => Cumulants.traceConnectedSum N (K N) n B)
    (κOther := fun B N n => Cumulants.traceConnectedSum N 1 (matchedPowers (K N) n) B)
  · intro N n
    exact (Cumulants.traceSubsetMoment_univ_eq_mixedTraceMoment N (K N) n).symm.trans
      (Cumulants.traceSubsetMoment_eq_partitionSum N (K N) n Finset.univ)
  · intro N n
    exact (Cumulants.traceSubsetMoment_univ_eq_mixedTraceMoment N 1
      (matchedPowers (K N) n)).symm.trans
      (Cumulants.traceSubsetMoment_eq_partitionSum N 1 (matchedPowers (K N) n) Finset.univ)
  · exact hclose
  · exact hboundK
  · exact hboundOne

end
end GinibreProducts

