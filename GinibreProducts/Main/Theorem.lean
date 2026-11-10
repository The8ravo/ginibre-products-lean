import GinibreProducts.Model.WindowSupremum
import GinibreProducts.Main.RetainedEndpointComparison

/-!
# The full uniform Gaussian comparison and its finite-supremum form

The positive defects use the endpoint kernel on retained marked diagrams.
The tree and cycle sectors and the complete defect tail enter the same
moving-window cumulant and moment comparison.
-/

set_option autoImplicit false
open Filter

namespace GinibreProducts

open RetainedDiagramComparison DefectTruncation UniformAssembly

private theorem mainMomentControl {K : ℕ → ℕ} (hK : sublinearFactors K)
    {s : ℕ} {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) :
    WishartComparisonUniform K s ε M ∧
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => mixedTraceMoment N (K N) n) := by
  have hsector (r : ℕ) (hr : 0 < r) (h : ℤ) (hh : -1 ≤ h) :=
    fixedDefect_matched_bounds hK hr hε hεM h hh
  exact mixedTraceMoment_control_of_fixedDefects hK s hε
    (fun r hr _ h hh => (hsector r hr h hh).1)
    (fun r hr _ h hh => (hsector r hr h hh).2)
    (fun _ hr _ => retainedEndpointUniformImageTails hK hr hε hεM)
    (fun _ hr _ => retainedEndpointUniformImageTails sublinearFactors_one hr
      (half_pos hε) (by linarith))

theorem mainTheorem : MainTheoremStatement := by
  intro K hK s _ ε M hε hεM
  exact (mainMomentControl hK hε hεM).1

/-- The comparison written using the maximum error over admissible powers. -/
def MainSupremumStatement : Prop :=
  ∀ K : ℕ → ℕ, sublinearFactors K →
    ∀ s : ℕ, 0 < s → ∀ ε M : ℝ, 0 < ε → ε < M →
      Tendsto (fun N : ℕ => uniformErrorSup (s := s) N (K N) ε M) atTop (nhds 0)

theorem mainSupremum : MainSupremumStatement := by
  intro K hK s hs ε M hε hεM
  have hscale : ∀ᶠ N : ℕ in atTop, 0 < edgeScale N (K N) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact edgeScale_pos hN (hK.1 N hN)
  exact (wishartComparisonUniform_iff_uniformErrorSup_tendsto K s ε M hscale).mp
    (mainTheorem K hK s hs ε M hε hεM)

/-- Both moments in the comparison are uniformly bounded for all positive
dimensions and all powers in the comparison window. -/
theorem mixedTraceMoments_uniformlyBounded {K : ℕ → ℕ} (hK : sublinearFactors K)
    {s : ℕ} (hs : 0 < s) {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n →
      |mixedTraceMoment N (K N) n| ≤ C ∧
      |mixedTraceMoment N 1 (matchedPowers (K N) n)| ≤ C := by
  classical
  have hclose := (wishartComparisonUniform_iff_uniformlyCloseOn K s ε M).mp
    (mainTheorem K hK s hs ε M hε hεM)
  have hproduct := (mainMomentControl (s := s) hK hε hεM).2
  obtain ⟨B, hB, hBev⟩ := hclose.symm.eventuallyBoundedOn hproduct
  obtain ⟨A, hA, hAev⟩ := hproduct
  obtain ⟨N₀, hlarge⟩ := eventually_atTop.mp (hAev.and hBev)
  let exceptions := (Finset.range N₀).sigma
    (fun N => admissiblePowers (s := s) N (K N) ε M)
  let mass (q : Σ _ : ℕ, Fin s → ℕ) :=
    max |mixedTraceMoment q.1 (K q.1) q.2|
      |mixedTraceMoment q.1 1 (matchedPowers (K q.1) q.2)|
  obtain ⟨D, hD⟩ := (exceptions.finite_toSet.image mass).bddAbove
  refine ⟨max (max A B) D, hA.trans ((le_max_left A B).trans (le_max_left _ _)), ?_⟩
  intro N hN n hn
  apply max_le_iff.mp
  change mass ⟨N, n⟩ ≤ _
  by_cases h : N₀ ≤ N
  · have hb := hlarge N h
    simpa only [mass, Real.norm_eq_abs] using
      (max_le_max (hb.1 n hn) (hb.2 n hn)).trans (le_max_left (max A B) D)
  · have hn' := (mem_admissiblePowers_iff (edgeScale_pos hN (hK.1 N hN))).mpr hn
    exact (hD ⟨⟨N, n⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge h), hn'⟩,
      rfl⟩).trans (le_max_right _ _)

/-- The trace comparison theorem, including its uniform bound on both moments. -/
theorem traceComparisonWithWishart {K : ℕ → ℕ} (hK : sublinearFactors K)
    {s : ℕ} (hs : 0 < s) {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) :
    Tendsto (fun N : ℕ => uniformErrorSup (s := s) N (K N) ε M) atTop (nhds 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n →
      |mixedTraceMoment N (K N) n| ≤ C ∧
      |mixedTraceMoment N 1 (matchedPowers (K N) n)| ≤ C :=
  ⟨mainSupremum K hK s hs ε M hε hεM, mixedTraceMoments_uniformlyBounded hK hs hε hεM⟩

end GinibreProducts

