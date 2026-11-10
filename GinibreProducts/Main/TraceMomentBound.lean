import GinibreProducts.Main.Theorem

/-! The trace comparison and the accompanying uniform bound on both moments. -/

set_option autoImplicit false
open scoped BigOperators
open Filter

namespace GinibreProducts

open DefectTruncation UniformAssembly

private theorem mixedTraceMoment_eventuallyBoundedOn {K : ℕ → ℕ}
    (hK : sublinearFactors K) {s : ℕ} {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) :
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => mixedTraceMoment N (K N) n) := by
  classical
  have hblock (B : Finset (Fin s)) (hB : B.Nonempty) :
      EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
        (fun N n => Cumulants.traceConnectedSum N (K N) n B) :=
    traceConnectedSum_subset_eventuallyBoundedOn hB
      (RetainedDiagramComparison.retainedEndpointConnected_eventuallyBoundedOn hK
        (Finset.card_pos.mpr hB) hε hεM)
  let Part := Finpartition (Finset.univ : Finset (Fin s))
  have hpart (P : Part) :
      EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
        (fun N n => Cumulants.partitionProduct (Cumulants.traceConnectedSum N (K N) n) P) :=
    eventuallyBoundedOn_finset_prod P.parts _
      (fun B hB => hblock B (P.nonempty_of_mem_parts hB))
  obtain ⟨C, hC, hb⟩ := eventuallyBoundedOn_finset_sum Finset.univ _ (fun P _ => hpart P)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with N hN
  intro n hn
  rw [mixedTraceMoment_eq_partitionSum, Cumulants.partitionSum]
  exact hN n hn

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
  have hproduct := mixedTraceMoment_eventuallyBoundedOn (s := s) hK hε hεM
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
  have hmass : mass ⟨N, n⟩ ≤ max (max A B) D := by
    by_cases h : N₀ ≤ N
    · have hb := hlarge N h
      exact (max_le_max (by simpa only [Real.norm_eq_abs] using hb.1 n hn)
        (by simpa only [Real.norm_eq_abs] using hb.2 n hn)).trans (le_max_left _ _)
    · have hn' := (mem_admissiblePowers_iff (edgeScale_pos hN (hK.1 N hN))).mpr hn
      exact (hD ⟨⟨N, n⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge h), hn'⟩,
        rfl⟩).trans (le_max_right _ _)
  exact ⟨(le_max_left _ _).trans hmass, (le_max_right _ _).trans hmass⟩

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

