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
  have hconnected (r : ℕ) (hr : 0 < r) :
      EventuallyBoundedOn atTop (tracePowerWindow K r ε M)
        (fun N n => Cumulants.traceConnectedSum N (K N) n Finset.univ) := by
    let C := ActualPositiveCounts.positiveDefectCounts r hr
    exact fullConnected_eventuallyBoundedOn_of_truncations hK hr
      (lowCutoff_eventuallyBoundedOn_of_fixedDefects (fun h hh =>
        (ExactCountReduction.fixedDefect_matched_bounds_of_counts
          ActualCycleCounts.oneFaceCycleCount ActualCycleCounts.twoFaceCycleCount
          hK hr C hε hεM.le h hh).2.1))
      (Limits.ActualFixedDefect.uniformImageTails_of_counts hK r hr
        C.cornerOwner C.faceSizes C.sideIncidence C.count hε hεM)
  have hblock (B : Finset (Fin s)) (hB : B.Nonempty) :
      EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
        (fun N n => Cumulants.traceConnectedSum N (K N) n B) := by
    let e : Fin B.card ≃ B := B.equivFin.symm
    obtain ⟨C, hC, hbound⟩ := hconnected B.card (Finset.card_pos.mpr hB)
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound] with N hN
    intro n hn
    rw [Cumulants.traceConnectedSum_subset_relabeling N (K N) n B e hB]
    exact hN (fun j => n (e j).1) (powerWindow_reindex hn (fun j => (e j).1))
  let Part := Finpartition (Finset.univ : Finset (Fin s))
  have hpart (P : Part) :
      EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
        (fun N n => Cumulants.partitionProduct (Cumulants.traceConnectedSum N (K N) n) P) :=
    eventuallyBoundedOn_finset_prod P.parts _
      (fun B hB => hblock B (P.nonempty_of_mem_parts hB))
  choose C hC hb using hpart
  refine ⟨∑ P, C P, Finset.sum_nonneg (fun P _ => hC P), ?_⟩
  filter_upwards [eventually_all.mpr hb] with N hN
  intro n hn
  rw [mixedTraceMoment_eq_partitionSum, Cumulants.partitionSum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun P _ => hN P n hn))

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
  let smallMass (N : ℕ) (n : Fin s → ℕ) :=
    |mixedTraceMoment N (K N) n| + |mixedTraceMoment N 1 (matchedPowers (K N) n)|
  let smallBound (N : ℕ) :=
    ∑ n ∈ admissiblePowers N (K N) ε M, smallMass N n
  have hmass (N : ℕ) (n : Fin s → ℕ) : 0 ≤ smallMass N n :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsmall (N : ℕ) : 0 ≤ smallBound N :=
    Finset.sum_nonneg (fun n _ => hmass N n)
  refine ⟨A + B + ∑ N ∈ Finset.range N₀, smallBound N, by positivity, ?_⟩
  intro N hN n hn
  by_cases h : N₀ ≤ N
  · have hbounds := hlarge N h
    have hP : |mixedTraceMoment N (K N) n| ≤ A := by
      simpa only [Real.norm_eq_abs] using hbounds.1 n hn
    have hW : |mixedTraceMoment N 1 (matchedPowers (K N) n)| ≤ B := by
      simpa only [Real.norm_eq_abs] using hbounds.2 n hn
    have hsum : 0 ≤ ∑ M ∈ Finset.range N₀, smallBound M :=
      Finset.sum_nonneg (fun M _ => hsmall M)
    exact ⟨by linarith, by linarith⟩
  · have hn' := (mem_admissiblePowers_iff (edgeScale_pos hN (hK.1 N hN))).mpr hn
    have hsum : smallMass N n ≤ ∑ M ∈ Finset.range N₀, smallBound M :=
      (Finset.single_le_sum (fun n _ => hmass N n) hn').trans
        (Finset.single_le_sum (fun M _ => hsmall M)
          (Finset.mem_range.mpr (Nat.lt_of_not_ge h)))
    change |mixedTraceMoment N (K N) n| + |mixedTraceMoment N 1 (matchedPowers (K N) n)|
      ≤ _ at hsum
    exact ⟨by linarith [abs_nonneg (mixedTraceMoment N 1 (matchedPowers (K N) n))],
      by linarith [abs_nonneg (mixedTraceMoment N (K N) n)]⟩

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

