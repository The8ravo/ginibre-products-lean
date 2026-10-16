import GinibreProducts.Limits.ActualFixedGraphComparison
import GinibreProducts.Main.DefectTails

/-!
# Passing the literal graph estimates to the original positive defects

The only input concerning original matching reconstruction is an equality
of unweighted counts, independent of the matrix dimension.  The comparison,
bounds, and moderate-defect domination all follow from the actual literal
coefficient estimates and the proved finite actual-class sums.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter

namespace GinibreProducts.Limits.ActualFixedDefect
noncomputable section
attribute [local instance] Classical.propDecidable

open Ribbon Ribbon.ActualMapClass Estimates Tails UniformAssembly
open ActualModerateGraphSum ActualFixedGraphComparison DefectTruncation

private theorem eventuallyBoundedOn_of_eventually_eq
    {I X : Type*} {L : Filter I} {W : I → Set X} {f g : I → X → ℝ}
    (hEq : ∀ᶠ N in L, ∀ n ∈ W N, f N n = g N n)
    (hBound : EventuallyBoundedOn L W g) : EventuallyBoundedOn L W f := by
  obtain ⟨B, hB, hb⟩ := hBound
  refine ⟨B, hB, ?_⟩
  filter_upwards [hEq, hb] with N hN hN'
  intro n hn
  rw [hN n hn]
  exact hN' n hn

/-- A fixed positive original defect has matched comparison and both
uniform bounds once its sole unweighted reconstruction identity is known.
The identity is required only for positive factor counts and perimeters. -/
theorem actual_positive_defect_matched_bounds_of_count
    {K : ℕ → ℕ} (hK : sublinearFactors K) (s h : ℕ) (hh : 0 < h)
    (owner : ∀ E (q : Classes E s (E - h)),
      (presentation q).Pair × Bool ≃ Fin (2 * E))
    (d : ∀ E, Classes E s (E - h) → Fin s → ℕ)
    (S : ∀ E (q : Classes E s (E - h)),
      SideIncidence (Edge := (presentation q).Pair) (d E q))
    (hCount : ∀ (K : ℕ) (n : Fin s → ℕ), 0 < K → (∀ j, 0 < n j) →
      (connectedGraphDefectCount K n (h : ℤ) : ℝ) =
        fixedLiteralDefectCount s h owner d S K n)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n (h : ℤ))
      (fun N n => defectTerm N 1 (matchedPowers (K N) n) (h : ℤ)) ∧
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n (h : ℤ)) ∧
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N 1 (matchedPowers (K N) n) (h : ℤ)) := by
  obtain ⟨hClose, hBoundK, hBoundOne⟩ :=
    fixedLiteralDefectSector_matched_bounds hK s h hh owner d S hε hεM
  have hEqK : ∀ᶠ N in atTop, ∀ n ∈ tracePowerWindow K s ε M N,
      defectTerm N (K N) n (h : ℤ) =
        fixedLiteralDefectSector s h owner d S N (K N) n := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    intro n hn
    exact defectTerm_eq_fixedLiteralDefectSector_of_count s h owner d S N (K N) n
      (hCount (K N) n (hK.1 N hN) (fun j => (hn j).1))
  have hEqOne : ∀ᶠ N in atTop, ∀ n ∈ tracePowerWindow K s ε M N,
      defectTerm N 1 (matchedPowers (K N) n) (h : ℤ) =
        fixedLiteralDefectSector s h owner d S N 1 (matchedPowers (K N) n) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    intro n hn
    exact defectTerm_eq_fixedLiteralDefectSector_of_count s h owner d S N 1 _
      (hCount 1 _ Nat.zero_lt_one
        (fun j => matchedPower_pos (hK.1 N hN) (hn j).1))
  refine ⟨?_, eventuallyBoundedOn_of_eventually_eq hEqK hBoundK,
    eventuallyBoundedOn_of_eventually_eq hEqOne hBoundOne⟩
  intro δ hδ
  filter_upwards [hClose δ hδ, hEqK, hEqOne] with N hN hN' hN''
  intro n hn
  rw [hN' n hn, hN'' n hn]
  exact hN n hn

/-- One explicit size-independent constant bounds every positive moderate
original defect. Its input remains solely the unweighted count identity. -/
theorem eventuallyModerateDominated_of_counts
    {K : ℕ → ℕ} (hK : sublinearFactors K) (s : ℕ) (hs : 0 < s)
    (owner : ∀ h E (q : Classes E s (E - h)),
      (presentation q).Pair × Bool ≃ Fin (2 * E))
    (d : ∀ h E, Classes E s (E - h) → Fin s → ℕ)
    (S : ∀ h E (q : Classes E s (E - h)),
      SideIncidence (Edge := (presentation q).Pair) (d h E q))
    (hCount : ∀ (h K : ℕ) (n : Fin s → ℕ), 0 < h → 0 < K →
      (∀ j, 0 < n j) →
      (connectedGraphDefectCount K n (h : ℤ) : ℝ) =
        fixedLiteralDefectCount s h (owner h) (d h) (S h) K n)
    {ε M : ℝ} (hM : 0 < M) :
    EventuallyModerateDominated K s ε M
      (actualModerateSectorConstant (1 / (6 * (s : ℝ) * M))
        (literalSectorConstant s M) s) := by
  filter_upwards [eventually_gt_atTop 0] with N hN
  intro n hn z hz hzUpper
  have hzNat : 0 < z.toNat := by omega
  have hzCast : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (by omega)
  have hzModerate : z.toNat ≤ 6 * ∑ j, n j := by omega
  have hKN : 0 < K N := hK.1 N hN
  have hEq := defectTerm_eq_fixedLiteralDefectSector_of_count s z.toNat
    (owner z.toNat) (d z.toNat) (S z.toNat) N (K N) n
    (hCount z.toNat (K N) n hzNat hKN (fun j => (hn j).1))
  rw [hzCast] at hEq
  rw [hEq]
  exact fixedLiteralDefectSector_window_moderate_le hN hKN s z.toNat hs hzNat hM n hn
    hzModerate (owner z.toNat) (d z.toNat) (S z.toNat)

/-- The actual positive-defect image tails follow from the same count
identity, using the proved high-defect bound and moderate summability. -/
theorem uniformImageTails_of_counts
    {K : ℕ → ℕ} (hK : sublinearFactors K) (s : ℕ) (hs : 0 < s)
    (owner : ∀ h E (q : Classes E s (E - h)),
      (presentation q).Pair × Bool ≃ Fin (2 * E))
    (d : ∀ h E, Classes E s (E - h) → Fin s → ℕ)
    (S : ∀ h E (q : Classes E s (E - h)),
      SideIncidence (Edge := (presentation q).Pair) (d h E q))
    (hCount : ∀ (h K : ℕ) (n : Fin s → ℕ), 0 < h → 0 < K →
      (∀ j, 0 < n j) →
      (connectedGraphDefectCount K n (h : ℤ) : ℝ) =
        fixedLiteralDefectCount s h (owner h) (d h) (S h) K n)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) :
    UniformImageTails K s ε M := by
  have hM : 0 < M := hε.trans hεM
  have hc : 0 < 1 / (6 * (s : ℝ) * M) := by positivity
  have hC : 0 ≤ actualModerateSectorConstant (1 / (6 * (s : ℝ) * M))
      (literalSectorConstant s M) s :=
    (actualModerateSectorConstant_pos _ _ _ hc (le_max_left _ _)).le
  exact uniformImageTails_of_eventuallyModerateDominated hK hs hε hεM hC
    (eventuallyModerateDominated_of_counts hK s hs owner d S hCount hM)

end
end GinibreProducts.Limits.ActualFixedDefect
