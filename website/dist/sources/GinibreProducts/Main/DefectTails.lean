import GinibreProducts.Main.DefectTruncation
import GinibreProducts.Tails.ModerateTail
import GinibreProducts.Tails.ConnectedUniformTail

/-!
# Actual image tails from a moderate-defect pointwise bound

The exact finite defect image is split at `6p`, where `p` is the total trace
power.  The proved high-defect estimate controls the upper part.  Summability
of the numerical moderate majorant controls the lower part after a fixed
cutoff.  The only remaining analytic input is an eventual, uniform pointwise
bound for the actual normalized moderate-defect coefficient.  No whole-tail
estimate or graph reconstruction identity is assumed here.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter

namespace GinibreProducts.DefectTruncation
noncomputable section

open Ribbon Tails

/-- Fill the moderate interval with nonnegative defect terms and use the full
high-defect tail. -/
private theorem imageTail_le_interval_add_high {s : ℕ} (H N K : ℕ)
    (n : Fin s → ℕ) (hK : 0 < K) :
    imageTail H N K n ≤
      (∑ h ∈ Finset.Ioc H (6 * (∑ j, n j)), defectTerm N K n (h : ℤ)) +
        imageTail (6 * (∑ j, n j)) N K n := by
  classical
  let p := 6 * ∑ j, n j
  let S := (connectedGraphDefectImage K n).filter (fun h => (H : ℤ) < h)
  let W := defectTerm N K n
  change imageTail H N K n ≤ (∑ h ∈ Finset.Ioc H p, W (h : ℤ)) + imageTail p N K n
  simp only [imageTail, Finset.mul_sum]
  change (∑ h ∈ S, W h) ≤ (∑ h ∈ Finset.Ioc H p, W (h : ℤ)) +
    ∑ h ∈ (connectedGraphDefectImage K n).filter (fun h => (p : ℤ) < h), W h
  rw [← Finset.sum_filter_add_sum_filter_not S (fun h => h ≤ (p : ℤ)) W]
  have hn h : 0 ≤ W h := defectTerm_nonneg N K n h hK
  apply add_le_add
  · change _ ≤ ∑ h ∈ Finset.Ioc H p, W ((Nat.castEmbedding : ℕ ↪ ℤ) h)
    rw [← Finset.sum_map]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun h _ _ => hn h
    intro h hh
    simp only [S, Finset.mem_filter, Finset.mem_map, Finset.mem_Ioc,
      Nat.castEmbedding_apply] at hh ⊢
    exact ⟨h.toNat, ⟨by omega, by omega⟩, by omega⟩
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun h _ _ => hn h
    intro h
    simp only [S, Finset.mem_filter, not_le]
    tauto

/-- The remaining concrete analytic input: a single constant controls every
actual moderate coefficient, uniformly in dimension and admissible powers. -/
def EventuallyModerateDominated (K : ℕ → ℕ) (s : ℕ) (ε M C : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ,
    powerWindow N (K N) ε M n → ∀ h : ℤ,
      1 ≤ h → h ≤ ((6 * (∑ j, n j) : ℕ) : ℤ) →
        defectTerm N (K N) n h ≤ moderateMajorant C s h.toNat

/-- The actual high-defect theorem and a pointwise moderate bound give the
literal uniform image-tail input needed by finite defect truncation.  The
moderate bound still requires identification with the reconstructed maps. -/
theorem uniformImageTails_of_eventuallyModerateDominated
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M C : ℝ} (hε : 0 < ε) (hεM : ε < M) (hC : 0 ≤ C)
    (hmoderate : EventuallyModerateDominated K s ε M C) :
    UniformImageTails K s ε M := by
  intro η hη
  obtain ⟨H, _, hsmall⟩ := moderateMajorant_finite_tail hC s (half_pos hη)
  have hhigh := connectedGraphDefectImage_high_tail_uniformly_small
    hK hs hε hεM (half_pos hη)
  refine ⟨H, fun J hHJ => ?_⟩
  filter_upwards [hmoderate, hhigh, eventually_gt_atTop 0] with N hdom hhigh hN
  intro n hn
  let p := 6 * ∑ j, n j
  have hlow : (∑ h ∈ Finset.Ioc J p, defectTerm N (K N) n (h : ℤ)) < η / 2 := by
    apply lt_of_le_of_lt (Finset.sum_le_sum ?_)
      (hsmall _ fun _ hh => hHJ.trans (Finset.mem_Ioc.mp hh).1.le)
    intro h hh
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hh
    simpa only [Int.toNat_natCast] using hdom n hn (h : ℤ) (by omega) (by exact_mod_cast hhi)
  have hlarge : imageTail p N (K N) n < η / 2 := hhigh n hn
  exact (imageTail_le_interval_add_high J N (K N) n (hK.1 N hN)).trans_lt (by linarith)

end
end GinibreProducts.DefectTruncation
