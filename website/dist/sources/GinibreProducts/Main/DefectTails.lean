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
  let support := connectedGraphDefectImage K n
  let S := support.filter (fun h => (H : ℤ) < h)
  let W := defectTerm N K n
  let cast : ℕ ↪ ℤ := Nat.castEmbedding
  have htail (J : ℕ) : imageTail J N K n = ∑ h ∈ support.filter (fun h => (J : ℤ) < h), W h := by
    simp only [imageTail, Finset.mul_sum, support, W, defectTerm]
  have hlow : S.filter (fun h => h ≤ (p : ℤ)) ⊆ (Finset.Ioc H p).map cast := by
    intro h hh
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hh
    have hH := (Finset.mem_filter.mp hm).2
    refine Finset.mem_map.mpr ⟨h.toNat, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    change (h.toNat : ℤ) = h
    omega
  have hhigh : S.filter (fun h => ¬ h ≤ (p : ℤ)) ⊆ support.filter (fun h => (p : ℤ) < h) := by
    intro h hh
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, lt_of_not_ge hp⟩
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun h => h ≤ (p : ℤ)) W).symm
  change imageTail H N K n ≤ (∑ h ∈ Finset.Ioc H p, W (h : ℤ)) + imageTail p N K n
  rw [htail H, htail p, show support.filter (fun h => (H : ℤ) < h) = S from rfl, hsplit]
  apply add_le_add
  · simpa only [Finset.sum_map, cast, Nat.castEmbedding_apply] using
      (Finset.sum_le_sum_of_subset_of_nonneg (f := W) hlow
        (fun h _ _ => defectTerm_nonneg N K n h hK))
  · exact Finset.sum_le_sum_of_subset_of_nonneg hhigh (fun h _ _ => defectTerm_nonneg N K n h hK)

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
  obtain ⟨H, hH, hsmall⟩ := moderateMajorant_finite_tail hC s (half_pos hη)
  have hhigh := connectedGraphDefectImage_high_tail_uniformly_small
    hK hs hε hεM (half_pos hη)
  refine ⟨H, fun J hHJ => ?_⟩
  filter_upwards [hmoderate, hhigh, eventually_gt_atTop 0] with N hdom hhigh hN
  intro n hn
  let p := 6 * ∑ j, n j
  have hlow : (∑ h ∈ Finset.Ioc H p, defectTerm N (K N) n (h : ℤ)) < η / 2 := by
    apply lt_of_le_of_lt (Finset.sum_le_sum ?_) (hsmall _ (fun _ hh => (Finset.mem_Ioc.mp hh).1.le))
    intro h hh
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hh
    have hpos : (1 : ℤ) ≤ (h : ℤ) := by omega
    have hupper : (h : ℤ) ≤ ((6 * (∑ j, n j) : ℕ) : ℤ) := by exact_mod_cast hhi
    simpa only [Int.toNat_natCast] using hdom n hn (h : ℤ) hpos hupper
  have hhigh' : imageTail p N (K N) n < η / 2 := hhigh n hn
  have hKn := hK.1 N hN
  exact ((imageTail_antitone N (K N) n hKn hHJ).trans
    (imageTail_le_interval_add_high H N (K N) n hKn)).trans_lt (by linarith)

end
end GinibreProducts.DefectTruncation
