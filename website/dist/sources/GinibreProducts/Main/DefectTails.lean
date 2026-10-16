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

/-- The literal normalized moderate part of the actual defect image. -/
def moderateImageTail {s : ℕ} (H N K : ℕ) (n : Fin s → ℕ) : ℝ :=
  (lambda K)⁻¹ ^ (∑ j, n j) *
    ∑ h ∈ (connectedGraphDefectImage K n).filter
        (fun h => (H : ℤ) < h ∧ h ≤ ((6 * (∑ j, n j) : ℕ) : ℤ)),
      (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h)

/-- Exact finite-image splitting retains both strict lower thresholds. -/
theorem imageTail_eq_moderate_add_filteredHigh {s : ℕ}
    (H N K : ℕ) (n : Fin s → ℕ) :
    imageTail H N K n = moderateImageTail H N K n +
      (lambda K)⁻¹ ^ (∑ j, n j) *
        ∑ h ∈ (connectedGraphDefectImage K n).filter
            (fun h => (H : ℤ) < h ∧ ((6 * (∑ j, n j) : ℕ) : ℤ) < h),
          (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h) := by
  classical
  let S := (connectedGraphDefectImage K n).filter (fun h => (H : ℤ) < h)
  let F : ℤ → ℝ := fun h =>
    (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h)
  have hlo : S.filter (fun h => h ≤ ((6 * (∑ j, n j) : ℕ) : ℤ)) =
      (connectedGraphDefectImage K n).filter
        (fun h => (H : ℤ) < h ∧ h ≤ ((6 * (∑ j, n j) : ℕ) : ℤ)) := by
    ext h
    simp [S, and_assoc]
  have hhi : S.filter (fun h => ¬ h ≤ ((6 * (∑ j, n j) : ℕ) : ℤ)) =
      (connectedGraphDefectImage K n).filter
        (fun h => (H : ℤ) < h ∧ ((6 * (∑ j, n j) : ℕ) : ℤ) < h) := by
    ext h
    simp [S, and_assoc, not_le]
  have hsplit := (Finset.sum_filter_add_sum_filter_not S
    (fun h => h ≤ ((6 * (∑ j, n j) : ℕ) : ℤ)) F).symm
  rw [hlo, hhi] at hsplit
  unfold imageTail moderateImageTail
  change (lambda K)⁻¹ ^ (∑ j, n j) * (∑ h ∈ S, F h) = _
  rw [hsplit, mul_add]

/-- Discarding the cutoff restriction in the high part only increases the
tail, because every actual normalized defect term is nonnegative. -/
theorem imageTail_le_moderate_add_high {s : ℕ}
    (H N K : ℕ) (n : Fin s → ℕ) (hK : 0 < K) :
    imageTail H N K n ≤ moderateImageTail H N K n +
      imageTail (6 * (∑ j, n j)) N K n := by
  rw [imageTail_eq_moderate_add_filteredHigh]
  refine add_le_add le_rfl ?_
  unfold imageTail
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (rho_pos hK).le _)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro h hh
    obtain ⟨hm, _, hhi⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr ⟨hm, hhi⟩
  · intro h _ _
    exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (Nat.cast_nonneg N) _)

/-- Above a positive natural cutoff, `toNat` is injective on the actual
integer defect support and preserves the literal normalized coefficient. -/
theorem moderateImageTail_eq_sum_toNat {s : ℕ}
    (H N K : ℕ) (n : Fin s → ℕ) (hH : 1 ≤ H) :
    moderateImageTail H N K n =
      ∑ h ∈ ((connectedGraphDefectImage K n).filter
          (fun h => (H : ℤ) < h ∧ h ≤ ((6 * (∑ j, n j) : ℕ) : ℤ))).image Int.toNat,
        defectTerm N K n (h : ℤ) := by
  classical
  let S := (connectedGraphDefectImage K n).filter
    (fun h => (H : ℤ) < h ∧ h ≤ ((6 * (∑ j, n j) : ℕ) : ℤ))
  have hcast (h : ℤ) (hh : h ∈ S) : ((h.toNat : ℕ) : ℤ) = h := by
    have hlo := (Finset.mem_filter.mp hh).2.1
    have hHpos : (0 : ℤ) < H := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hH)
    exact Int.toNat_of_nonneg (hHpos.trans hlo).le
  have hinj : Set.InjOn Int.toNat S := by
    intro h hh k hk heq
    have hh' := hcast h hh
    have hk' := hcast k hk
    omega
  unfold moderateImageTail
  rw [Finset.mul_sum]
  change (∑ h ∈ S, defectTerm N K n h) =
    ∑ h ∈ S.image Int.toNat, defectTerm N K n (h : ℤ)
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro h hh
  rw [hcast h hh]

/-- The remaining concrete analytic input: a single constant controls every
actual moderate coefficient, uniformly in dimension and admissible powers. -/
def EventuallyModerateDominated (K : ℕ → ℕ) (s : ℕ) (ε M C : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ,
    powerWindow N (K N) ε M n → ∀ h : ℤ,
      1 ≤ h → h ≤ ((6 * (∑ j, n j) : ℕ) : ℤ) →
        defectTerm N (K N) n h ≤ moderateMajorant C s h.toNat

/-- Finite numerical summability gives a fixed cutoff for the actual
moderate image, assuming only pointwise coefficient domination. -/
theorem moderateImageTail_uniformly_small_of_dominated
    {K : ℕ → ℕ} {s : ℕ} {ε M C : ℝ} (hC : 0 ≤ C)
    (hmoderate : EventuallyModerateDominated K s ε M C)
    {η : ℝ} (hη : 0 < η) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n → moderateImageTail H N (K N) n < η := by
  classical
  obtain ⟨H, hH, htail⟩ := moderateMajorant_dominated_finite_tail hC s hη
  refine ⟨H, hH, ?_⟩
  filter_upwards [hmoderate] with N hdom
  intro n hn
  let S := (connectedGraphDefectImage (K N) n).filter
    (fun h => (H : ℤ) < h ∧ h ≤ ((6 * (∑ j, n j) : ℕ) : ℤ))
  let t : Finset ℕ := S.image Int.toNat
  have hsupport : ∀ h ∈ t, H ≤ h := by
    intro h hh
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hh
    have hlo := (Finset.mem_filter.mp hk).2.1
    omega
  have hbound : ∀ h ∈ t,
      defectTerm N (K N) n (h : ℤ) ≤ moderateMajorant C s h := by
    intro h hh
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hk
    have hkpos : 1 ≤ k := by omega
    have hcast : ((k.toNat : ℕ) : ℤ) = k := by omega
    rw [hcast]
    exact hdom n hn k hkpos hhi
  rw [moderateImageTail_eq_sum_toNat H N (K N) n hH]
  exact htail (fun h => defectTerm N (K N) n (h : ℤ)) t hsupport hbound

/-- The actual high-defect theorem and a pointwise moderate bound give the
literal uniform image-tail input needed by finite defect truncation.  The
moderate bound still requires identification with the reconstructed maps. -/
theorem uniformImageTails_of_eventuallyModerateDominated
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M C : ℝ} (hε : 0 < ε) (hεM : ε < M) (hC : 0 ≤ C)
    (hmoderate : EventuallyModerateDominated K s ε M C) :
    UniformImageTails K s ε M := by
  intro η hη
  obtain ⟨H, _, hlow⟩ := moderateImageTail_uniformly_small_of_dominated hC hmoderate
    (half_pos hη)
  have hhigh := connectedGraphDefectImage_high_tail_uniformly_small
    hK hs hε hεM (half_pos hη)
  refine ⟨H, fun J hHJ => ?_⟩
  filter_upwards [hlow, hhigh, eventually_gt_atTop 0] with N hlow hhigh hN
  intro n hn
  have hKn := hK.1 N hN
  have hlow' := hlow n hn
  have hhigh' : imageTail (6 * (∑ j, n j)) N (K N) n < η / 2 := hhigh n hn
  have hsmall : imageTail H N (K N) n < η :=
    (imageTail_le_moderate_add_high H N (K N) n hKn).trans_lt
      (by linarith)
  exact ((imageTail_antitone N (K N) n hKn) hHJ).trans_lt hsmall

end
end GinibreProducts.DefectTruncation
