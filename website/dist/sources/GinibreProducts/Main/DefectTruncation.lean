import GinibreProducts.Ribbon.TraceWeightConnected
import GinibreProducts.Main.FullTraceTransfer
import GinibreProducts.Main.TargetEquivalence
import GinibreProducts.Model.MatchedWindow
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval

/-!
# Finite defect truncation of actual connected trace cumulants

The coefficients in this module count the actual compatible connected Wick
matchings.  A cutoff retains the tree and cycle sectors and positive defects
`1 ≤ h ≤ H`; its exact remainder is the actual finite image with `H < h`.
The algebraic identities require positive dimension, factor count, and trace
powers.  The comparison theorems explicitly assume fixed-defect comparison,
bounds, and uniformly small tails.  They assert no unproved graph estimate
and require no infinite limiting profile or continuity of such a profile.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter

namespace GinibreProducts.DefectTruncation
noncomputable section

open Ribbon UniformAssembly

/-- One exact normalized graph-defect sector of the actual connected cumulant. -/
def defectTerm {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) (h : ℤ) : ℝ :=
  (lambda K)⁻¹ ^ (∑ j, n j) *
    ((connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h))

/-- The actual tree and cycle sectors and every positive defect through `H`. -/
def lowCutoff {s : ℕ} (H N K : ℕ) (n : Fin s → ℕ) : ℝ :=
  (lambda K)⁻¹ ^ (∑ j, n j) *
    ((connectedGraphDefectCount K n (-1) : ℝ) * (N : ℝ) +
      (connectedGraphDefectCount K n 0 : ℝ) +
      ∑ h ∈ Finset.Icc 1 H,
        (connectedGraphDefectCount K n (h : ℤ) : ℝ) * (N : ℝ) ^ (-(h : ℤ)))

/-- The literal remaining finite defect image.  The threshold is strict. -/
def imageTail {s : ℕ} (H N K : ℕ) (n : Fin s → ℕ) : ℝ :=
  (lambda K)⁻¹ ^ (∑ j, n j) *
    ∑ h ∈ (connectedGraphDefectImage K n).filter (fun h => (H : ℤ) < h),
      (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h)

/-- Extending a defect sum beyond its actual image introduces only zeros. -/
theorem defectCount_eq_zero_of_not_mem_image {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    {h : ℤ} (hh : h ∉ connectedGraphDefectImage K n) :
    connectedGraphDefectCount K n h = 0 := by
  by_contra hzero
  exact hh ((connectedGraphDefectCount_pos_iff_mem_image K n h).mp
    (Nat.pos_of_ne_zero hzero))

theorem defectTerm_nonneg {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) (h : ℤ)
    (hK : 0 < K) : 0 ≤ defectTerm N K n h := by
  exact mul_nonneg (pow_nonneg (rho_pos hK).le _)
    (mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (Nat.cast_nonneg N) _))

theorem imageTail_nonneg {s : ℕ} (H N K : ℕ) (n : Fin s → ℕ)
    (hK : 0 < K) : 0 ≤ imageTail H N K n := by
  unfold imageTail
  apply mul_nonneg (pow_nonneg (rho_pos hK).le _)
  exact Finset.sum_nonneg fun h _ =>
    mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (Nat.cast_nonneg N) _)

/-- The same strict tail may be supplied by an estimate starting at `H + 1`. -/
theorem imageTail_eq_ge_succ {s : ℕ} (H N K : ℕ) (n : Fin s → ℕ) :
    imageTail H N K n =
      (lambda K)⁻¹ ^ (∑ j, n j) *
        ∑ h ∈ (connectedGraphDefectImage K n).filter
            (fun h => ((H + 1 : ℕ) : ℤ) ≤ h),
          (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h) := by
  unfold imageTail
  congr 2

theorem lowCutoff_eq_defectTerms {s : ℕ} (H N K : ℕ) (n : Fin s → ℕ) :
    lowCutoff H N K n = defectTerm N K n (-1) + defectTerm N K n 0 +
      ∑ h ∈ Finset.Icc 1 H, defectTerm N K n (h : ℤ) := by
  simp only [lowCutoff, defectTerm, mul_add, Finset.mul_sum, neg_neg,
    zpow_one, neg_zero, zpow_zero, mul_one]

theorem lowCutoff_nonneg {s : ℕ} (H N K : ℕ) (n : Fin s → ℕ)
    (hK : 0 < K) : 0 ≤ lowCutoff H N K n := by
  rw [lowCutoff_eq_defectTerms]
  exact add_nonneg (add_nonneg (defectTerm_nonneg N K n (-1) hK)
    (defectTerm_nonneg N K n 0 hK))
    (Finset.sum_nonneg fun h _ => defectTerm_nonneg N K n (h : ℤ) hK)

/-- Filling in absent low defects by zero gives the complete natural interval. -/
theorem lowPositiveSum_eq_natural_interval {s : ℕ} (H N K : ℕ) (n : Fin s → ℕ) :
    (∑ h ∈ (connectedGraphDefectImage K n).filter
        (fun h => 0 < h ∧ h ≤ (H : ℤ)),
      (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h)) =
      ∑ h ∈ Finset.Icc 1 H,
        (connectedGraphDefectCount K n (h : ℤ) : ℝ) * (N : ℝ) ^ (-(h : ℤ)) := by
  classical
  let F : ℤ → ℝ := fun h =>
    (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h)
  have hfill : (∑ h ∈ (connectedGraphDefectImage K n).filter
      (fun h => 0 < h ∧ h ≤ (H : ℤ)), F h) =
      ∑ h ∈ Finset.Icc (1 : ℤ) (H : ℤ), F h := by
    apply Finset.sum_subset
    · intro h hh
      obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hh
      exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
    · intro h hh hnot
      have himage : h ∉ connectedGraphDefectImage K n := by
        intro hm
        apply hnot
        have hb := Finset.mem_Icc.mp hh
        exact Finset.mem_filter.mpr ⟨hm, by omega, hb.2⟩
      simp only [F, defectCount_eq_zero_of_not_mem_image K n himage,
        Nat.cast_zero, zero_mul]
  change (∑ h ∈ (connectedGraphDefectImage K n).filter
    (fun h => 0 < h ∧ h ≤ (H : ℤ)), F h) =
      ∑ h ∈ Finset.Icc 1 H, F (h : ℤ)
  rw [hfill]
  apply Finset.sum_bij (fun h _ => h.toNat)
  · intro h hh
    simp only [Finset.mem_Icc] at hh ⊢
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_Icc] at ha hb
    omega
  · intro h hh
    refine ⟨(h : ℤ), ?_, by simp⟩
    simp only [Finset.mem_Icc] at hh ⊢
    omega
  · intro h hh
    have hb := Finset.mem_Icc.mp hh
    have heq : ((h.toNat : ℕ) : ℤ) = h := by omega
    rw [heq]

theorem positiveDefectSum_eq_low_add_tail {s : ℕ}
    (H N K : ℕ) (n : Fin s → ℕ) :
    (∑ h ∈ (connectedGraphDefectImage K n).filter (fun h => 0 < h),
      (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h)) =
      (∑ h ∈ Finset.Icc 1 H,
        (connectedGraphDefectCount K n (h : ℤ) : ℝ) * (N : ℝ) ^ (-(h : ℤ))) +
      ∑ h ∈ (connectedGraphDefectImage K n).filter (fun h => (H : ℤ) < h),
        (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h) := by
  classical
  let S := (connectedGraphDefectImage K n).filter (fun h => 0 < h)
  let F : ℤ → ℝ := fun h =>
    (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h)
  have hlow : S.filter (fun h => h ≤ (H : ℤ)) =
      (connectedGraphDefectImage K n).filter (fun h => 0 < h ∧ h ≤ (H : ℤ)) := by
    ext h
    simp [S, and_assoc]
  have hhigh : S.filter (fun h => ¬ h ≤ (H : ℤ)) =
      (connectedGraphDefectImage K n).filter (fun h => (H : ℤ) < h) := by
    ext h
    simp only [S, Finset.mem_filter, not_le]
    constructor
    · rintro ⟨⟨hm, _⟩, hh⟩
      exact ⟨hm, hh⟩
    · rintro ⟨hm, hh⟩
      exact ⟨⟨hm, (Int.natCast_nonneg H).trans_lt hh⟩, hh⟩
  have hsplit := (Finset.sum_filter_add_sum_filter_not S
    (fun h => h ≤ (H : ℤ)) F).symm
  rw [hlow, hhigh] at hsplit
  exact hsplit.trans (congrArg (fun t : ℝ => t +
    ∑ h ∈ (connectedGraphDefectImage K n).filter (fun h => (H : ℤ) < h), F h)
      (lowPositiveSum_eq_natural_interval H N K n))

/-- The original Gaussian connected Wick sum is exactly its finite cutoff
plus the literal high-defect image. -/
theorem traceConnectedSum_eq_lowCutoff_add_imageTail {s : ℕ}
    (H N K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hN : 0 < N) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    Cumulants.traceConnectedSum N K n Finset.univ =
      lowCutoff H N K n + imageTail H N K n := by
  have hu : (Finset.univ : Finset (Fin s)).Nonempty :=
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  rw [← Cumulants.jointCumulant_traceSubsetMoment_eq_connectedSum N K n Finset.univ hu,
    jointCumulant_eq_tree_cycle_positive_defects N K n hs hN hK hn,
    positiveDefectSum_eq_low_add_tail H N K n]
  simp only [lowCutoff, imageTail]
  ring

theorem traceConnectedSum_sub_lowCutoff_eq_imageTail {s : ℕ}
    (H N K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hN : 0 < N) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    Cumulants.traceConnectedSum N K n Finset.univ - lowCutoff H N K n =
      imageTail H N K n := by
  rw [traceConnectedSum_eq_lowCutoff_add_imageTail H N K n hs hN hK hn]
  abel

theorem norm_traceConnectedSum_sub_lowCutoff {s : ℕ}
    (H N K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hN : 0 < N) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    ‖Cumulants.traceConnectedSum N K n Finset.univ - lowCutoff H N K n‖ =
      imageTail H N K n := by
  rw [traceConnectedSum_sub_lowCutoff_eq_imageTail H N K n hs hN hK hn,
    Real.norm_eq_abs, abs_of_nonneg (imageTail_nonneg H N K n hK)]

theorem lowCutoff_le_traceConnectedSum {s : ℕ}
    (H N K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hN : 0 < N) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    lowCutoff H N K n ≤ Cumulants.traceConnectedSum N K n Finset.univ := by
  rw [traceConnectedSum_eq_lowCutoff_add_imageTail H N K n hs hN hK hn]
  exact le_add_of_nonneg_right (imageTail_nonneg H N K n hK)

theorem imageTail_antitone {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) (hK : 0 < K) :
    Antitone (fun H => imageTail H N K n) := by
  intro H J hHJ
  unfold imageTail
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (rho_pos hK).le _)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro h hh
    obtain ⟨hm, hj⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr ⟨hm, by omega⟩
  · intro h _ _
    exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (Nat.cast_nonneg N) _)

/-! The remaining declarations are explicitly conditional analytic assembly. -/

/-- Eventual uniform smallness of the actual image tails for every sufficiently
large fixed cutoff.  The dimension threshold may depend on the cutoff. -/
def UniformImageTails (K : ℕ → ℕ) (s : ℕ) (ε M : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ H₀ : ℕ, ∀ H ≥ H₀,
    ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n → imageTail H N (K N) n < η

private theorem eventuallyBoundedOn_add {I X : Type*} {L : Filter I}
    {W : I → Set X} {f g : I → X → ℝ}
    (hf : EventuallyBoundedOn L W f) (hg : EventuallyBoundedOn L W g) :
    EventuallyBoundedOn L W (fun N n => f N n + g N n) := by
  obtain ⟨B, hB, hb⟩ := hf
  obtain ⟨C, hC, hc⟩ := hg
  refine ⟨B + C, add_nonneg hB hC, ?_⟩
  filter_upwards [hb, hc] with N hN hN'
  intro n hn
  exact (norm_add_le _ _).trans (add_le_add (hN n hn) (hN' n hn))

private theorem eventuallyBoundedOn_finset_sum {I X D : Type*} {L : Filter I}
    {W : I → Set X} (S : Finset D) (a : D → I → X → ℝ)
    (ha : ∀ h ∈ S, EventuallyBoundedOn L W (a h)) :
    EventuallyBoundedOn L W (fun N n => ∑ h ∈ S, a h N n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨0, le_rfl, Filter.Eventually.of_forall ?_⟩
      intro N n hn
      simp
  | @insert h S hh ih =>
      have hhead := ha h (Finset.mem_insert_self h S)
      have hrest := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hh] using eventuallyBoundedOn_add hhead hrest

theorem lowCutoff_uniformlyCloseOn_of_fixedDefects
    {K : ℕ → ℕ} {s : ℕ} {ε M : ℝ}
    (hfixed : ∀ h : ℤ, -1 ≤ h →
      UniformlyCloseOn atTop (tracePowerWindow K s ε M)
        (fun N n => defectTerm N (K N) n h)
        (fun N n => defectTerm N 1 (matchedPowers (K N) n) h)) (H : ℕ) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => lowCutoff H N (K N) n)
      (fun N n => lowCutoff H N 1 (matchedPowers (K N) n)) := by
  have hsum := uniformlyCloseOn_finset_sum (Finset.Icc 1 H)
    (fun h N n => defectTerm N (K N) n (h : ℤ))
    (fun h N n => defectTerm N 1 (matchedPowers (K N) n) (h : ℤ))
    (fun h _ => hfixed (h : ℤ) (by omega))
  simpa only [lowCutoff_eq_defectTerms] using
    ((hfixed (-1) (by omega)).add (hfixed 0 (by omega))).add hsum

theorem lowCutoff_eventuallyBoundedOn_of_fixedDefects
    {K : ℕ → ℕ} {s : ℕ} {ε M : ℝ}
    (hfixed : ∀ h : ℤ, -1 ≤ h →
      EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
        (fun N n => defectTerm N (K N) n h)) (H : ℕ) :
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => lowCutoff H N (K N) n) := by
  have hsum := eventuallyBoundedOn_finset_sum (Finset.Icc 1 H)
    (fun h N n => defectTerm N (K N) n (h : ℤ))
    (fun h _ => hfixed (h : ℤ) (by omega))
  simpa only [lowCutoff_eq_defectTerms] using eventuallyBoundedOn_add
    (eventuallyBoundedOn_add (hfixed (-1) (by omega)) (hfixed 0 (by omega))) hsum

theorem lowCutoff_matched_eventuallyBoundedOn_of_fixedDefects
    {K : ℕ → ℕ} {s : ℕ} {ε M : ℝ}
    (hfixed : ∀ h : ℤ, -1 ≤ h →
      EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
        (fun N n => defectTerm N 1 (matchedPowers (K N) n) h)) (H : ℕ) :
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => lowCutoff H N 1 (matchedPowers (K N) n)) := by
  have hsum := eventuallyBoundedOn_finset_sum (Finset.Icc 1 H)
    (fun h N n => defectTerm N 1 (matchedPowers (K N) n) (h : ℤ))
    (fun h _ => hfixed (h : ℤ) (by omega))
  simpa only [lowCutoff_eq_defectTerms] using eventuallyBoundedOn_add
    (eventuallyBoundedOn_add (hfixed (-1) (by omega)) (hfixed 0 (by omega))) hsum

/-- Fixed finite-cutoff comparison and separate actual image tails compare
the full connected Gaussian trace sums. -/
theorem fullConnected_uniformlyCloseOn_of_truncations
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε)
    (hfinite : ∀ H : ℕ, UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => lowCutoff H N (K N) n)
      (fun N n => lowCutoff H N 1 (matchedPowers (K N) n)))
    (htailK : UniformImageTails K s ε M)
    (htailOne : UniformImageTails (fun _ => 1) s (ε / 2) (M + 1)) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => Cumulants.traceConnectedSum N (K N) n Finset.univ)
      (fun N n => Cumulants.traceConnectedSum N 1
        (matchedPowers (K N) n) Finset.univ) := by
  apply uniformlyCloseOn_of_separate_truncations
    (fun H N n => lowCutoff H N (K N) n)
    (fun H N n => lowCutoff H N 1 (matchedPowers (K N) n)) hfinite
  · intro η hη
    obtain ⟨H₀, hH₀⟩ := htailK η hη
    refine ⟨H₀, fun H hH => ?_⟩
    filter_upwards [hH₀ H hH, eventually_gt_atTop 0] with N htail hN
    intro n hn
    rw [norm_traceConnectedSum_sub_lowCutoff H N (K N) n hs hN
      (hK.1 N hN) (fun j => (hn j).1)]
    exact htail n hn
  · intro η hη
    obtain ⟨H₀, hH₀⟩ := htailOne η hη
    refine ⟨H₀, fun H hH => ?_⟩
    filter_upwards [hH₀ H hH, matchedPowers_eventually_powerWindow hK hε,
      eventually_gt_atTop 0] with N htail hwindow hN
    intro n hn
    have hw := hwindow n hn
    rw [norm_traceConnectedSum_sub_lowCutoff H N 1 (matchedPowers (K N) n)
      hs hN Nat.zero_lt_one (fun j => (hw j).1)]
    exact htail _ hw

/-- One bounded fixed cutoff and a unit tail estimate bound the full family. -/
theorem fullConnected_eventuallyBoundedOn_of_truncations
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s) {ε M : ℝ}
    (hfinite : ∀ H : ℕ, EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => lowCutoff H N (K N) n))
    (htail : UniformImageTails K s ε M) :
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => Cumulants.traceConnectedSum N (K N) n Finset.univ) := by
  obtain ⟨H, hH⟩ := htail 1 zero_lt_one
  obtain ⟨C, hC, hbound⟩ := hfinite H
  refine ⟨1 + C, by positivity, ?_⟩
  filter_upwards [hH H le_rfl, hbound, eventually_gt_atTop 0] with N htail hbound hN
  intro n hn
  have he := norm_traceConnectedSum_sub_lowCutoff H N (K N) n hs hN
    (hK.1 N hN) (fun j => (hn j).1)
  have htail' : ‖Cumulants.traceConnectedSum N (K N) n Finset.univ -
      lowCutoff H N (K N) n‖ ≤ 1 := by rw [he]; exact (htail n hn).le
  calc
    ‖Cumulants.traceConnectedSum N (K N) n Finset.univ‖ ≤
        ‖Cumulants.traceConnectedSum N (K N) n Finset.univ - lowCutoff H N (K N) n‖ +
          ‖lowCutoff H N (K N) n‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (Cumulants.traceConnectedSum N (K N) n Finset.univ - lowCutoff H N (K N) n)
        (lowCutoff H N (K N) n)
    _ ≤ 1 + C := add_le_add htail' (hbound n hn)

theorem fullConnected_matched_eventuallyBoundedOn_of_truncations
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε)
    (hfinite : ∀ H : ℕ, EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => lowCutoff H N 1 (matchedPowers (K N) n)))
    (htail : UniformImageTails (fun _ => 1) s (ε / 2) (M + 1)) :
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => Cumulants.traceConnectedSum N 1
        (matchedPowers (K N) n) Finset.univ) := by
  obtain ⟨H, hH⟩ := htail 1 zero_lt_one
  obtain ⟨C, hC, hbound⟩ := hfinite H
  refine ⟨1 + C, by positivity, ?_⟩
  filter_upwards [hH H le_rfl, hbound, matchedPowers_eventually_powerWindow hK hε,
    eventually_gt_atTop 0] with N htail hbound hwindow hN
  intro n hn
  have hw := hwindow n hn
  have he := norm_traceConnectedSum_sub_lowCutoff H N 1 (matchedPowers (K N) n)
    hs hN Nat.zero_lt_one (fun j => (hw j).1)
  have htail' : ‖Cumulants.traceConnectedSum N 1 (matchedPowers (K N) n) Finset.univ -
      lowCutoff H N 1 (matchedPowers (K N) n)‖ ≤ 1 := by
    rw [he]
    exact (htail _ hw).le
  calc
    ‖Cumulants.traceConnectedSum N 1 (matchedPowers (K N) n) Finset.univ‖ ≤
        ‖Cumulants.traceConnectedSum N 1 (matchedPowers (K N) n) Finset.univ -
          lowCutoff H N 1 (matchedPowers (K N) n)‖ +
          ‖lowCutoff H N 1 (matchedPowers (K N) n)‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (Cumulants.traceConnectedSum N 1 (matchedPowers (K N) n) Finset.univ -
          lowCutoff H N 1 (matchedPowers (K N) n))
        (lowCutoff H N 1 (matchedPowers (K N) n))
    _ ≤ 1 + C := add_le_add htail' (hbound n hn)

/-- Direct finite-defect assembly for the actual moments.  Its remaining
analytic inputs concern individual exact defect sectors and actual tails. -/
theorem wishartComparisonUniform_of_fixedDefects
    {K : ℕ → ℕ} (hK : sublinearFactors K) (s : ℕ) {ε M : ℝ} (hε : 0 < ε)
    (hclose : ∀ r : ℕ, 0 < r → r ≤ s → ∀ h : ℤ, -1 ≤ h →
      UniformlyCloseOn atTop (tracePowerWindow K r ε M)
        (fun N n => defectTerm N (K N) n h)
        (fun N n => defectTerm N 1 (matchedPowers (K N) n) h))
    (hboundK : ∀ r : ℕ, 0 < r → r ≤ s → ∀ h : ℤ, -1 ≤ h →
      EventuallyBoundedOn atTop (tracePowerWindow K r ε M)
        (fun N n => defectTerm N (K N) n h))
    (hboundOne : ∀ r : ℕ, 0 < r → r ≤ s → ∀ h : ℤ, -1 ≤ h →
      EventuallyBoundedOn atTop (tracePowerWindow K r ε M)
        (fun N n => defectTerm N 1 (matchedPowers (K N) n) h))
    (htailK : ∀ r : ℕ, 0 < r → r ≤ s → UniformImageTails K r ε M)
    (htailOne : ∀ r : ℕ, 0 < r → r ≤ s →
      UniformImageTails (fun _ => 1) r (ε / 2) (M + 1)) :
    WishartComparisonUniform K s ε M := by
  apply wishartComparisonUniform_of_fullConnectedSums K s ε M
  · intro r hr hrs
    exact fullConnected_uniformlyCloseOn_of_truncations hK hr hε
      (lowCutoff_uniformlyCloseOn_of_fixedDefects (hclose r hr hrs))
      (htailK r hr hrs) (htailOne r hr hrs)
  · intro r hr hrs
    exact fullConnected_eventuallyBoundedOn_of_truncations hK hr
      (lowCutoff_eventuallyBoundedOn_of_fixedDefects (hboundK r hr hrs))
      (htailK r hr hrs)
  · intro r hr hrs
    exact fullConnected_matched_eventuallyBoundedOn_of_truncations hK hr hε
      (lowCutoff_matched_eventuallyBoundedOn_of_fixedDefects (hboundOne r hr hrs))
      (htailOne r hr hrs)

theorem supremum_tendsto_zero_of_fixedDefects
    {K : ℕ → ℕ} (hK : sublinearFactors K) (s : ℕ) {ε M : ℝ} (hε : 0 < ε)
    (hclose : ∀ r : ℕ, 0 < r → r ≤ s → ∀ h : ℤ, -1 ≤ h →
      UniformlyCloseOn atTop (tracePowerWindow K r ε M)
        (fun N n => defectTerm N (K N) n h)
        (fun N n => defectTerm N 1 (matchedPowers (K N) n) h))
    (hboundK : ∀ r : ℕ, 0 < r → r ≤ s → ∀ h : ℤ, -1 ≤ h →
      EventuallyBoundedOn atTop (tracePowerWindow K r ε M)
        (fun N n => defectTerm N (K N) n h))
    (hboundOne : ∀ r : ℕ, 0 < r → r ≤ s → ∀ h : ℤ, -1 ≤ h →
      EventuallyBoundedOn atTop (tracePowerWindow K r ε M)
        (fun N n => defectTerm N 1 (matchedPowers (K N) n) h))
    (htailK : ∀ r : ℕ, 0 < r → r ≤ s → UniformImageTails K r ε M)
    (htailOne : ∀ r : ℕ, 0 < r → r ≤ s →
      UniformImageTails (fun _ => 1) r (ε / 2) (M + 1)) :
    Tendsto (fun N : ℕ => uniformErrorSup (s := s) N (K N) ε M) atTop (nhds 0) :=
  (wishartComparisonUniform_iff_supremum_of_sublinear hK s ε M).mp
    (wishartComparisonUniform_of_fixedDefects hK s hε
      hclose hboundK hboundOne htailK htailOne)

end
end GinibreProducts.DefectTruncation
