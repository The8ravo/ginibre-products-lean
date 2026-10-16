import GinibreProducts.Exceptional.TreeUniform
import GinibreProducts.Ribbon.TraceTreeCounting
import GinibreProducts.Main.DefectTruncation
import GinibreProducts.Main.ProfileComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Actual tree sectors on matched moving windows

The original connected Wick tree count is Fuss--Catalan for one face and
zero for several positive faces. Its checked uniform asymptotic gives the
common continuous profile below. The matched floor estimate then compares
the actual defect minus one sectors and supplies bounds for both arrays.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter Topology

namespace GinibreProducts.ActualTreeComparison
noncomputable section

open DefectTruncation ProfileComparison UniformAssembly

/-- Exact identification of the original normalized tree sector. -/
theorem defectTerm_neg_one_eq_oneFaceTreeTerm {s : ℕ}
    (N K : ℕ) (hK : 0 < K) (n : Fin s → ℕ)
    (hs : 0 < s) (hn : ∀ j, 0 < n j) :
    defectTerm N K n (-1) =
      if s = 1 then oneFaceTreeTerm N K (∑ j, n j) else 0 := by
  letI : NeZero K := ⟨Nat.ne_of_gt hK⟩
  rw [defectTerm, Ribbon.connectedGraphDefectCount_tree_formula K n hs hn]
  by_cases hsone : s = 1
  · simp only [if_pos hsone, oneFaceTreeTerm,
      oneFaceTreeCoefficient_eq_fussCatalan, neg_neg, zpow_one]
    ring
  · simp [hsone]

/-- The common continuum profile of the actual tree sector. -/
def treeCriticalProfile (s : ℕ) (x : Fin s → ℝ) : ℝ :=
  if s = 1 then oneFaceTreeCriticalProfile (∑ j, x j) else 0

theorem continuousAt_oneFaceTreeCriticalProfile {x : ℝ} (hx : 0 < x) :
    ContinuousAt oneFaceTreeCriticalProfile x := by
  have hpow : ContinuousAt (fun y : ℝ => y ^ (3 / 2 : ℝ)) x :=
    Real.continuousAt_rpow_const x (3 / 2 : ℝ) (Or.inl hx.ne')
  have hden : ContinuousAt
      (fun y : ℝ => 2 * Real.sqrt Real.pi * y ^ (3 / 2 : ℝ)) x :=
    (continuousAt_const.mul continuousAt_const).mul hpow
  have hdenpos : 0 < 2 * Real.sqrt Real.pi * x ^ (3 / 2 : ℝ) := by positivity
  change ContinuousAt (fun y : ℝ =>
    1 / (2 * Real.sqrt Real.pi * y ^ (3 / 2 : ℝ))) x
  exact continuousAt_const.div hden hdenpos.ne'

theorem continuousOn_treeCriticalProfile (s : ℕ) :
    ContinuousOn (treeCriticalProfile s) (positiveTimes s) := by
  by_cases hsone : s = 1
  · subst s
    have heq : treeCriticalProfile 1 =
        (fun x : Fin 1 → ℝ => oneFaceTreeCriticalProfile (x 0)) := by
      funext x
      simp [treeCriticalProfile]
    rw [heq]
    intro x hx
    have hx0 : 0 < x 0 := hx 0
    have heval : ContinuousAt (fun y : Fin 1 → ℝ => y 0) x :=
      (continuous_apply 0).continuousAt
    have hprofile : ContinuousAt
        (fun y : Fin 1 → ℝ => oneFaceTreeCriticalProfile (y 0)) x :=
      ContinuousAt.comp' (f := fun y : Fin 1 → ℝ => y 0) (x := x)
        (continuousAt_oneFaceTreeCriticalProfile hx0) heval
    exact hprofile.continuousWithinAt
  · have heq : treeCriticalProfile s = (fun _ : Fin s → ℝ => 0) := by
      funext x
      simp [treeCriticalProfile, hsone]
    rw [heq]
    exact continuousOn_const

/-- The actual tree term converges uniformly to its common profile, with
no counting identity or analytic convergence assumption supplied. -/
theorem defectTerm_neg_one_uniformlyCloseOn_profile
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n (-1))
      (fun N n => treeCriticalProfile s (normalizedPowers N (K N) n)) := by
  by_cases hsone : s = 1
  · subst s
    intro η hη
    filter_upwards [oneFaceTreeTerm_uniform_critical hK hε η hη,
      eventually_gt_atTop 0] with N herr hN
    intro n hn
    rw [defectTerm_neg_one_eq_oneFaceTreeTerm N (K N) (hK.1 N hN) n hs
      (fun j => (hn j).1)]
    simpa [treeCriticalProfile, normalizedPowers, Real.norm_eq_abs] using
      herr (n 0) (hn 0).1 (hn 0).2.1
  · intro η hη
    filter_upwards [eventually_gt_atTop 0] with N hN
    intro n hn
    rw [defectTerm_neg_one_eq_oneFaceTreeTerm N (K N) (hK.1 N hN) n hs
      (fun j => (hn j).1)]
    simpa [treeCriticalProfile, hsone] using hη

/-- Compactness bounds the actual tree profile uniformly on every source
window; the upper endpoint may be arbitrary. -/
theorem treeCriticalProfile_eventuallyBoundedOn
    {K : ℕ → ℕ} {s : ℕ} {ε M : ℝ} (hε : 0 < ε) :
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => treeCriticalProfile s (normalizedPowers N (K N) n)) :=
  profile_eventuallyBoundedOn
    ((continuousOn_treeCriticalProfile s).mono (timeBox_subset_positiveTimes hε))

theorem treeCriticalProfile_matched_uniformlyCloseOn
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ}
    {ε M : ℝ} (hε : 0 < ε) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => treeCriticalProfile s (normalizedPowers N (K N) n))
      (fun N n => treeCriticalProfile s
        (normalizedPowers N 1 (matchedPowers (K N) n))) :=
  profile_matched_uniformlyCloseOn hK hε
    ((continuousOn_treeCriticalProfile s).mono
      (timeBox_subset_positiveTimes (half_pos hε)))

theorem defectTerm_neg_one_matched_uniformlyCloseOn_profile
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N 1 (matchedPowers (K N) n) (-1))
      (fun N n => treeCriticalProfile s
        (normalizedPowers N 1 (matchedPowers (K N) n))) := by
  intro η hη
  filter_upwards [defectTerm_neg_one_uniformlyCloseOn_profile
    (M := M + 1) sublinearFactors_one hs (half_pos hε) η hη,
    matchedPowers_eventually_powerWindow hK hε] with N herr hwindow
  intro n hn
  exact herr _ (hwindow n hn)

/-- The original varying-factor tree sector and the matched Wishart tree
sector are uniformly close on the full source moving window. -/
theorem defectTerm_neg_one_uniformlyCloseOn
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n (-1))
      (fun N n => defectTerm N 1 (matchedPowers (K N) n) (-1)) :=
  ((defectTerm_neg_one_uniformlyCloseOn_profile hK hs hε).trans
    (treeCriticalProfile_matched_uniformlyCloseOn hK hε)).trans
      (defectTerm_neg_one_matched_uniformlyCloseOn_profile hK hs hε).symm

theorem defectTerm_neg_one_eventuallyBoundedOn
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) :
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n (-1)) :=
  (defectTerm_neg_one_uniformlyCloseOn_profile hK hs hε).eventuallyBoundedOn
    (treeCriticalProfile_eventuallyBoundedOn hε)

theorem defectTerm_neg_one_matched_eventuallyBoundedOn
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) :
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N 1 (matchedPowers (K N) n) (-1)) :=
  (defectTerm_neg_one_uniformlyCloseOn hK hs hε).symm.eventuallyBoundedOn
    (defectTerm_neg_one_eventuallyBoundedOn hK hs hε)

end
end GinibreProducts.ActualTreeComparison
