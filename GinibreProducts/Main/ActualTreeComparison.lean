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
  · simp only [if_pos hsone, oneFaceTreeTerm, neg_neg, zpow_one]
    ring
  · simp [hsone]

/-- The common continuum profile of the actual tree sector. -/
def treeCriticalProfile (s : ℕ) (x : Fin s → ℝ) : ℝ :=
  if s = 1 then oneFaceTreeCriticalProfile (∑ j, x j) else 0

theorem continuousAt_oneFaceTreeCriticalProfile {x : ℝ} (hx : 0 < x) :
    ContinuousAt oneFaceTreeCriticalProfile x := by
  unfold oneFaceTreeCriticalProfile
  fun_prop (disch := first | positivity | exact Or.inl hx.ne')

theorem continuousOn_treeCriticalProfile (s : ℕ) :
    ContinuousOn (treeCriticalProfile s) (positiveTimes s) := by
  unfold treeCriticalProfile
  by_cases hsone : s = 1
  · subst s
    simp only [Fin.sum_univ_one]
    intro x hx
    exact ((continuousAt_oneFaceTreeCriticalProfile (hx 0)).comp'
      (f := fun y : Fin 1 → ℝ => y 0) (x := x)
      (continuous_apply 0).continuousAt).continuousWithinAt
  · simp only [if_neg hsone]
    exact continuousOn_const

/-- The actual tree term converges uniformly to its common profile, with
no counting identity or analytic convergence assumption supplied. -/
theorem defectTerm_neg_one_uniformlyCloseOn_profile
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n (-1))
      (fun N n => treeCriticalProfile s (normalizedPowers N (K N) n)) := by
  intro η hη
  by_cases hsone : s = 1
  · subst s
    filter_upwards [oneFaceTreeTerm_uniform_critical hK hε η hη,
      eventually_gt_atTop 0] with N herr hN n hn
    rw [defectTerm_neg_one_eq_oneFaceTreeTerm N (K N) (hK.1 N hN) n hs
      (fun j => (hn j).1)]
    simpa [treeCriticalProfile, normalizedPowers, Real.norm_eq_abs] using
      herr (n 0) (hn 0).1 (hn 0).2.1
  · filter_upwards [eventually_gt_atTop 0] with N hN n hn
    rw [defectTerm_neg_one_eq_oneFaceTreeTerm N (K N) (hK.1 N hN) n hs
      (fun j => (hn j).1)]
    simpa [treeCriticalProfile, hsone] using hη

/-- Compactness bounds the actual tree profile uniformly on every source
window; the upper endpoint may be arbitrary. -/
theorem defectTerm_neg_one_matched_bounds
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n (-1))
      (fun N n => defectTerm N 1 (matchedPowers (K N) n) (-1)) ∧
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n (-1)) :=
  profile_matched_bounds (T := fun N K n => defectTerm N K n (-1)) hK hε
    (continuousOn_treeCriticalProfile s)
    (defectTerm_neg_one_uniformlyCloseOn_profile hK hs hε)
    (defectTerm_neg_one_uniformlyCloseOn_profile sublinearFactors_one hs (half_pos hε))

end
end GinibreProducts.ActualTreeComparison
