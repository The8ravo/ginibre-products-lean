import GinibreProducts.Exceptional.ActualCycleCounts
import GinibreProducts.Exceptional.TreeUniform
import GinibreProducts.Ribbon.TraceTreeCounting
import GinibreProducts.Main.DefectTruncation
import GinibreProducts.Main.ProfileComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import GinibreProducts.Exceptional.CycleUniform
import GinibreProducts.Ribbon.TracePruning

/-!
# Exceptional Wick sectors on matched windows

The defect-minus-one and zero-defect sectors use the exact tree and cycle
counts. Their continuous profiles give uniform comparison and bounds.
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
  filter_upwards [oneFaceTreeTerm_uniform_critical hK hε η hη,
    eventually_gt_atTop 0] with N herr hN n hn
  rw [defectTerm_neg_one_eq_oneFaceTreeTerm N (K N) (hK.1 N hN) n hs
    (fun j => (hn j).1)]
  by_cases hsone : s = 1
  · subst s
    simpa [treeCriticalProfile, normalizedPowers, Real.norm_eq_abs] using
      herr (n 0) (hn 0).1 (hn 0).2.1
  · simpa [treeCriticalProfile, hsone] using hη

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

namespace GinibreProducts.ActualCycleComparison
noncomputable section

open DefectTruncation ProfileComparison UniformAssembly

/-- The common critical cycle profile, with the two-face multiplicity
already included in `twoFaceCycleCriticalProfile`. -/
def cycleCriticalProfile (s : ℕ) (x : Fin s → ℝ) : ℝ :=
  if s = 1 then (1 / 4 : ℝ)
  else if h : s = 2 then
    twoFaceCycleCriticalProfile (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
  else 0

theorem continuousOn_cycleCriticalProfile (s : ℕ) :
    ContinuousOn (cycleCriticalProfile s) (positiveTimes s) := by
  unfold cycleCriticalProfile
  by_cases hsone : s = 1
  · simp only [if_pos hsone]
    exact continuousOn_const
  · by_cases hstwo : s = 2
    · subst s
      exact twoFaceCycleCriticalProfile_continuousOn
    · simp only [if_neg hsone, dif_neg hstwo]
      exact continuousOn_const

open Ribbon in
/-- The zero-defect sector vanishes when there are at least three positive faces. -/
theorem defectTerm_zero_eq_zero_of_three_le_faces {s : ℕ}
    (N K : ℕ) (n : Fin s → ℕ) (hs : 3 ≤ s)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    defectTerm N K n 0 = 0 := by
  classical
  letI : NeZero K := ⟨hK.ne'⟩
  letI := ActualMapClass.isEmpty_retainedMapIndex_zero_of_three_le hs
  have hcount : (connectedGraphDefectCount K n 0 : ℝ) = 0 := by
    simpa using RetainedTracePacket.connectedGraphDefectCount_eq_sum_endpointDiagramCounts
      (h := 0) (by omega : 0 < s) n hK hn
  simp [defectTerm, hcount]

/-- Exact transfer of the one-face rational count identity to the actual
normalized real defect term. -/
theorem defectTerm_zero_eq_oneFaceCycleTerm
    (N K : ℕ) (n : Fin 1 → ℕ) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    defectTerm N K n 0 = oneFaceCycleTerm K (n 0) := by
  have hnconst : n = (fun _ : Fin 1 => n 0) :=
    funext fun j => congrArg n (Subsingleton.elim j 0)
  have hcount : (Ribbon.connectedGraphDefectCount K n 0 : ℝ) =
      (oneFaceCycleCoefficient K (n 0) : ℝ) := by
    rw [hnconst]
    exact_mod_cast ActualCycleCounts.oneFaceCycleCount K (n 0) hK (hn 0)
  simp only [defectTerm, neg_zero, zpow_zero, mul_one, Fin.sum_univ_one,
    oneFaceCycleTerm, hcount]

/-- Exact transfer of the two-face rational count identity. Its coefficient
already contains the factor two from the two cycle orientations. -/
theorem defectTerm_zero_eq_twoFaceCycleTerm
    (N K : ℕ) (n : Fin 2 → ℕ) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    defectTerm N K n 0 = twoFaceCycleTerm K (n 0) (n 1) := by
  have hcount : (Ribbon.connectedGraphDefectCount K n 0 : ℝ) =
      (twoFaceCycleCoefficient K (n 0) (n 1) : ℝ) := by
    exact_mod_cast ActualCycleCounts.twoFaceCycleCount K n hK hn
  simp only [defectTerm, neg_zero, zpow_zero, mul_one, Fin.sum_univ_two,
    twoFaceCycleTerm, hcount]

/-- Uniform convergence of the actual zero-defect sector to the cycle profile. -/
theorem defectTerm_zero_uniformlyCloseOn_profile
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n 0)
      (fun N n => cycleCriticalProfile s (normalizedPowers N (K N) n)) := by
  intro η hη
  filter_upwards [oneFaceCycleTerm_uniform_critical hK hε η hη,
    twoFaceCycleTerm_uniform_critical hK hε η hη, eventually_gt_atTop 0]
    with N hone htwo hN n hn
  have hKN := hK.1 N hN
  by_cases hsone : s = 1
  · subst s
    rw [defectTerm_zero_eq_oneFaceCycleTerm N (K N) n hKN (fun j => (hn j).1)]
    simpa [cycleCriticalProfile, Real.norm_eq_abs] using hone (n 0) (hn 0).1 (hn 0).2.1
  by_cases hstwo : s = 2
  · subst s
    rw [defectTerm_zero_eq_twoFaceCycleTerm N (K N) n hKN (fun j => (hn j).1)]
    simpa [cycleCriticalProfile, normalizedPowers, Real.norm_eq_abs] using
      htwo (n 0) (n 1) (hn 0).1 (hn 1).1 (hn 0).2.1 (hn 1).2.1
  rw [defectTerm_zero_eq_zero_of_three_le_faces N (K N) n (by omega) hKN
    (fun j => (hn j).1)]
  simpa [cycleCriticalProfile, hsone, hstwo] using hη

theorem defectTerm_zero_matched_bounds
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n 0)
      (fun N n => defectTerm N 1 (matchedPowers (K N) n) 0) ∧
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n 0) :=
  profile_matched_bounds (T := fun N K n => defectTerm N K n 0) hK hε
    (continuousOn_cycleCriticalProfile s)
    (defectTerm_zero_uniformlyCloseOn_profile hK hs hε)
    (defectTerm_zero_uniformlyCloseOn_profile sublinearFactors_one hs (half_pos hε))

end
end GinibreProducts.ActualCycleComparison
