import GinibreProducts.Exceptional.CycleUniform
import GinibreProducts.Ribbon.TraceEulerSupport
import GinibreProducts.Main.DefectTruncation
import GinibreProducts.Main.ProfileComparison

/-!
# Actual cycle sectors from the two exact counting identities

The one-face and two-face original Wick-count identities are explicit
combinatorial hypotheses. The Euler support theorem supplies zero for
three or more positive faces. All continuity, moving-window convergence,
matched-power comparison, and boundedness conclusions are derived here
from the checked arithmetic cycle limits.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter Topology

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
  by_cases hsone : s = 1
  · have heq : cycleCriticalProfile s = (fun _ : Fin s → ℝ => (1 / 4 : ℝ)) := by
      funext x
      simp [cycleCriticalProfile, hsone]
    rw [heq]
    exact continuousOn_const
  · by_cases hstwo : s = 2
    · subst s
      have heq : cycleCriticalProfile 2 =
          (fun x : Fin 2 → ℝ => twoFaceCycleCriticalProfile (x 0) (x 1)) := by
        funext x
        simp [cycleCriticalProfile]
      rw [heq]
      exact twoFaceCycleCriticalProfile_continuousOn
    · have heq : cycleCriticalProfile s = (fun _ : Fin s → ℝ => 0) := by
        funext x
        simp [cycleCriticalProfile, hsone, hstwo]
      rw [heq]
      exact continuousOn_const

/-- The original zero-defect sector vanishes on at least three positive
faces, without a supplied cycle counting formula. -/
theorem defectTerm_zero_eq_zero_of_three_le_faces {s : ℕ}
    (N K : ℕ) (n : Fin s → ℕ) (hs : 3 ≤ s)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    defectTerm N K n 0 = 0 := by
  simp [defectTerm,
    Ribbon.connectedGraphDefectCount_cycle_eq_zero_of_three_le_faces_euler K n hs hK hn]

section CountIdentities

variable
  (hOne : ∀ K n : ℕ, 0 < K → 0 < n →
    (Ribbon.connectedGraphDefectCount K (fun _ : Fin 1 => n) (0 : ℤ) : ℚ) =
      oneFaceCycleCoefficient K n)
  (hTwo : ∀ (K : ℕ) (n : Fin 2 → ℕ), 0 < K → (∀ j, 0 < n j) →
    (Ribbon.connectedGraphDefectCount K n (0 : ℤ) : ℚ) =
      twoFaceCycleCoefficient K (n 0) (n 1))

include hOne in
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
    exact_mod_cast hOne K (n 0) hK (hn 0)
  simp only [defectTerm, neg_zero, zpow_zero, mul_one, Fin.sum_univ_one,
    oneFaceCycleTerm]
  rw [hcount]

include hTwo in
/-- Exact transfer of the two-face rational count identity. Its coefficient
already contains the factor two from the two cycle orientations. -/
theorem defectTerm_zero_eq_twoFaceCycleTerm
    (N K : ℕ) (n : Fin 2 → ℕ) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    defectTerm N K n 0 = twoFaceCycleTerm K (n 0) (n 1) := by
  have hcount : (Ribbon.connectedGraphDefectCount K n 0 : ℝ) =
      (twoFaceCycleCoefficient K (n 0) (n 1) : ℝ) := by
    exact_mod_cast hTwo K n hK hn
  simp only [defectTerm, neg_zero, zpow_zero, mul_one, Fin.sum_univ_two,
    twoFaceCycleTerm]
  rw [hcount]

include hOne hTwo in
/-- Uniform convergence of the actual zero-defect sector, conditional only
on the two original finite counting identities above. -/
theorem defectTerm_zero_uniformlyCloseOn_profile
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n 0)
      (fun N n => cycleCriticalProfile s (normalizedPowers N (K N) n)) := by
  by_cases hsone : s = 1
  · subst s
    intro η hη
    filter_upwards [oneFaceCycleTerm_uniform_critical hK hε η hη,
      eventually_gt_atTop 0] with N herr hN
    intro n hn
    rw [defectTerm_zero_eq_oneFaceCycleTerm hOne N (K N) n
      (hK.1 N hN) (fun j => (hn j).1)]
    simpa [cycleCriticalProfile, Real.norm_eq_abs] using
      herr (n 0) (hn 0).1 (hn 0).2.1
  · by_cases hstwo : s = 2
    · subst s
      intro η hη
      filter_upwards [twoFaceCycleTerm_uniform_critical hK hε η hη,
        eventually_gt_atTop 0] with N herr hN
      intro n hn
      rw [defectTerm_zero_eq_twoFaceCycleTerm hTwo N (K N) n
        (hK.1 N hN) (fun j => (hn j).1)]
      simpa [cycleCriticalProfile, normalizedPowers, Real.norm_eq_abs] using
        herr (n 0) (n 1) (hn 0).1 (hn 1).1 (hn 0).2.1 (hn 1).2.1
    · intro η hη
      filter_upwards [eventually_gt_atTop 0] with N hN
      intro n hn
      rw [defectTerm_zero_eq_zero_of_three_le_faces N (K N) n (by omega)
        (hK.1 N hN) (fun j => (hn j).1)]
      simpa [cycleCriticalProfile, hsone, hstwo] using hη

theorem cycleCriticalProfile_eventuallyBoundedOn
    {K : ℕ → ℕ} {s : ℕ} {ε M : ℝ} (hε : 0 < ε) :
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => cycleCriticalProfile s (normalizedPowers N (K N) n)) :=
  profile_eventuallyBoundedOn
    ((continuousOn_cycleCriticalProfile s).mono (timeBox_subset_positiveTimes hε))

theorem cycleCriticalProfile_matched_uniformlyCloseOn
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ}
    {ε M : ℝ} (hε : 0 < ε) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => cycleCriticalProfile s (normalizedPowers N (K N) n))
      (fun N n => cycleCriticalProfile s
        (normalizedPowers N 1 (matchedPowers (K N) n))) :=
  profile_matched_uniformlyCloseOn hK hε
    ((continuousOn_cycleCriticalProfile s).mono
      (timeBox_subset_positiveTimes (half_pos hε)))

include hOne hTwo in
theorem defectTerm_zero_matched_uniformlyCloseOn_profile
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N 1 (matchedPowers (K N) n) 0)
      (fun N n => cycleCriticalProfile s
        (normalizedPowers N 1 (matchedPowers (K N) n))) := by
  intro η hη
  filter_upwards [defectTerm_zero_uniformlyCloseOn_profile hOne hTwo
    (M := M + 1) sublinearFactors_one hs (half_pos hε) η hη,
    matchedPowers_eventually_powerWindow hK hε] with N herr hwindow
  intro n hn
  exact herr _ (hwindow n hn)

include hOne hTwo in
/-- The actual varying-factor and matched one-factor cycle sectors are
uniformly close, assuming only the two exact original count identities. -/
theorem defectTerm_zero_uniformlyCloseOn
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n 0)
      (fun N n => defectTerm N 1 (matchedPowers (K N) n) 0) :=
  ((defectTerm_zero_uniformlyCloseOn_profile hOne hTwo hK hs hε).trans
    (cycleCriticalProfile_matched_uniformlyCloseOn hK hε)).trans
      (defectTerm_zero_matched_uniformlyCloseOn_profile hOne hTwo hK hs hε).symm

include hOne hTwo in
theorem defectTerm_zero_eventuallyBoundedOn
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) :
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n 0) :=
  (defectTerm_zero_uniformlyCloseOn_profile hOne hTwo hK hs hε).eventuallyBoundedOn
    (cycleCriticalProfile_eventuallyBoundedOn hε)

include hOne hTwo in
theorem defectTerm_zero_matched_eventuallyBoundedOn
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) :
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N 1 (matchedPowers (K N) n) 0) :=
  (defectTerm_zero_uniformlyCloseOn hOne hTwo hK hs hε).symm.eventuallyBoundedOn
    (defectTerm_zero_eventuallyBoundedOn hOne hTwo hK hs hε)

end CountIdentities
end
end GinibreProducts.ActualCycleComparison
