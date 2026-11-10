import GinibreProducts.Exceptional.CycleUniform
import GinibreProducts.Ribbon.CyclePruning
import GinibreProducts.Ribbon.TracePruning
import GinibreProducts.Main.DefectTruncation
import GinibreProducts.Main.ProfileComparison

/-!
# Actual cycle sectors from the two exact counting identities

The one-face and two-face original Wick-count identities are explicit
combinatorial hypotheses. The zero-defect cycle classification excludes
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
/-- The original zero-defect sector vanishes on at least three positive
faces, without a supplied cycle counting formula. -/
theorem defectTerm_zero_eq_zero_of_three_le_faces {s : ℕ}
    (N K : ℕ) (n : Fin s → ℕ) (hs : 3 ≤ s)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    defectTerm N K n 0 = 0 := by
  classical
  have hcount : connectedGraphDefectCount K n 0 = 0 := by
    rw [connectedGraphDefectCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro M _ hzero
    have hconn := traceGraph_connected_of_traceMatchingConnected K n M.1.1
      (by omega) (traceWordLength_pos_of_pos K n hK hn) M.1.2
    have hfaces : Nat.card (traceFlagMap K n M.1.1).Face = s := by
      simpa only [Nat.card_eq_fintype_card] using traceGraph_faceCount K n M.1.1 hK hn
    have hcycle := (traceFiniteOrientedRibbon K n M.1.1).zeroDefect_faceCard_eq_one_or_two
      hconn hzero
    change Nat.card (traceFlagMap K n M.1.1).Face = 1 ∨
      Nat.card (traceFlagMap K n M.1.1).Face = 2 at hcycle
    omega
  simp [defectTerm, hcount]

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
    oneFaceCycleTerm, hcount]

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
    twoFaceCycleTerm, hcount]

include hOne hTwo in
/-- Uniform convergence of the actual zero-defect sector, conditional only
on the two original finite counting identities above. -/
theorem defectTerm_zero_uniformlyCloseOn_profile
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n 0)
      (fun N n => cycleCriticalProfile s (normalizedPowers N (K N) n)) := by
  intro η hη
  by_cases hsone : s = 1
  · subst s
    filter_upwards [oneFaceCycleTerm_uniform_critical hK hε η hη,
      eventually_gt_atTop 0] with N herr hN n hn
    rw [defectTerm_zero_eq_oneFaceCycleTerm hOne N (K N) n
      (hK.1 N hN) (fun j => (hn j).1)]
    simpa [cycleCriticalProfile, Real.norm_eq_abs] using
      herr (n 0) (hn 0).1 (hn 0).2.1
  · by_cases hstwo : s = 2
    · subst s
      filter_upwards [twoFaceCycleTerm_uniform_critical hK hε η hη,
        eventually_gt_atTop 0] with N herr hN n hn
      rw [defectTerm_zero_eq_twoFaceCycleTerm hTwo N (K N) n
        (hK.1 N hN) (fun j => (hn j).1)]
      simpa [cycleCriticalProfile, normalizedPowers, Real.norm_eq_abs] using
        herr (n 0) (n 1) (hn 0).1 (hn 1).1 (hn 0).2.1 (hn 1).2.1
    · filter_upwards [eventually_gt_atTop 0] with N hN n hn
      rw [defectTerm_zero_eq_zero_of_three_le_faces N (K N) n (by omega)
        (hK.1 N hN) (fun j => (hn j).1)]
      simpa [cycleCriticalProfile, hsone, hstwo] using hη

include hOne hTwo in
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
    (defectTerm_zero_uniformlyCloseOn_profile hOne hTwo hK hs hε)
    (defectTerm_zero_uniformlyCloseOn_profile hOne hTwo sublinearFactors_one hs (half_pos hε))

end CountIdentities
end
end GinibreProducts.ActualCycleComparison
