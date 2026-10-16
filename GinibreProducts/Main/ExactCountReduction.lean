import GinibreProducts.Main.ActualTreeComparison
import GinibreProducts.Main.ActualCycleComparison
import GinibreProducts.Limits.ActualFixedDefect

/-!
# Reduction of both Gaussian targets to exact finite reconstruction counts

The tree count and every analytic input are supplied by proved component
theorems. The only remaining inputs here are the exact original cycle
counts and the positive-defect count over actual marked map classes.
This is a conditional reduction, not an unconditional proof of either target.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter

namespace GinibreProducts.ExactCountReduction
noncomputable section
attribute [local instance] Classical.propDecidable

open Ribbon Ribbon.ActualMapClass Estimates UniformAssembly
open Limits.ActualModerateGraphSum Limits.ActualFixedGraphComparison
open DefectTruncation

local instance countClassFintype (E s V : ℕ) : Fintype (Classes E s V) :=
  Fintype.ofFinite _

local instance countRotationFintype {E s V : ℕ} (q : Classes E s V) :
    Fintype (presentation q).RotationOrbit := Fintype.ofFinite _

local instance countPairFintype {E s V : ℕ} (q : Classes E s V) :
    Fintype (presentation q).Pair := Fintype.ofFinite _

local instance countPairDecidableEq {E s V : ℕ} (q : Classes E s V) :
    DecidableEq (presentation q).Pair := Classical.decEq _

local instance countCornerFintype {E s V : ℕ} (q : Classes E s V) :
    Fintype (presentation q).flagMap.Corner := Fintype.ofFinite _

/-- Exact original positive-defect reconstruction data. The equality is
independent of matrix dimension and is required only for positive powers.
The class carrier and literal unsplit graph count are the actual definitions. -/
structure PositiveDefectCounts (s : ℕ) where
  cornerOwner : ∀ h E (q : Classes E s (E - h)),
    (presentation q).Pair × Bool ≃ Fin (2 * E)
  faceSizes : ∀ h E, Classes E s (E - h) → Fin s → ℕ
  sideIncidence : ∀ h E (q : Classes E s (E - h)),
    SideIncidence (Edge := (presentation q).Pair) (faceSizes h E q)
  count : ∀ (h K : ℕ) (n : Fin s → ℕ), 0 < h → 0 < K →
    (∀ j, 0 < n j) →
    (connectedGraphDefectCount K n (h : ℤ) : ℝ) =
      fixedLiteralDefectCount s h (cornerOwner h) (faceSizes h) (sideIncidence h) K n

section CycleCounts

variable
  (hOne : ∀ K n : ℕ, 0 < K → 0 < n →
    (connectedGraphDefectCount K (fun _ : Fin 1 => n) (0 : ℤ) : ℚ) =
      oneFaceCycleCoefficient K n)
  (hTwo : ∀ (K : ℕ) (n : Fin 2 → ℕ), 0 < K → (∀ j, 0 < n j) →
    (connectedGraphDefectCount K n (0 : ℤ) : ℚ) =
      twoFaceCycleCoefficient K (n 0) (n 1))

include hOne hTwo

/-- Each original integer defect has comparison and both bounds. The
exceptional tree sector is unconditional; only the exact finite cycle and
positive-defect reconstruction counts remain as inputs. -/
theorem fixedDefect_matched_bounds_of_counts
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    (C : PositiveDefectCounts s) {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M)
    (h : ℤ) (hh : -1 ≤ h) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n h)
      (fun N n => defectTerm N 1 (matchedPowers (K N) n) h) ∧
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n h) ∧
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N 1 (matchedPowers (K N) n) h) := by
  by_cases htree : h = -1
  · subst h
    exact ⟨ActualTreeComparison.defectTerm_neg_one_uniformlyCloseOn hK hs hε,
      ActualTreeComparison.defectTerm_neg_one_eventuallyBoundedOn hK hs hε,
      ActualTreeComparison.defectTerm_neg_one_matched_eventuallyBoundedOn hK hs hε⟩
  by_cases hcycle : h = 0
  · subst h
    exact ⟨ActualCycleComparison.defectTerm_zero_uniformlyCloseOn hOne hTwo hK hs hε,
      ActualCycleComparison.defectTerm_zero_eventuallyBoundedOn hOne hTwo hK hs hε,
      ActualCycleComparison.defectTerm_zero_matched_eventuallyBoundedOn hOne hTwo hK hs hε⟩
  have hpos : 0 < h := by omega
  have hnat : 0 < h.toNat := by omega
  have hcast : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hpos.le
  simpa only [hcast] using
    Limits.ActualFixedDefect.actual_positive_defect_matched_bounds_of_count hK s h.toNat hnat
      (C.cornerOwner h.toNat) (C.faceSizes h.toNat) (C.sideIncidence h.toNat)
      (fun k n hk hn => C.count h.toNat k n hnat hk hn) hε hεM

/-- Exact finite original counts imply the original mixed Gaussian
comparison on the full compact moving window. No analytic hypothesis is supplied. -/
theorem wishartComparisonUniform_of_exact_counts
    (counts : ∀ r : ℕ, 0 < r → PositiveDefectCounts r)
    {K : ℕ → ℕ} (hK : sublinearFactors K) (s : ℕ)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) :
    WishartComparisonUniform K s ε M := by
  apply DefectTruncation.wishartComparisonUniform_of_fixedDefects hK s hε
  · intro r hr hrs h hh
    exact (fixedDefect_matched_bounds_of_counts hOne hTwo hK hr (counts r hr)
      hε hεM.le h hh).1
  · intro r hr hrs h hh
    exact (fixedDefect_matched_bounds_of_counts hOne hTwo hK hr (counts r hr)
      hε hεM.le h hh).2.1
  · intro r hr hrs h hh
    exact (fixedDefect_matched_bounds_of_counts hOne hTwo hK hr (counts r hr)
      hε hεM.le h hh).2.2
  · intro r hr hrs
    let C := counts r hr
    exact Limits.ActualFixedDefect.uniformImageTails_of_counts hK r hr
      C.cornerOwner C.faceSizes C.sideIncidence C.count hε hεM
  · intro r hr hrs
    let C := counts r hr
    exact Limits.ActualFixedDefect.uniformImageTails_of_counts sublinearFactors_one r hr
      C.cornerOwner C.faceSizes C.sideIncidence C.count (half_pos hε) (by linarith)

/-- The full target still has only the exact finite reconstruction counts
as hypotheses. Supplying these counts is necessary for an unconditional proof. -/
theorem mainTheoremStatement_of_exact_counts
    (counts : ∀ r : ℕ, 0 < r → PositiveDefectCounts r) : MainTheoremStatement := by
  intro K hK s hs ε M hε hεM
  exact wishartComparisonUniform_of_exact_counts hOne hTwo counts hK s hε hεM

/-- The literal finite-supremum target follows from the same exact counts. -/
theorem mainSupremumStatement_of_exact_counts
    (counts : ∀ r : ℕ, 0 < r → PositiveDefectCounts r) : MainSupremumStatement :=
  mainTheoremStatement_iff_mainSupremumStatement.mp
    (mainTheoremStatement_of_exact_counts hOne hTwo counts)

end CycleCounts
end
end GinibreProducts.ExactCountReduction
