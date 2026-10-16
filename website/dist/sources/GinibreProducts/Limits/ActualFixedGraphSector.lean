import GinibreProducts.Limits.LiteralFullSeries
import GinibreProducts.Limits.ActualModerateGraphSum
import GinibreProducts.Main.DefectTruncation

/-! The exact actual-class sector and its unweighted reconstruction boundary,
independently of the fixed-graph Riemann limit. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits.ActualFixedGraphComparison
noncomputable section
attribute [local instance] Classical.propDecidable

open Ribbon Ribbon.ActualMapClass Estimates
open ActualModerateGraphSum

local instance sectorClassFintype (E s V : ℕ) : Fintype (Classes E s V) :=
  Fintype.ofFinite _

local instance sectorRotationFintype {E s V : ℕ} (q : Classes E s V) :
    Fintype (presentation q).RotationOrbit := Fintype.ofFinite _

local instance sectorPairFintype {E s V : ℕ} (q : Classes E s V) :
    Fintype (presentation q).Pair := Fintype.ofFinite _

local instance sectorPairDecidableEq {E s V : ℕ} (q : Classes E s V) :
    DecidableEq (presentation q).Pair := Classical.decEq _

local instance sectorCornerFintype {E s V : ℕ} (q : Classes E s V) :
    Fintype ((presentation q).flagMap).Corner := Fintype.ofFinite _

/-- The literal fixed-defect sector, indexed by genuine reduced classes. -/
def fixedLiteralDefectSector (s h : ℕ)
    (owner : ∀ E (q : Classes E s (E - h)),
      (presentation q).Pair × Bool ≃ Fin (2 * E))
    (d : ∀ E, Classes E s (E - h) → Fin s → ℕ)
    (S : ∀ E (q : Classes E s (E - h)),
      SideIncidence (Edge := (presentation q).Pair) (d E q))
    (N K : ℕ) (n : Fin s → ℕ) : ℝ :=
  ∑ E ∈ Finset.Icc (h + 1) (3 * h), ∑ q : Classes E s (E - h),
    (N : ℝ) ^ (-(h : ℝ)) *
      literalFullGraphSector (presentation q) (owner E q) K (d E q) n (S E q)

/-- The same finite actual map-class sum before its common critical and
matrix-dimension normalization. -/
def fixedLiteralDefectCount (s h : ℕ)
    (owner : ∀ E (q : Classes E s (E - h)),
      (presentation q).Pair × Bool ≃ Fin (2 * E))
    (d : ∀ E, Classes E s (E - h) → Fin s → ℕ)
    (S : ∀ E (q : Classes E s (E - h)),
      SideIncidence (Edge := (presentation q).Pair) (d E q))
    (K : ℕ) (n : Fin s → ℕ) : ℝ :=
  ∑ E ∈ Finset.Icc (h + 1) (3 * h), ∑ q : Classes E s (E - h),
    literalUnsplitGraphCount (presentation q) (owner E q) K (d E q) n (S E q)

/-- Exact critical reweighting commutes with the actual finite class sum.
This identity assumes neither a count reconstruction nor an asymptotic. -/
theorem fixedLiteralDefectSector_eq_normalized_count (s h : ℕ)
    (owner : ∀ E (q : Classes E s (E - h)),
      (presentation q).Pair × Bool ≃ Fin (2 * E))
    (d : ∀ E, Classes E s (E - h) → Fin s → ℕ)
    (S : ∀ E (q : Classes E s (E - h)),
      SideIncidence (Edge := (presentation q).Pair) (d E q))
    (N K : ℕ) (n : Fin s → ℕ) :
    fixedLiteralDefectSector s h owner d S N K n =
      (lambda K)⁻¹ ^ (∑ f, n f) *
        (fixedLiteralDefectCount s h owner d S K n * (N : ℝ) ^ (-(h : ℝ))) := by
  unfold fixedLiteralDefectSector fixedLiteralDefectCount
  simp_rw [literalFullGraphSector_eq_lambda_normalized_count]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro E _
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- The reconstruction boundary is a single equality of unweighted counts.
The critical factor and the natural/integer dimension exponents are already
identified by proved algebra. -/
theorem defectTerm_eq_fixedLiteralDefectSector_of_count (s h : ℕ)
    (owner : ∀ E (q : Classes E s (E - h)),
      (presentation q).Pair × Bool ≃ Fin (2 * E))
    (d : ∀ E, Classes E s (E - h) → Fin s → ℕ)
    (S : ∀ E (q : Classes E s (E - h)),
      SideIncidence (Edge := (presentation q).Pair) (d E q))
    (N K : ℕ) (n : Fin s → ℕ)
    (hCount : (Ribbon.connectedGraphDefectCount K n (h : ℤ) : ℝ) =
      fixedLiteralDefectCount s h owner d S K n) :
    DefectTruncation.defectTerm N K n (h : ℤ) =
      fixedLiteralDefectSector s h owner d S N K n := by
  rw [fixedLiteralDefectSector_eq_normalized_count]
  simp only [DefectTruncation.defectTerm, hCount, zpow_neg, zpow_natCast,
    Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_natCast]

end
end GinibreProducts.Limits.ActualFixedGraphComparison
