import GinibreProducts.Ribbon.TraceClassFibrePresentation
import GinibreProducts.Limits.ActualMapSideIncidence
import GinibreProducts.Main.ExactCountReduction

/-!
# The actual finite class partition and the canonical literal count sum

The original coefficient is partitioned by actual marked reduced classes.
The index of this partition is exactly the finite edge/class index of the
literal fixed-defect count. No automorphism or analytic factor is inserted.
The final reduction has the explicit per-class finite cardinality as input;
the actual reconstruction must supply that identity.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits.ActualClassCountSum
noncomputable section
attribute [local instance] Classical.propDecidable

open Ribbon Ribbon.ActualMapClass TracePositiveClassFibre
open ActualModerateGraphSum ActualFixedGraphComparison

local instance classFintype (E s V : ℕ) : Fintype (Classes E s V) :=
  Fintype.ofFinite _

local instance rotationFintype {E s V : ℕ} (q : Classes E s V) :
    Fintype (presentation q).RotationOrbit := Fintype.ofFinite _

local instance pairFintype {E s V : ℕ} (q : Classes E s V) :
    Fintype (presentation q).Pair := Fintype.ofFinite _

local instance pairDecidableEq {E s V : ℕ} (q : Classes E s V) :
    DecidableEq (presentation q).Pair := Classical.decEq _

local instance cornerFintype {E s V : ℕ} (q : Classes E s V) :
    Fintype (presentation q).flagMap.Corner := Fintype.ofFinite _

/-- The actual selected presentation with its constructed marked side data. -/
def literalClassWeight {s h : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (q : ClassIndex s h) : ℝ :=
  literalUnsplitGraphCount (presentation q.2) (markedSideData q.2).cornerOwner K
    (markedSideData q.2).d n (markedSideData q.2).incidence

/-- Regrouping by the intrinsic edge count gives exactly the canonical
literal graph-class sum. -/
theorem sum_literalClassWeight {s h : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    (∑ q : ClassIndex s h, literalClassWeight K n q) =
      fixedLiteralDefectCount s h
        (fun _ q => (markedSideData q).cornerOwner)
        (fun _ q => (markedSideData q).d)
        (fun _ q => (markedSideData q).incidence) K n := by
  let t : Finset (ClassIndex s h) :=
    (Finset.univ : Finset (Finset.Icc (h + 1) (3 * h))).sigma
      (fun E => (Finset.univ : Finset (Classes E.val s (E.val - h))))
  calc
    (∑ q : ClassIndex s h, literalClassWeight K n q) =
        ∑ q ∈ t, literalClassWeight K n q := by
      apply Finset.sum_congr
      · ext q
        rcases q with ⟨E, q⟩
        simp [t]
      · intro _ _
        rfl
    _ = ∑ E : Finset.Icc (h + 1) (3 * h),
        ∑ q : Classes E.val s (E.val - h),
          literalClassWeight K n ⟨E, q⟩ := Finset.sum_sigma _ _ _
    _ = _ := Finset.sum_coe_sort (Finset.Icc (h + 1) (3 * h))
      (fun E => ∑ q : Classes E s (E - h),
        literalUnsplitGraphCount (presentation q) (markedSideData q).cornerOwner K
          (markedSideData q).d n (markedSideData q).incidence)

/-- Adding the unique marked representative chart does not change any
summand of the original Wick coefficient. -/
theorem connectedGraphDefectCount_eq_sum_presented
    {s K h : ℕ} {n : Fin s → ℕ}
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j, 0 < n j) (hh : 0 < h) :
    (connectedGraphDefectCount K n (h : ℤ) : ℝ) =
      ∑ q : ClassIndex s h, (Nat.card (PresentedMatching hs hK hn hh q) : ℝ) := by
  rw [connectedGraphDefectCount_eq_sum_classFibres hs hK hn hh, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun q _ =>
    congrArg (Nat.cast : ℕ → ℝ) (card_fibre_eq_card_presented hs hK hn hh q))

/-- The only input is the actual unweighted cardinality of each original
class fibre. All charts and the finite outer sum are constructed. -/
theorem count_eq_fixedLiteralDefectCount_of_presented
    {s K h : ℕ} {n : Fin s → ℕ}
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j, 0 < n j) (hh : 0 < h)
    (hcounts : ∀ q : ClassIndex s h,
      (Nat.card (PresentedMatching hs hK hn hh q) : ℝ) = literalClassWeight K n q) :
    (connectedGraphDefectCount K n (h : ℤ) : ℝ) =
      fixedLiteralDefectCount s h
        (fun _ q => (markedSideData q).cornerOwner)
        (fun _ q => (markedSideData q).d)
        (fun _ q => (markedSideData q).incidence) K n := by
  rw [connectedGraphDefectCount_eq_sum_presented hs hK hn hh]
  simp_rw [hcounts]
  exact sum_literalClassWeight K n

/-- Canonical assembly of the finite counts required by the analytic
comparison. The per-class reconstruction cardinality remains explicit. -/
def positiveDefectCounts_of_presented {s : ℕ} (hs : 0 < s)
    (hcounts : ∀ (h K : ℕ) (n : Fin s → ℕ) (hh : 0 < h) (hK : 0 < K)
      (hn : ∀ j, 0 < n j) (q : ClassIndex s h),
      (Nat.card (PresentedMatching hs hK hn hh q) : ℝ) = literalClassWeight K n q) :
    ExactCountReduction.PositiveDefectCounts s where
  cornerOwner := fun _ _ q => (markedSideData q).cornerOwner
  faceSizes := fun _ _ q => (markedSideData q).d
  sideIncidence := fun _ _ q => (markedSideData q).incidence
  count h K n hh hK hn :=
    count_eq_fixedLiteralDefectCount_of_presented hs hK hn hh
      (hcounts h K n hh hK hn)

end
end GinibreProducts.Limits.ActualClassCountSum
