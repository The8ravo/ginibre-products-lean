import GinibreProducts.Series.TreeAllocations
import GinibreProducts.Series.TreeContour

/-!
# Finite forests of actual periodic colored contours

Each component stores its actual noncrossing side matching.  The root-cut
codomain below retains the fixed raw color phase of every gap.  No contour
decomposition or Fuss--Catalan count is assumed in this file.
-/

noncomputable section

namespace GinibreProducts.Series.TreeContour

open Finset PowerSeries

variable (K : ℕ) [NeZero K]

/-- The cardinal of the actual finite contour class. -/
def contourCount (phase : ZMod (2 * K)) (n : ℕ) :=
  Fintype.card (GinibreContour K phase n)

theorem contourCount_phase_independent (phase phase' : ZMod (2 * K)) (n : ℕ) :
    contourCount K phase n = contourCount K phase' n :=
  Fintype.card_congr (ginibreChangePhaseEquiv K phase phase' n)

@[simp] theorem contourCount_zero (phase : ZMod (2 * K)) :
    contourCount K phase 0 = 1 := by
  simpa only [contourCount, Nat.card_eq_fintype_card] using
    ginibreContour_card_zero K phase

/-- The cardinal series is defined from finite contour data, not coefficients. -/
def contourSeries : PowerSeries ℕ := PowerSeries.mk (contourCount K 0)

@[simp] theorem coeff_contourSeries (n : ℕ) :
    coeff n (contourSeries K) = contourCount K 0 n := by
  simp [contourSeries]

/-- Independently chosen actual colored contours in specified component slots. -/
abbrev ContourForest (d n : ℕ) (phase : Fin d → ZMod (2 * K)) :=
  Sigma fun a : Trees.SizeAllocation d n =>
    (i : Fin d) → GinibreContour K (phase i) (a.val i.val)

theorem card_contourForest (d n : ℕ) (phase : Fin d → ZMod (2 * K)) :
    Fintype.card (ContourForest K d n phase) =
      coeff n (contourSeries K ^ d) := by
  rw [Fintype.card_sigma, coeff_pow]
  simp only [Fintype.card_pi, coeff_contourSeries]
  calc
    (∑ a : Trees.SizeAllocation d n,
        ∏ i : Fin d, Fintype.card (GinibreContour K (phase i) (a.val i.val))) =
        ∑ a : Trees.SizeAllocation d n,
          ∏ i ∈ Finset.range d, contourCount K 0 (a.val i) := by
      apply Finset.sum_congr rfl
      intro a ha
      calc
        _ = ∏ i : Fin d, contourCount K 0 (a.val i.val) := by
          apply Finset.prod_congr rfl
          intro i hi
          exact contourCount_phase_independent K (phase i) 0 (a.val i.val)
        _ = _ := Fin.prod_univ_eq_prod_range (fun i => contourCount K 0 (a.val i)) d
    _ = _ := Finset.sum_coe_sort
      (Finset.finsuppAntidiag (Finset.range d) n)
      (fun a : ℕ →₀ ℕ => ∏ i ∈ Finset.range d, contourCount K 0 (a i))

/-- The same actual forest with its size tuple stored directly. -/
abbrev VectorContourForest (d n : ℕ) (phase : Fin d → ZMod (2 * K)) :=
  Sigma fun v : Trees.SizeVector d n =>
    (i : Fin d) → GinibreContour K (phase i) (v.val i)

/-- Changing the size-allocation representation preserves every component. -/
def contourForestEquivVector (d n : ℕ) (phase : Fin d → ZMod (2 * K)) :
    ContourForest K d n phase ≃ VectorContourForest K d n phase :=
  Equiv.sigmaCongr (Trees.sizeAllocationEquivVector d n) (fun _ => Equiv.refl _)

theorem card_vectorContourForest (d n : ℕ) (phase : Fin d → ZMod (2 * K)) :
    Fintype.card (VectorContourForest K d n phase) =
      coeff n (contourSeries K ^ d) := by
  rw [← Fintype.card_congr (contourForestEquivVector K d n phase)]
  exact card_contourForest K d n phase

/-- Raw phases of the `K+1` gaps after cutting the first ascending spine. -/
def rootGapPhase (j : Fin (K + 1)) : ZMod (2 * K) := ((K + j.val : ℕ) : ZMod (2 * K))

/-- The target finite carrier for the actual root-cut bijection. -/
abbrev RootContourForest (n : ℕ) := ContourForest K (K + 1) n (rootGapPhase K)

theorem card_rootContourForest (n : ℕ) :
    Fintype.card (RootContourForest K n) = coeff n (contourSeries K ^ (K + 1)) :=
  card_contourForest K (K + 1) n (rootGapPhase K)

end GinibreProducts.Series.TreeContour
