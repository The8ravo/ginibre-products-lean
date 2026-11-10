import GinibreProducts.Series.PartialContourGluing
import GinibreProducts.Series.FussCoefficients

/-!
# Counting actual periodic noncrossing contours

The literal root cut gives the Fuss--Catalan equation by counting the
independent contour choices in its ordered gaps.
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

/-- The series of actual finite contour counts. -/
def contourSeries : PowerSeries ℕ := PowerSeries.mk (contourCount K 0)

@[simp] theorem coeff_contourSeries (n : ℕ) :
    coeff n (contourSeries K) = contourCount K 0 n := by
  simp [contourSeries]

private abbrev SizeVector (d n : ℕ) := {v : Fin d → ℕ // (∑ i, v i) = n}

private def sizeVectorEquiv (d n : ℕ) :
    (finsuppAntidiag (univ : Finset (Fin d)) n) ≃ SizeVector d n :=
  Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun _ => by
    simp [mem_finsuppAntidiag]

instance (d n : ℕ) : Fintype (SizeVector d n) :=
  Fintype.ofEquiv _ (sizeVectorEquiv d n)

/-- Choose an independent actual contour in each of the prescribed phases. -/
abbrev VectorContourForest (d n : ℕ) (phase : Fin d → ZMod (2 * K)) :=
  Sigma fun v : SizeVector d n => (i : Fin d) → GinibreContour K (phase i) (v.val i)

theorem card_vectorContourForest (d n : ℕ) (phase : Fin d → ZMod (2 * K)) :
    Fintype.card (VectorContourForest K d n phase) =
      coeff n (contourSeries K ^ d) := by
  have hcoeff := coeff_prod (fun _ : Fin d => contourSeries K) n univ
  rw [prod_const, card_univ, Fintype.card_fin, ← sum_coe_sort] at hcoeff
  rw [Fintype.card_sigma, hcoeff]
  simp only [Fintype.card_pi, coeff_contourSeries]
  change (∑ v : SizeVector d n, ∏ i : Fin d, contourCount K (phase i) (v.val i)) =
    ∑ a : finsuppAntidiag (univ : Finset (Fin d)) n,
      ∏ i : Fin d, contourCount K 0 (a.val i)
  exact Fintype.sum_equiv (sizeVectorEquiv d n).symm
    (fun v => ∏ i, contourCount K (phase i) (v.val i))
    (fun a => ∏ i, contourCount K 0 (a.val i))
    (fun v => prod_congr rfl fun i _ => contourCount_phase_independent K (phase i) 0 (v.val i))

/-- A positive full contour is a partial contour with the entire ascending spine. -/
def contourRootEquiv (n : ℕ) :
    GinibreContour K 0 (n + 1) ≃ RawPartialContourForest K K (K : ZMod (2 * K)) n := by
  have hlen : 2 * K * (n + 1) = 2 * K + 2 * K * n := by
    rw [Nat.mul_succ, Nat.add_comm]
  have hspine : PartialSpineWord K K 0 (K : ZMod (2 * K)) := by
    simpa using upperPartialSpineWord K 0 (Nat.zero_le K)
  exact (partialFullContourEquiv K 0 (n + 1)).symm.trans
    ((Equiv.cast (congrArg (PartialGinibreContour K 0) hlen)).trans
      (partialSpineEquiv hspine))

/-- The root cut gives the coefficient recurrence for the actual counts. -/
theorem contourCount_succ (n : ℕ) :
    contourCount K 0 (n + 1) = coeff n (contourSeries K ^ (K + 1)) :=
  (Fintype.card_congr (contourRootEquiv K n)).trans
    (card_vectorContourForest K (K + 1) n fun j => (K : ZMod (2 * K)) + j.val)

theorem contourSeries_equation :
    contourSeries K = 1 + X * contourSeries K ^ (K + 1) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_contourSeries, map_add, coeff_one,
      Nat.succ_ne_zero, if_false, zero_add, coeff_succ_X_mul]
    exact contourCount_succ K n

theorem contourSeries_eq_fussCatalanSeries :
    contourSeries K = fussCatalanSeries K :=
  fussCatalanSeries_equation_unique K (contourSeries_equation K)
    (fussCatalanSeries_equation K)

theorem contourCount_eq_fussCatalanCoefficient (phase : ZMod (2 * K)) (n : ℕ) :
    contourCount K phase n = fussCatalanCoefficient K n := by
  rw [contourCount_phase_independent K phase 0 n]
  simpa only [coeff_contourSeries, coeff_fussCatalanSeries] using
    congrArg (coeff n) (contourSeries_eq_fussCatalanSeries K)

theorem contourCount_closed (phase : ZMod (2 * K)) (n : ℕ) :
    contourCount K phase n = Nat.choose ((K + 1) * n) n / (K * n + 1) := by
  rw [contourCount_eq_fussCatalanCoefficient, fussCatalanCoefficient_closed]

end GinibreProducts.Series.TreeContour
