import GinibreProducts.Model.Definitions
import GinibreProducts.Probability.WickMatching
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-! The real-coordinate Wick formula needed for real Ginibre entries.
Repeated coordinate labels are allowed, and every perfect matching appears.
No opposite-orientation restriction from complex Ginibre is imposed. -/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace GinibreProducts.Probability
noncomputable section

/-- The coefficient vector selecting one standard real coordinate. -/
def coordinateCoefficient {Coord : Type*} [DecidableEq Coord] (c : Coord) :
    Coord → ℂ := fun d => if d = c then 1 else 0

@[simp] theorem finiteGaussianLinearForm_coordinateCoefficient
    {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
    (c : Coord) (w : FiniteGaussianSample Coord) :
    finiteGaussianLinearForm (coordinateCoefficient c) w = (w c : ℂ) := by
  simp [finiteGaussianLinearForm, coordinateCoefficient, ite_mul]

@[simp] theorem gaussianBilinearCovariance_coordinateCoefficient
    {Coord : Type*} [Fintype Coord] [DecidableEq Coord] (c d : Coord) :
    gaussianBilinearCovariance (coordinateCoefficient c) (coordinateCoefficient d) =
      if c = d then 1 else 0 := by
  simp [gaussianBilinearCovariance, coordinateCoefficient, eq_comm]

/-- A real Wick pairing contributes one equality constraint for each pair.
The strict order selects one slot from each pair, so factors are not squared. -/
def realCoordinateMatchingWeight
    {Coord Slot : Type*} [DecidableEq Coord] [Fintype Slot] [LinearOrder Slot]
    (c : Slot → Coord) (M : PerfectMatching Slot) : ℝ :=
  ∏ t : Slot,
    if t < M.partner t then
      (if c t = c (M.partner t) then 1 else 0) else 1

theorem ofReal_realCoordinateMatchingWeight
    {Coord Slot : Type*} [DecidableEq Coord] [Fintype Slot] [LinearOrder Slot]
    (c : Slot → Coord) (M : PerfectMatching Slot) :
    (realCoordinateMatchingWeight c M : ℂ) =
      WickMatching.orderedMatchingWeight
        (fun u v : Slot => if c u = c v then (1 : ℂ) else 0) id M := by
  unfold realCoordinateMatchingWeight WickMatching.orderedMatchingWeight
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro t _
  simp only [id_eq]
  split_ifs <;> rfl

/-- Transport the actual linear-form Wick theorem to any finite ordered
slot type. The matching weight is independent of the transport order. -/
theorem integral_finiteGaussianLinearForms_fintype_sum_perfectMatchings
    {Coord Slot : Type*} [Fintype Coord] [Fintype Slot] [LinearOrder Slot]
    (f : Slot → Coord → ℂ) :
    (∫ w : FiniteGaussianSample Coord,
        ∏ s : Slot, finiteGaussianLinearForm (f s) w ∂finiteGaussianLaw Coord) =
      ∑ M : PerfectMatching Slot,
        WickMatching.orderedMatchingWeight gaussianBilinearCovariance f M := by
  let e : Slot ≃ Fin (Fintype.card Slot) := Fintype.equivFin Slot
  have hprod (w : FiniteGaussianSample Coord) :
      (∏ s : Slot, finiteGaussianLinearForm (f s) w) =
        ∏ t : Fin (Fintype.card Slot), finiteGaussianLinearForm (f (e.symm t)) w := by
    simpa using Equiv.prod_comp e
      (fun t : Fin (Fintype.card Slot) => finiteGaussianLinearForm (f (e.symm t)) w)
  calc
    (∫ w : FiniteGaussianSample Coord,
        ∏ s : Slot, finiteGaussianLinearForm (f s) w ∂finiteGaussianLaw Coord) =
        ∫ w : FiniteGaussianSample Coord,
          ∏ t : Fin (Fintype.card Slot), finiteGaussianLinearForm (f (e.symm t)) w
          ∂finiteGaussianLaw Coord := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hprod
    _ = ∑ M : PerfectMatching (Fin (Fintype.card Slot)),
        WickMatching.orderedMatchingWeight gaussianBilinearCovariance
          (fun t => f (e.symm t)) M :=
      integral_finiteGaussianLinearForms_sum_perfectMatchings
        (Fintype.card Slot) (fun t => f (e.symm t))
    _ = ∑ M : PerfectMatching Slot,
        WickMatching.orderedMatchingWeight gaussianBilinearCovariance f M := by
      exact Fintype.sum_equiv (WickMatching.perfectMatchingCongr e.symm)
        (fun M : PerfectMatching (Fin (Fintype.card Slot)) =>
          WickMatching.orderedMatchingWeight gaussianBilinearCovariance
            (fun t => f (e.symm t)) M)
        (fun M : PerfectMatching Slot =>
          WickMatching.orderedMatchingWeight gaussianBilinearCovariance f M)
        (fun M => WickMatching.orderedMatchingWeight_transport
          gaussianBilinearCovariance gaussianBilinearCovariance_swap f e.symm M)

theorem integrable_coordinateProduct
    {Coord Slot : Type*} [Fintype Coord] [Fintype Slot] (c : Slot → Coord) :
    Integrable (fun w : FiniteGaussianSample Coord => ∏ t, w (c t))
      (finiteGaussianLaw Coord) := by
  let P : MvPolynomial Coord ℝ := ∏ t : Slot, MvPolynomial.X (c t)
  have h := integrable_evalRealGaussianPolynomial P
  apply h.congr
  exact Filter.Eventually.of_forall fun w => by
    change MvPolynomial.eval w (∏ t : Slot, MvPolynomial.X (c t)) = _
    simp

/-- The coordinate Wick expansion on any finite ordered slot type. -/
theorem integral_coordinateProduct_eq_sum_matchings
    {Coord Slot : Type*} [Fintype Coord] [DecidableEq Coord]
    [Fintype Slot] [LinearOrder Slot] (c : Slot → Coord) :
    (∫ w : FiniteGaussianSample Coord, ∏ t, w (c t) ∂finiteGaussianLaw Coord) =
      ∑ M : PerfectMatching Slot, realCoordinateMatchingWeight c M := by
  have hw := integral_finiteGaussianLinearForms_fintype_sum_perfectMatchings
    (fun t => coordinateCoefficient (c t))
  have hprod (w : FiniteGaussianSample Coord) :
      (∏ t : Slot, finiteGaussianLinearForm (coordinateCoefficient (c t)) w) =
        ((∏ t : Slot, w (c t) : ℝ) : ℂ) := by
    simp only [finiteGaussianLinearForm_coordinateCoefficient, Complex.ofReal_prod]
  have hsum :
      ((∑ M : PerfectMatching Slot, realCoordinateMatchingWeight c M : ℝ) : ℂ) =
        ∑ M : PerfectMatching Slot,
          WickMatching.orderedMatchingWeight gaussianBilinearCovariance
            (fun t => coordinateCoefficient (c t)) M := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro M _
    rw [ofReal_realCoordinateMatchingWeight]
    simp only [WickMatching.orderedMatchingWeight, id_eq,
      gaussianBilinearCovariance_coordinateCoefficient]
    rfl
  apply Complex.ofReal_injective
  calc
    ((∫ w : FiniteGaussianSample Coord, ∏ t, w (c t)
        ∂finiteGaussianLaw Coord : ℝ) : ℂ) =
        ∑ M : PerfectMatching Slot,
          WickMatching.orderedMatchingWeight gaussianBilinearCovariance
            (fun t => coordinateCoefficient (c t)) M := by
      calc
        ((∫ w : FiniteGaussianSample Coord, ∏ t : Slot, w (c t)
            ∂finiteGaussianLaw Coord : ℝ) : ℂ) =
            (∫ w : FiniteGaussianSample Coord, ((∏ t : Slot, w (c t) : ℝ) : ℂ)
              ∂finiteGaussianLaw Coord) :=
          (integral_complex_ofReal (μ := finiteGaussianLaw Coord)
            (f := fun w : FiniteGaussianSample Coord => ∏ t : Slot, w (c t))).symm
        _ =
            ∫ w : FiniteGaussianSample Coord,
              ∏ t : Slot, finiteGaussianLinearForm (coordinateCoefficient (c t)) w
              ∂finiteGaussianLaw Coord := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun w => (hprod w).symm
        _ = _ := hw
    _ = ((∑ M : PerfectMatching Slot, realCoordinateMatchingWeight c M : ℝ) : ℂ) :=
      hsum.symm

/-- Every finite real Gaussian coordinate monomial is integrable,
including repeated coordinates and the empty product. -/
theorem integrable_coordinateMonomial
    {Coord : Type*} [Fintype Coord] (n : ℕ) (c : Fin n → Coord) :
    Integrable (fun w : FiniteGaussianSample Coord => ∏ t, w (c t))
      (finiteGaussianLaw Coord) := integrable_coordinateProduct c

/-- Real Wick/Isserlis for the actual finite product Gaussian measure.
The covariance is `1` for equal entry labels and `0` otherwise. -/
theorem integral_coordinateMonomial_eq_sum_matchings
    {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
    (n : ℕ) (c : Fin n → Coord) :
    (∫ w : FiniteGaussianSample Coord, ∏ t, w (c t)
      ∂finiteGaussianLaw Coord) =
      ∑ M : PerfectMatching (Fin n), realCoordinateMatchingWeight c M :=
  integral_coordinateProduct_eq_sum_matchings c

theorem integrable_coordinate_sq
    {Coord : Type*} [Fintype Coord] (c : Coord) :
    Integrable (fun w : FiniteGaussianSample Coord => w c ^ 2)
      (finiteGaussianLaw Coord) := by
  have h := integrable_evalRealGaussianPolynomial
    ((MvPolynomial.X c : MvPolynomial Coord ℝ) ^ 2)
  apply h.congr
  exact Filter.Eventually.of_forall fun w => by
    change MvPolynomial.eval w (MvPolynomial.X c ^ 2) = _
    simp

/-- An exact second-moment check on the actual Gaussian probability space. -/
@[simp] theorem integral_coordinate_sq
    {Coord : Type*} [Fintype Coord] (c : Coord) :
    (∫ w : FiniteGaussianSample Coord, w c ^ 2 ∂finiteGaussianLaw Coord) = 1 := by
  have hLaw : HasLaw (fun w : FiniteGaussianSample Coord => w c)
      (gaussianReal 0 1) (finiteGaussianLaw Coord) :=
    ⟨(measurable_pi_apply c).aemeasurable, finiteGaussianLaw_map_coord c⟩
  calc
    (∫ w : FiniteGaussianSample Coord, w c ^ 2 ∂finiteGaussianLaw Coord) =
        ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 := by
      simpa only [Function.comp_def] using
        hLaw.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
    _ = 1 := by simpa using integral_pow_standardGaussian_recurrence 0

end
end GinibreProducts.Probability

namespace GinibreProducts
noncomputable section

theorem integral_model_coordinateProduct_eq_sum_matchings
    {Slot : Type*} [Fintype Slot] [LinearOrder Slot]
    (N K : ℕ) (c : Slot → Coordinate N K) :
    (∫ ω : Sample N K, ∏ t, ω (c t) ∂gaussianMeasure N K) =
      ∑ M : Probability.PerfectMatching Slot,
        Probability.realCoordinateMatchingWeight c M :=
  Probability.integral_coordinateProduct_eq_sum_matchings c

theorem integrable_model_coordinateProduct
    {Slot : Type*} [Fintype Slot] (N K : ℕ) (c : Slot → Coordinate N K) :
    Integrable (fun ω : Sample N K => ∏ t, ω (c t)) (gaussianMeasure N K) :=
  Probability.integrable_coordinateProduct c

/-- The coordinate Wick theorem on the exact sample space of the model. -/
theorem integral_model_coordinateMonomial_eq_sum_matchings
    (N K n : ℕ) (c : Fin n → Coordinate N K) :
    (∫ ω : Sample N K, ∏ t, ω (c t) ∂gaussianMeasure N K) =
      ∑ M : Probability.PerfectMatching (Fin n),
        Probability.realCoordinateMatchingWeight c M :=
  Probability.integral_coordinateMonomial_eq_sum_matchings n c

theorem integrable_model_coordinateMonomial
    (N K n : ℕ) (c : Fin n → Coordinate N K) :
    Integrable (fun ω : Sample N K => ∏ t, ω (c t)) (gaussianMeasure N K) :=
  Probability.integrable_coordinateMonomial n c

/-- Each unscaled entry in each layer has exactly variance one. -/
@[simp] theorem integral_rawMatrix_sq (N K : ℕ) (a : Fin K) (i j : Fin N) :
    (∫ ω : Sample N K, rawMatrix N K a ω i j ^ 2 ∂gaussianMeasure N K) = 1 :=
  Probability.integral_coordinate_sq (a, i, j)

theorem integrable_rawMatrix_sq (N K : ℕ) (a : Fin K) (i j : Fin N) :
    Integrable (fun ω : Sample N K => rawMatrix N K a ω i j ^ 2)
      (gaussianMeasure N K) :=
  Probability.integrable_coordinate_sq (a, i, j)

end
end GinibreProducts
