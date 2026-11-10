import GinibreProducts.Model.Definitions
import GinibreProducts.Tails.MatchingInsertion
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.MGFAnalytic

/-! The real-coordinate Wick formula. Independence gives a product of scalar
Gaussian moments. At each coordinate the scalar moment counts the perfect
matchings of its fibre. -/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace GinibreProducts.Probability
noncomputable section

private def standardGaussianMGF (t : ℝ) : ℝ := Real.exp (t ^ 2 / 2)

private theorem deriv_standardGaussianMGF :
    deriv standardGaussianMGF = fun t : ℝ => t * standardGaussianMGF t := by
  funext t
  change deriv (fun s : ℝ => Real.exp (s ^ 2 / 2)) t =
    t * Real.exp (t ^ 2 / 2)
  rw [_root_.deriv_exp (by fun_prop)]
  simp only [deriv_div_const, differentiableAt_fun_id, Nat.cast_ofNat,
    deriv_fun_pow, Nat.add_one_sub_one, pow_one, deriv_id'', mul_one]
  ring

private theorem iteratedDeriv_standardGaussianMGF_recurrence (n : ℕ) :
    iteratedDeriv (n + 2) standardGaussianMGF 0 =
      (n + 1 : ℝ) * iteratedDeriv n standardGaussianMGF 0 := by
  rw [show n + 2 = (n + 1) + 1 by omega, iteratedDeriv_succ']
  rw [deriv_standardGaussianMGF]
  change iteratedDeriv (n + 1) (id * standardGaussianMGF) 0 = _
  rw [iteratedDeriv_mul (n := n + 1) (by fun_prop)
    (by unfold standardGaussianMGF; fun_prop)]
  rw [Finset.sum_eq_single 1]
  · simp [iteratedDeriv_id]
  · intro b hb hb1
    simp [iteratedDeriv_id, hb1]
  · simp

/-- The standard real Gaussian moments satisfy the integration-by-parts
recurrence `m_(n+2) = (n+1) m_n`. -/
theorem integral_pow_standardGaussian_recurrence (n : ℕ) :
    (∫ x : ℝ, x ^ (n + 2) ∂gaussianReal 0 1) =
      (n + 1 : ℝ) * ∫ x : ℝ, x ^ n ∂gaussianReal 0 1 := by
  have hm (m : ℕ) :
      iteratedDeriv m (mgf (fun x : ℝ => x) (gaussianReal 0 1)) 0 =
        ∫ x : ℝ, x ^ m ∂gaussianReal 0 1 := by
    simpa using iteratedDeriv_mgf_zero
      (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) m
  rw [← hm (n + 2), ← hm n, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
  rw [show (fun t : ℝ => Real.exp (t ^ 2 / 2)) = standardGaussianMGF by rfl]
  exact iteratedDeriv_standardGaussianMGF_recurrence n

/-- Canonical sample space carrying one standard real Gaussian per
coordinate. -/
abbrev FiniteGaussianSample (Coord : Type*) := Coord → ℝ

/-- Canonical product measure of independent standard real Gaussians. -/
def finiteGaussianLaw (Coord : Type*) [Fintype Coord] :
    Measure (FiniteGaussianSample Coord) :=
  Measure.pi (fun _ : Coord => gaussianReal 0 1)

instance finiteGaussianLaw_isProbability
    (Coord : Type*) [Fintype Coord] :
    IsProbabilityMeasure (finiteGaussianLaw Coord) := by
  unfold finiteGaussianLaw
  infer_instance

theorem finiteGaussianLaw_map_coord
    {Coord : Type*} [Fintype Coord] (c : Coord) :
    (finiteGaussianLaw Coord).map
        (fun ω : FiniteGaussianSample Coord => ω c) =
      gaussianReal 0 1 := by
  classical
  simpa [finiteGaussianLaw] using (measurePreserving_eval (fun _ : Coord => gaussianReal 0 1) c).map_eq

/-- A real Wick pairing contributes one equality constraint for each pair.
The strict order selects one slot from each pair, so factors are not squared. -/
def realCoordinateMatchingWeight
    {Coord Slot : Type*} [DecidableEq Coord] [Fintype Slot] [LinearOrder Slot]
    (c : Slot → Coord) (M : PerfectMatching Slot) : ℝ :=
  ∏ t : Slot,
    if t < M.partner t then
      (if c t = c (M.partner t) then 1 else 0) else 1

/-- Checking equality at the selected slot checks equality at both slots
of every pair, including pairs with either orientation in a trace word. -/
private theorem matchingConstraints_iff_lower
    {Coord Slot : Type*} [LinearOrder Slot] (c : Slot → Coord)
    (M : PerfectMatching Slot) :
    (∀ t, c t = c (M.partner t)) ↔
      ∀ t, t < M.partner t → c t = c (M.partner t) := by
  constructor
  · intro h t _
    exact h t
  · intro h t
    by_cases ht : t < M.partner t
    · exact h t ht
    · have hrev : M.partner t < t :=
        lt_of_le_of_ne (le_of_not_gt ht) (M.no_fixed t)
      have hc := h (M.partner t) (by simpa only [M.involutive t] using hrev)
      rw [M.involutive t] at hc
      exact hc.symm

/-- The order-selected Wick product is precisely the indicator that every
paired coordinate label agrees. This is the equality constraint used when
summing matrix indices. -/
theorem realCoordinateMatchingWeight_eq_indicator
    {Coord Slot : Type*} [DecidableEq Coord] [Fintype Slot] [LinearOrder Slot]
    (c : Slot → Coord) (M : PerfectMatching Slot) :
    realCoordinateMatchingWeight c M =
      if ∀ t, c t = c (M.partner t) then (1 : ℝ) else 0 := by
  classical
  let p : Slot → Prop := fun t => t < M.partner t → c t = c (M.partner t)
  have hterm (t : Slot) :
      (if t < M.partner t then
        (if c t = c (M.partner t) then (1 : ℝ) else 0) else 1) =
        if p t then (1 : ℝ) else 0 := by
    by_cases ht : t < M.partner t <;> simp [p, ht]
  have hprod : realCoordinateMatchingWeight c M =
      ∏ t : Slot, if p t then (1 : ℝ) else 0 := by
    unfold realCoordinateMatchingWeight
    exact Finset.prod_congr rfl (fun t _ => hterm t)
  rw [hprod, Fintype.prod_boole]
  have hp : (∀ t, p t) ↔ ∀ t, c t = c (M.partner t) :=
    (matchingConstraints_iff_lower c M).symm
  simp only [hp]

private theorem fibrePartner_val {Coord Slot : Type*} (c : Slot → Coord)
    (F : ∀ a, PerfectMatching {t : Slot // c t = a})
    (a : Coord) (t : {t : Slot // c t = a}) :
    ((F (c t)).partner ⟨t, rfl⟩).val = ((F a).partner t).val := by
  obtain ⟨t, ht⟩ := t
  subst a
  rfl

/-- A matching compatible with the coordinate labels is a matching in each fibre. -/
def coordinateMatchingEquiv {Coord Slot : Type*} (c : Slot → Coord) :
    {M : PerfectMatching Slot // ∀ t, c (M.partner t) = c t} ≃
      (∀ a : Coord, PerfectMatching {t : Slot // c t = a}) where
  toFun M a :=
    { partner := fun t => ⟨M.val.partner t, (M.property t).trans t.property⟩
      involutive := fun t => Subtype.ext (M.val.involutive t)
      no_fixed := fun t h => M.val.no_fixed t (congrArg Subtype.val h) }
  invFun F :=
    ⟨{ partner := fun t => ((F (c t)).partner ⟨t, rfl⟩).val
       involutive := by
         intro t
         calc
           _ = ((F (c t)).partner ((F (c t)).partner ⟨t, rfl⟩)).val :=
             fibrePartner_val c F (c t) ((F (c t)).partner ⟨t, rfl⟩)
           _ = t := congrArg Subtype.val ((F (c t)).involutive ⟨t, rfl⟩)
       no_fixed := fun t h => (F (c t)).no_fixed ⟨t, rfl⟩ (Subtype.ext h) },
      fun t => ((F (c t)).partner ⟨t, rfl⟩).property⟩
  left_inv M := Subtype.ext (WickMatching.perfectMatching_ext fun _ => rfl)
  right_inv F := by
    funext a
    apply WickMatching.perfectMatching_ext
    intro t
    exact Subtype.ext (fibrePartner_val c F a t)

open WickMatching

private theorem integral_pow_standardGaussian_eq_card_fin : ∀ n : ℕ,
    (∫ x : ℝ, x ^ n ∂gaussianReal 0 1) = (Fintype.card (PerfectMatching (Fin n)) : ℝ)
  | 0 => by
    letI : Unique (PerfectMatching (Fin 0)) :=
      ⟨⟨emptyMatching⟩, fun M => perfectMatching_ext fun x => Fin.elim0 x⟩
    simp
  | 1 => by
    letI : IsEmpty (PerfectMatching (Fin 1)) :=
      ⟨fun M => M.no_fixed 0 (Subsingleton.elim _ _)⟩
    simp
  | n + 2 => by
    let e : Fin (n + 2) ≃ Option (Option (Fin n)) :=
      (finSuccEquiv (n + 1)).trans (Equiv.optionCongr (finSuccEquiv n))
    rw [integral_pow_standardGaussian_recurrence n,
      integral_pow_standardGaussian_eq_card_fin n,
      Fintype.card_congr (perfectMatchingCongr e), Tails.card_matchingInsertion,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm]

/-- A scalar Gaussian moment counts perfect matchings on its set of slots. -/
theorem integral_pow_standardGaussian_eq_card_perfectMatching (Slot : Type*) [Fintype Slot] :
    (∫ x : ℝ, x ^ Fintype.card Slot ∂gaussianReal 0 1) = (Fintype.card (PerfectMatching Slot) : ℝ) := by
  rw [Fintype.card_congr (perfectMatchingCongr (Fintype.equivFin Slot))]
  exact integral_pow_standardGaussian_eq_card_fin (Fintype.card Slot)

private theorem coordinateProduct_eq_fibrePowers
    {Coord Slot : Type*} [Fintype Coord] [DecidableEq Coord] [Fintype Slot]
    (c : Slot → Coord) (w : FiniteGaussianSample Coord) :
    (∏ t, w (c t)) = ∏ a, w a ^ Fintype.card {t // c t = a} := by
  simpa only [Finset.prod_const, Finset.card_univ] using (Fintype.prod_fiberwise' c w).symm

private theorem integrable_standardGaussian_pow (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet
    (by simp [integrableExpSet_fun_id_gaussianReal]) n

theorem integrable_coordinateProduct
    {Coord Slot : Type*} [Fintype Coord] [Fintype Slot] (c : Slot → Coord) :
    Integrable (fun w : FiniteGaussianSample Coord => ∏ t, w (c t))
      (finiteGaussianLaw Coord) := by
  classical
  simp_rw [coordinateProduct_eq_fibrePowers c]
  exact Integrable.fintype_prod (fun _ => integrable_standardGaussian_pow _)

private theorem integral_coordinateProduct_eq_prod_fibreMoments
    {Coord Slot : Type*} [Fintype Coord] [DecidableEq Coord] [Fintype Slot]
    (c : Slot → Coord) :
    (∫ w : FiniteGaussianSample Coord, ∏ t, w (c t) ∂finiteGaussianLaw Coord) =
      ∏ a : Coord, ∫ x : ℝ, x ^ Fintype.card {t // c t = a} ∂gaussianReal 0 1 := by
  simp_rw [coordinateProduct_eq_fibrePowers c]
  exact integral_fintype_prod_eq_prod _

/-- The coordinate Wick expansion on any finite ordered slot type. -/
theorem integral_coordinateProduct_eq_sum_matchings
    {Coord Slot : Type*} [Fintype Coord] [DecidableEq Coord]
    [Fintype Slot] [LinearOrder Slot] (c : Slot → Coord) :
    (∫ w : FiniteGaussianSample Coord, ∏ t, w (c t) ∂finiteGaussianLaw Coord) =
      ∑ M : PerfectMatching Slot, realCoordinateMatchingWeight c M := by
  classical
  rw [integral_coordinateProduct_eq_prod_fibreMoments]
  simp_rw [integral_pow_standardGaussian_eq_card_perfectMatching,
    realCoordinateMatchingWeight_eq_indicator]
  have hcard := Fintype.card_congr (coordinateMatchingEquiv c)
  rw [Fintype.card_pi] at hcard
  rw [← Nat.cast_prod, ← hcard, Fintype.card_subtype]
  simp only [eq_comm, Finset.sum_boole]

theorem integrable_coordinate_sq
    {Coord : Type*} [Fintype Coord] (c : Coord) :
    Integrable (fun w : FiniteGaussianSample Coord => w c ^ 2)
      (finiteGaussianLaw Coord) := by
  simpa [Fin.prod_univ_two, pow_two] using (integrable_coordinateProduct (fun _ : Fin 2 => c))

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
