import GinibreProducts.Model.ScaleComparison
import GinibreProducts.Tails.ModerateTail
import GinibreProducts.Limits.MarkedCornerLattice
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Positivity

/-! Generalized-binomial bounds for the faces and the retained-diagram sum. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Estimates

private theorem multichoose_recurrence (c : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * Ring.multichoose c (n + 1) =
      ((n : ℝ) + c) * Ring.multichoose c n := by
  have h := Ring.choose_smul_choose (r := c + (n : ℝ))
    (n := n + 1) (k := 1) (Nat.succ_pos n)
  have harg : c + ((n + 1 : ℕ) : ℝ) - 1 = c + (n : ℝ) := by
    push_cast
    ring
  rw [Ring.multichoose_eq c (n + 1), Ring.multichoose_eq c n, harg, add_comm (n : ℝ) c]
  simpa [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul, Nat.cast_add] using h

theorem multichoose_nonneg {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ Ring.multichoose c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 < (n : ℝ) + 1 := by positivity
    apply nonneg_of_mul_nonneg_right _ hn
    rw [multichoose_recurrence]
    exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) hc) ih

private theorem mul_multichoose_eq_sum_range (c : ℝ) (n : ℕ) :
    (n : ℝ) * Ring.multichoose c n = c * ∑ j ∈ Finset.range n, Ring.multichoose c j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, multichoose_recurrence, Finset.sum_range_succ, add_mul, ih, mul_add]

/-- The binomial series evaluates to the negative real power on (0, 1). -/
theorem hasSum_multichoose_mul_pow (c : ℝ) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    HasSum (fun n : ℕ => Ring.multichoose c n * t ^ n) ((1 - t) ^ (-c)) := by
  have hball : t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using ht₁
  simpa only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, ← Ring.multichoose_eq,
    smul_eq_mul, Real.rpow_neg (sub_nonneg.mpr ht₁.le), one_div] using
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero c).hasSum_sub hball

/-- The cumulative binomial identity supplies the factor c / n in the
coefficient estimate used in the moderate-defect range. -/
theorem multichoose_le_eval {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (ht₁ : t < 1)
    {n : ℕ} (hn : 0 < n) :
    Ring.multichoose c n ≤ c / (n : ℝ) * (t ^ n)⁻¹ * (1 - t) ^ (-c) := by
  have hsum := hasSum_multichoose_mul_pow c ht ht₁
  have hweighted :
      t ^ n * (∑ j ∈ Finset.range n, Ring.multichoose c j) ≤ (1 - t) ^ (-c) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range n, Ring.multichoose c j * t ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        rw [mul_comm (t ^ n)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one ht.le ht₁.le (Finset.mem_range.mp hj).le)
          (multichoose_nonneg hc.le j)
      _ ≤ _ := sum_le_hasSum _ (fun j _ => mul_nonneg (multichoose_nonneg hc.le j)
        (pow_nonneg ht.le _)) hsum
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprod : 0 < (n : ℝ) * t ^ n := mul_pos hn' (pow_pos ht _)
  have hle : Ring.multichoose c n ≤ (c * (1 - t) ^ (-c)) / ((n : ℝ) * t ^ n) := by
    apply (le_div_iff₀ hprod).2
    calc
      _ = c * (t ^ n * (∑ j ∈ Finset.range n, Ring.multichoose c j)) := by
        rw [mul_left_comm c (t ^ n), ← mul_multichoose_eq_sum_range]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hweighted hc.le
  convert hle using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The singular weight is bounded by a constant times the quarter-binomial coefficient. -/
private theorem singularSideWeight_le_four_multichoose (n : ℕ) :
    singularSideWeight n ≤ 4 * Ring.multichoose (1 / 4 : ℝ) n := by
  have hpower (m : ℕ) (hm : 1 ≤ m) :
      (m : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 4 * Ring.multichoose (1 / 4 : ℝ) m := by
    induction m, hm using Nat.le_induction with
    | base => norm_num [Ring.multichoose_one_right]
    | succ m hm ih =>
      have ha : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
      have ha1 : 0 < (m : ℝ) + 1 := by positivity
      have hratio :
          ((m : ℝ) / ((m : ℝ) + 1)) ^ (3 / 4 : ℝ) ≤
            ((m : ℝ) + 1 / 4) / ((m : ℝ) + 1) := by
        have h := rpow_one_add_le_one_add_mul_self
          (s := (m : ℝ) / ((m : ℝ) + 1) - 1)
          (by linarith [div_nonneg ha.le ha1.le]) (p := 3 / 4) (by norm_num) (by norm_num)
        rwa [show (1 : ℝ) + ((m : ℝ) / ((m : ℝ) + 1) - 1) =
            (m : ℝ) / ((m : ℝ) + 1) by ring,
          show (1 : ℝ) + (3 / 4) * ((m : ℝ) / ((m : ℝ) + 1) - 1) =
            ((m : ℝ) + 1 / 4) / ((m : ℝ) + 1) by field_simp; ring] at h
      rw [Nat.cast_succ]
      calc
        _ = ((m : ℝ) / ((m : ℝ) + 1)) ^ (3 / 4 : ℝ) * (m : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [Real.div_rpow ha.le ha1.le, div_mul_eq_mul_div, ← Real.rpow_add ha,
            add_neg_cancel, Real.rpow_zero, one_div, ← Real.rpow_neg ha1.le]
        _ ≤ ((m : ℝ) + 1 / 4) / ((m : ℝ) + 1) * (m : ℝ) ^ (-(3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
        _ ≤ ((m : ℝ) + 1 / 4) / ((m : ℝ) + 1) *
              (4 * Ring.multichoose (1 / 4 : ℝ) m) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by
          rw [div_mul_eq_mul_div, mul_left_comm, ← multichoose_recurrence]
          field_simp
  by_cases hn : 1 ≤ n
  · have h := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
      (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)) (by norm_num : -(3 / 4 : ℝ) ≤ 0)
    simpa only [singularSideWeight, neg_div] using h.trans (hpower n hn)
  · obtain rfl : n = 0 := by omega
    norm_num [singularSideWeight]

private noncomputable def negativeBinomialSeries (c : ℝ) : PowerSeries ℝ :=
  PowerSeries.rescale (-1 : ℝ) (PowerSeries.binomialSeries ℝ (-c))

private theorem coeff_negativeBinomialSeries (c : ℝ) (n : ℕ) :
    PowerSeries.coeff n (negativeBinomialSeries c) = Ring.multichoose c n := by
  simp only [negativeBinomialSeries, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff,
    smul_eq_mul, mul_one]
  rw [Ring.choose_neg']
  simp only [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
  rw [← mul_assoc, ← mul_pow]
  norm_num

private theorem negativeBinomialSeries_pow (c : ℝ) (k : ℕ) :
    negativeBinomialSeries c ^ k = negativeBinomialSeries ((k : ℝ) * c) := by
  induction k with
  | zero => simp [negativeBinomialSeries]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [negativeBinomialSeries]
    rw [← map_mul, ← PowerSeries.binomialSeries_add]
    congr 2
    push_cast
    ring

private theorem coeff_singularPow_le_binomial (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk singularSideWeight ^ k) ≤
      (4 : ℝ) ^ k * Ring.multichoose ((k : ℝ) / 4) n := by
  let B := negativeBinomialSeries (1 / 4)
  calc
    _ ≤ PowerSeries.coeff n (((4 : ℝ) • B) ^ k) := by
      rw [PowerSeries.coeff_pow, PowerSeries.coeff_pow]
      apply Finset.sum_le_sum
      intro a _
      apply Finset.prod_le_prod
      · intro i _
        simpa only [PowerSeries.coeff_mk] using (singularSideWeight_pos (a i)).le
      · intro i _
        simpa only [B, PowerSeries.coeff_mk, PowerSeries.coeff_smul,
          coeff_negativeBinomialSeries, smul_eq_mul] using singularSideWeight_le_four_multichoose (a i)
    _ = _ := by
      dsimp only [B]
      rw [smul_pow, PowerSeries.coeff_smul, negativeBinomialSeries_pow,
        coeff_negativeBinomialSeries, smul_eq_mul]
      simp only [div_eq_mul_inv, one_mul]

end GinibreProducts.Estimates

namespace GinibreProducts.Limits

open Estimates

noncomputable section

/-- Normalize a mode after its color sum and its face convolution have been
estimated separately. The face constant depends only on the number of
actual sides and marks and is absorbed into a constant per edge. -/
theorem normalizedMode_le_of_faceEnvelope {N K s E h : ℕ} (hE : 0 < E)
    {A U : ℝ} (hA : 0 ≤ A) (B : Fin s → ℝ) (hB : ∀ r, 0 ≤ B r)
    (hU : U ≤ A ^ E * ((K : ℝ) + 1) ^ h * (44 : ℝ) ^ (2 * E + s) * ∏ r, B r) :
    (N : ℝ) ^ (-(h : ℤ)) * U ≤
      (A * (44 : ℝ) ^ (2 + s)) ^ E * (((K : ℝ) + 1) / (N : ℝ)) ^ h * ∏ r, B r := by
  have hcount : 2 * E + s ≤ (2 + s) * E := by
    rw [add_mul]
    exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left s hE) _
  have hfac : (44 : ℝ) ^ (2 * E + s) ≤ ((44 : ℝ) ^ (2 + s)) ^ E := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hcount
  have hprod : 0 ≤ ∏ r, B r := Finset.prod_nonneg (fun r _ => hB r)
  calc
    _ ≤ (N : ℝ) ^ (-(h : ℤ)) *
          (A ^ E * ((K : ℝ) + 1) ^ h * (44 : ℝ) ^ (2 * E + s) * ∏ r, B r) :=
      mul_le_mul_of_nonneg_left hU (zpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ (N : ℝ) ^ (-(h : ℤ)) *
          (A ^ E * ((K : ℝ) + 1) ^ h * ((44 : ℝ) ^ (2 + s)) ^ E * ∏ r, B r) := by
      gcongr
    _ = _ := by
      rw [zpow_neg, zpow_natCast, mul_pow, div_pow, div_eq_mul_inv]
      ring

-- The uniform diagram bound can assign the slower singular weight to every side.
theorem markedCornerFaceSum_le_binomial (d n : ℕ) (R : Finset (Fin d)) :
    singleFaceKernelSum d n (markedCornerFaceKernel R) ≤
      (44 : ℝ) ^ (d + 1) * Ring.multichoose (1 / 2 + (d : ℝ) / 4) n := by
  classical
  have hside (m : ℕ) : sideWeight m ≤ singularSideWeight m := by
    unfold sideWeight singularSideWeight
    exact Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_left (Nat.cast_nonneg m)) (by norm_num)
  have hkernel (i : Option (Fin d)) (m : ℕ) :
      markedCornerFaceKernel R i m ≤ markedCornerFaceKernel ∅ i m := by
    cases i with
    | none => exact le_rfl
    | some i =>
      by_cases hi : i ∈ R <;> simp [markedCornerFaceKernel, hi, hside]
  have hmono : singleFaceKernelSum d n (markedCornerFaceKernel R) ≤
      singleFaceKernelSum d n (markedCornerFaceKernel ∅) := by
    exact Finset.sum_le_sum fun m _ => Finset.prod_le_prod
      (fun i _ => markedCornerFaceKernel_nonneg _ i _) (fun i _ => hkernel i _)
  have hsingular : singleFaceKernelSum d n (markedCornerFaceKernel (∅ : Finset (Fin d))) ≤
      PowerSeries.coeff n (PowerSeries.mk singularSideWeight ^ (d + 2)) := by
    simpa using markedCornerFaceSum_le_coeff d n (∅ : Finset (Fin d))
  refine hmono.trans (hsingular.trans ((coeff_singularPow_le_binomial _ _).trans ?_))
  have hparam : ((d + 2 : ℕ) : ℝ) / 4 = 1 / 2 + (d : ℝ) / 4 := by push_cast; ring
  rw [hparam]
  apply mul_le_mul_of_nonneg_right _ (multichoose_nonneg (by positivity) n)
  rw [pow_add (4 : ℝ) d 2, pow_succ (44 : ℝ) d]
  gcongr <;> norm_num

section Graph

variable {Face Edge : Type*} [Fintype Face] [Fintype Edge]

private theorem sum_markedDiagram_faceSides (d : Face → ℕ) (S : Edge × Bool ≃ FreeSide d) :
    (∑ f, d f) = 2 * Fintype.card Edge := by
  calc
    _ = Fintype.card (FreeSide d) := by simp [FreeSide, Fintype.card_sigma]
    _ = Fintype.card (Edge × Bool) := (Fintype.card_congr S).symm
    _ = _ := by simp [Fintype.card_prod, Nat.mul_comm]

variable [DecidableEq Edge] [DecidableEq Face]

/-- The geometric envelope of a mode is a product of explicit positive
binomial coefficients, one per labelled face. -/
theorem markedCornerGraphSum_le_prod_binomial (d : Face → ℕ) (S : Edge × Bool ≃ FreeSide d)
    (J : Finset Edge) (n : Face → ℕ) :
    markedCornerGraphSum d S J n ≤
      (44 : ℝ) ^ (2 * Fintype.card Edge + Fintype.card Face) *
        ∏ f, Ring.multichoose (1 / 2 + (d f : ℝ) / 4) (n f) := by
  classical
  apply (markedCornerGraphSum_le_prod_face d S J n).trans
  calc
    _ ≤ ∏ f, (44 : ℝ) ^ (d f + 1) *
        Ring.multichoose (1 / 2 + (d f : ℝ) / 4) (n f) := by
      apply Finset.prod_le_prod
      · intro f _
        unfold singleFaceKernelSum
        exact Finset.sum_nonneg fun m _ => Finset.prod_nonneg fun i _ =>
          markedCornerFaceKernel_nonneg _ i (singleFaceSideCount m i)
      · intro f _
        exact markedCornerFaceSum_le_binomial (d f) (n f) (markedCornerRegularSides S J f)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sum_markedDiagram_faceSides d S]
      simp

omit [DecidableEq Edge] [DecidableEq Face] in
/-- The sum of the face exponents counts two sides per edge. -/
theorem markedCornerGraph_binomial_exponent_sum_le (d : Face → ℕ)
    (S : Edge × Bool ≃ FreeSide d) :
    (∑ f, ((1 / 2 : ℝ) + (d f : ℝ) / 4)) ≤
      (Fintype.card Face : ℝ) / 2 + (Fintype.card Edge : ℝ) / 2 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_div, ← Nat.cast_sum, sum_markedDiagram_faceSides d S]
  push_cast
  linarith

end Graph

private theorem windowBinomialProduct_le {s : ℕ} {ε U L H : ℝ} (hε : 0 < ε)
    (hL : 0 < L) (hH : 0 < H) (n : Fin s → ℕ)
    (hn : ∀ r, ε * L ≤ (n r : ℝ)) (hp : ((∑ r, n r : ℕ) : ℝ) ≤ U * L)
    (hcut : H ≤ 6 * U * L) (c : Fin s → ℝ) (hc : ∀ r, 0 < c r)
    {q : ℝ} (hq : ∑ r, c r ≤ q) :
    (∏ r, Ring.multichoose (c r) (n r)) ≤
      (ε * L)⁻¹ ^ s * Real.exp (U * H + q) * ((6 * U + 1) * L / H) ^ q := by
  let t := L / (L + H)
  let B := (6 * U + 1) * L / H
  have ht : 0 < t := div_pos hL (add_pos hL hH)
  have ht₁ : t < 1 := (div_lt_one (add_pos hL hH)).2 (lt_add_of_pos_right _ hH)
  have hrest : 0 < 1 - t := sub_pos.mpr ht₁
  have hB : (1 - t)⁻¹ ≤ B := by
    dsimp [t, B]
    rw [one_sub_div (add_pos hL hH).ne', add_sub_cancel_left, inv_div]
    exact (div_le_div_iff_of_pos_right hH).2 (by nlinarith)
  have hB₁ : 1 ≤ B := (le_div_iff₀ hH).2 (by nlinarith)
  have hExp : (t ^ ∑ r, n r)⁻¹ ≤ Real.exp (U * H) := by
    have hi : t⁻¹ ≤ Real.exp (H / L) := by
      dsimp [t]
      rw [inv_div, add_div, div_self hL.ne']
      linarith [Real.add_one_le_exp (H / L)]
    rw [← inv_pow]
    refine (pow_le_pow_left₀ (inv_nonneg.mpr ht.le) hi _).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [← mul_div_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hL).2 hp) hH.le
  calc
    _ ≤ ∏ r, (ε * L)⁻¹ * Real.exp (c r) * (t ^ n r)⁻¹ * (1 - t)⁻¹ ^ c r := by
      refine Finset.prod_le_prod (fun r _ => multichoose_nonneg (hc r).le _) fun r _ => ?_
      have hnpos : 0 < n r := Nat.cast_pos.mp ((mul_pos hε hL).trans_le (hn r))
      rw [← Real.rpow_neg_eq_inv_rpow]
      refine (multichoose_le_eval (hc r) ht ht₁ hnpos).trans ?_
      rw [div_eq_mul_inv, mul_comm (c r) (n r : ℝ)⁻¹]
      have hlocal : (n r : ℝ)⁻¹ * c r ≤ (ε * L)⁻¹ * Real.exp (c r) :=
        mul_le_mul (inv_anti₀ (mul_pos hε hL) (hn r))
          (by linarith [Real.add_one_le_exp (c r)]) (hc r).le (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlocal (by positivity)) (by positivity)
    _ = (ε * L)⁻¹ ^ s * Real.exp (∑ r, c r) *
        (t ^ ∑ r, n r)⁻¹ * (1 - t)⁻¹ ^ (∑ r, c r) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
        ← Real.rpow_sum_of_pos (inv_pos.mpr hrest), Finset.prod_pow_eq_pow_sum]
      rw [inv_pow, mul_pow]
    _ ≤ (ε * L)⁻¹ ^ s * Real.exp q * Real.exp (U * H) * B ^ q := by
      have hpower := (Real.rpow_le_rpow (inv_nonneg.mpr hrest.le) hB
        (Finset.sum_nonneg fun r _ => (hc r).le)).trans
        (Real.rpow_le_rpow_of_exponent_le hB₁ hq)
      gcongr
    _ = _ := by rw [Real.exp_add]; ring

/-- A single constant bounds the sum of all modes in the moving window. -/
theorem retainedModerateDiagram_of_windowEnvelope {s : ℕ} (hs : 0 < s)
    {ε M A : ℝ} (hε : 0 < ε) (hM : 0 < M) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N K E h : ℕ}, 0 < N → 0 < K → 0 < h → E ≤ 3 * h + s →
      ∀ (n : Fin s → ℕ), powerWindow N K ε M n → h ≤ 6 * ∑ r, n r →
      ∀ {J : Type} [Fintype J], Fintype.card J ≤ 2 ^ E →
      ∀ (c : J → Fin s → ℝ) (a : J → ℝ),
      (∀ j r, 0 < c j r) → (∀ j, ∑ r, c j r ≤ 3 / 2 * (h : ℝ) + s) →
      (∀ j, a j ≤ A ^ E * (((K : ℝ) + 1) / (N : ℝ)) ^ h *
        ∏ r, Ring.multichoose (c j r) (n r)) →
      (∑ j, a j) ≤ (C * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h := by
  let U : ℝ := (s : ℝ) * M
  let B : ℝ := 6 * U + 1
  let C₀ := max 1 (ε⁻¹ ^ s) * Real.exp (U + 3 / 2 + s) * B ^ (3 / 2 + (s : ℝ))
  have hU : 0 ≤ U := (mul_pos (Nat.cast_pos.mpr hs) hM).le
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨(2 * A) ^ (3 + s) * 4 * C₀, by positivity, ?_⟩
  intro N K E h hN hK hh hsize n hn hmoderate J _ hcard c a hc hsum ha
  let L := edgeScale N K
  let q : ℝ := 3 / 2 * (h : ℝ) + s
  have hL : 0 < L := edgeScale_pos hN hK
  have hhR : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  have hOne : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hnLower (r : Fin s) : ε * L ≤ (n r : ℝ) :=
    (le_div_iff₀ hL).mp (hn r).2.1
  have hp : ((∑ r, n r : ℕ) : ℝ) ≤ U * L := by
    simpa only [Nat.cast_sum] using (powerWindow_sum_bounds hN hK hn).2
  have hcut : (h : ℝ) ≤ 6 * U * L := by
    have hcut' : (h : ℝ) ≤ 6 * ((∑ r, n r : ℕ) : ℝ) := by exact_mod_cast hmoderate
    linarith
  have hcancel : (L ^ (-3 / 2 : ℝ)) ^ h * L⁻¹ ^ s * L ^ q = 1 := by
    rw [← Real.rpow_natCast (L ^ (-3 / 2 : ℝ)) h, ← Real.rpow_mul hL.le,
      ← Real.rpow_natCast L⁻¹ s, ← Real.rpow_neg_eq_inv_rpow,
      ← Real.rpow_add hL, ← Real.rpow_add hL]
    convert Real.rpow_zero L using 2
    dsimp [q]
    ring
  have hExp : Real.exp (U * (h : ℝ) + q) ≤ Real.exp (U + 3 / 2 + s) ^ h := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    dsimp [q]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (sub_nonneg.mpr hOne)]
  have hBpow : B ^ q ≤ (B ^ (3 / 2 + (s : ℝ))) ^ h := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hB)]
    apply Real.rpow_le_rpow_of_exponent_le hB
    dsimp [q]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (sub_nonneg.mpr hOne)]
  have hHpow : (h : ℝ) ^ (-q) ≤ ((h : ℝ) ^ (-3 / 2 : ℝ)) ^ h := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hhR.le]
    apply Real.rpow_le_rpow_of_exponent_le hOne
    dsimp [q]
    linarith [Nat.cast_nonneg (α := ℝ) s]
  have hbound (j : J) : a j ≤ A ^ E * (4 * C₀ * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h := by
    have hprod := windowBinomialProduct_le hε hL hhR n hnLower hp hcut (c j) (hc j) (hsum j)
    have hratio := (factorRatio_edgeScale_bounds hN hK).2
    calc
      _ ≤ A ^ E * (4 * L ^ (-3 / 2 : ℝ)) ^ h *
          ((ε * L)⁻¹ ^ s * Real.exp (U * (h : ℝ) + q) * (B * L / h) ^ q) := by
        refine (ha j).trans ?_
        gcongr
        exact Finset.prod_nonneg fun r _ => multichoose_nonneg (hc j r).le _
      _ = A ^ E * (4 : ℝ) ^ h * ε⁻¹ ^ s * Real.exp (U * (h : ℝ) + q) *
          B ^ q * (h : ℝ) ^ (-q) := by
        rw [Real.div_rpow (by positivity) hhR.le, Real.mul_rpow (by positivity) hL.le,
          div_eq_mul_inv (B ^ q * L ^ q), ← Real.rpow_neg hhR.le, mul_inv, mul_pow, mul_pow]
        calc
          _ = (A ^ E * (4 : ℝ) ^ h * ε⁻¹ ^ s * Real.exp (U * (h : ℝ) + q) * B ^ q *
              (h : ℝ) ^ (-q)) * ((L ^ (-3 / 2 : ℝ)) ^ h * L⁻¹ ^ s * L ^ q) := by ring
          _ = _ := by rw [hcancel, mul_one]
      _ ≤ _ := by
        have hεpow := (le_max_right 1 (ε⁻¹ ^ s)).trans (le_self_pow₀ (le_max_left ..) hh.ne')
        simp only [mul_pow, C₀, ← mul_assoc]
        gcongr
  have hsize' : E ≤ (3 + s) * h := by
    rw [add_mul]
    exact hsize.trans (Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left s hh) _)
  calc
    _ ≤ (Fintype.card J : ℝ) * (A ^ E * (4 * C₀ * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h) := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hbound j))
    _ ≤ (2 : ℝ) ^ E * (A ^ E * (4 * C₀ * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (2 * A) ^ E * (4 * C₀ * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h := by rw [mul_pow]; ring
    _ ≤ (2 * A) ^ ((3 + s) * h) * (4 * C₀ * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hsize') (by positivity)
    _ = _ := by
      rw [pow_mul, ← mul_pow]
      congr 1
      ring

/-- The retained-map cardinality bound and per-map estimate give the
numerical summable majorant on the actual positive-defect sum. -/
theorem retainedModerateDiagramSum_le {Γ : Type*} [Fintype Γ] {s h : ℕ}
    (hh : 0 < h) {A : ℕ} (hcard : Fintype.card Γ ≤ (A * h) ^ h)
    (a : Γ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ q, a q ≤ (C * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h) :
    (∑ q, a q) ≤ Tails.moderateMajorant (2 * (A : ℝ) * C) s h := by
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have hOne : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hcardR : (Fintype.card Γ : ℝ) ≤ ((A : ℝ) * h) ^ h := by exact_mod_cast hcard
  have hPower : (h : ℝ) * (h : ℝ) ^ (-3 / 2 : ℝ) = (h : ℝ) ^ (-1 / 2 : ℝ) := by
    calc
      _ = (h : ℝ) ^ (1 : ℝ) * (h : ℝ) ^ (-3 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hhR]; norm_num
  have hShift : (h : ℝ) ^ (-1 / 2 : ℝ) ≤
      2 * ((h : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
    calc
      _ ≤ (((h : ℝ) + 1) / 2) ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * ((h : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_div, neg_neg, mul_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = _ := Real.rpow_one _
  have hExp : -1 / 2 * (h : ℝ) ≤ -(h : ℝ) / 2 + 3 * (s : ℝ) / 2 + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) s]
  calc
    _ ≤ (Fintype.card Γ : ℝ) * (C * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun q _ => ha q)
    _ ≤ ((A : ℝ) * h) ^ h * (C * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h :=
      mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = ((A : ℝ) * C * ((h : ℝ) ^ (-1 / 2 : ℝ))) ^ h := by
      rw [← mul_pow, ← hPower]
      congr 1
      ring
    _ ≤ ((A : ℝ) * C * (2 * ((h : ℝ) + 1) ^ (-1 / 2 : ℝ))) ^ h :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hShift (by positivity)) h
    _ = (2 * (A : ℝ) * C) ^ h *
        ((h : ℝ) + 1) ^ (-1 / 2 * (h : ℝ)) := by
      rw [Real.rpow_mul (by positivity), Real.rpow_natCast, ← mul_pow]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hExp) (by positivity)

end
end GinibreProducts.Limits
