import GinibreProducts.Estimates.BinomialCDF
import GinibreProducts.Estimates.BinomialPairing
import GinibreProducts.Estimates.BinomialHalfAssembly
import GinibreProducts.Estimates.BinomialTail
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
Finite decomposition of the one-face cycle binomial law around its two central
atoms.  The radius is at most `n - 1`, so both displayed windows lie in the
support for every positive factor count `K`.  The tails contain all remaining
atoms, including an empty tail when its endpoints coincide.
-/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

/-- The `R` atoms immediately below the lower central atom. -/
def cycleLeftWindow (K n R : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 1 (R + 1), cycleBinomialMass K n (n - 1 - r)

/-- The `R` atoms immediately above the upper central atom. -/
def cycleRightWindow (K n R : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 1 (R + 1), cycleBinomialMass K n (n + r)

/-- All atoms strictly below the displayed left window. -/
def cycleLeftTail (K n R : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n - 1 - R), cycleBinomialMass K n j

/-- All atoms strictly above the displayed right window, up to the support
endpoint. -/
def cycleRightTail (K n R : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico (n + R + 1) (cycleTrials K n + 1),
    cycleBinomialMass K n j

lemma cycleLeftWindow_nonneg (K n R : ℕ) : 0 ≤ cycleLeftWindow K n R := by
  unfold cycleLeftWindow
  exact Finset.sum_nonneg fun r _ => cycleBinomialMass_nonneg K n _

lemma cycleRightWindow_nonneg (K n R : ℕ) : 0 ≤ cycleRightWindow K n R := by
  unfold cycleRightWindow
  exact Finset.sum_nonneg fun r _ => cycleBinomialMass_nonneg K n _

lemma cycleLeftTail_nonneg (K n R : ℕ) : 0 ≤ cycleLeftTail K n R := by
  unfold cycleLeftTail
  exact Finset.sum_nonneg fun j _ => cycleBinomialMass_nonneg K n _

lemma cycleRightTail_nonneg (K n R : ℕ) : 0 ≤ cycleRightTail K n R := by
  unfold cycleRightTail
  exact Finset.sum_nonneg fun j _ => cycleBinomialMass_nonneg K n _

private lemma window_right_endpoint_le_support {K n R : ℕ}
    (hK : 0 < K) (hn : 0 < n) (hR : R ≤ n - 1) :
    n + R + 1 ≤ cycleTrials K n + 1 := by
  have hmul : 2 * n ≤ (K + 1) * n :=
    Nat.mul_le_mul_right n (by omega : 2 ≤ K + 1)
  have htrials : cycleTrials K n + 1 = (K + 1) * n := by
    unfold cycleTrials
    omega
  omega

private lemma left_window_eq_interval {K n R : ℕ}
    (hn : 0 < n) (hR : R ≤ n - 1) :
    cycleLeftWindow K n R =
      ∑ j ∈ Finset.Ico (n - 1 - R) (n - 1), cycleBinomialMass K n j := by
  let f : ℕ → ℝ := cycleBinomialMass K n
  have hreflect :
      (∑ r ∈ Finset.Ico 1 (R + 1), f ((n - 1) - r)) =
        ∑ j ∈ Finset.Ico ((n - 1) + 1 - (R + 1)) ((n - 1) + 1 - 1), f j :=
    Finset.sum_Ico_reflect f 1 (by omega : R + 1 ≤ (n - 1) + 1)
  have hleft : (n - 1) + 1 - (R + 1) = n - 1 - R := by omega
  have hright : (n - 1) + 1 - 1 = n - 1 := by omega
  simpa only [cycleLeftWindow, f, hleft, hright] using hreflect

private lemma right_window_eq_interval (K n R : ℕ) :
    cycleRightWindow K n R =
      ∑ j ∈ Finset.Ico (n + 1) (n + R + 1), cycleBinomialMass K n j := by
  let f : ℕ → ℝ := cycleBinomialMass K n
  have hshift :
      (∑ r ∈ Finset.Ico 1 (R + 1), f (n + r)) =
        ∑ j ∈ Finset.Ico (1 + n) (R + 1 + n), f j :=
    Finset.sum_Ico_add f 1 (R + 1) n
  have hlo : 1 + n = n + 1 := by omega
  have hhi : R + 1 + n = n + R + 1 := by omega
  simpa only [cycleRightWindow, f, hlo, hhi] using hshift

/-- The CDF ends just before the lower central atom. -/
lemma cycleBinomialCDF_eq_leftTail_add_leftWindow {K n R : ℕ}
    (hn : 0 < n) (hR : R ≤ n - 1) :
    cycleBinomialCDF K n = cycleLeftTail K n R + cycleLeftWindow K n R := by
  rw [cycleBinomialCDF_eq_sum]
  have hle : n - 1 - R ≤ n - 1 := by omega
  rw [← Finset.sum_range_add_sum_Ico (cycleBinomialMass K n) hle]
  rw [cycleLeftTail, left_window_eq_interval hn hR]

/-- The two atoms at `n - 1` and `n` have the same exact mass. -/
lemma cycleBinomialMass_two_centers_eq {K n : ℕ}
    (hK : 0 < K) (hn : 0 < n) :
    cycleBinomialMass K n (n - 1) = cycleBinomialMass K n n := by
  exact cycleBinomialMass_central_eq K n hK hn

/-- Exact partition of all binomial mass into two central atoms, paired
windows, and the two tails. -/
lemma cycleBinomialMass_window_partition {K n R : ℕ}
    (hK : 0 < K) (hn : 0 < n) (hR : R ≤ n - 1) :
    1 = 2 * cycleBinomialMass K n (n - 1) +
      cycleLeftWindow K n R + cycleRightWindow K n R +
      cycleLeftTail K n R + cycleRightTail K n R := by
  let f : ℕ → ℝ := cycleBinomialMass K n
  let b : ℕ := n - 1
  let a : ℕ := b - R
  let e : ℕ := n + R + 1
  let t : ℕ := cycleTrials K n + 1
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hne : n + 1 ≤ e := by dsimp [e]; omega
  have het : e ≤ t := by
    dsimp [e, t]
    exact window_right_endpoint_le_support hK hn hR
  have hb : b + 1 = n := by dsimp [b]; omega
  have hprefix : (∑ j ∈ Finset.range (n + 1), f j) =
      (∑ j ∈ Finset.range b, f j) + f b + f n := by
    calc
      (∑ j ∈ Finset.range (n + 1), f j) =
          (∑ j ∈ Finset.range n, f j) + f n := Finset.sum_range_succ f n
      _ = (∑ j ∈ Finset.range b, f j) + f b + f n := by
        rw [← hb, Finset.sum_range_succ]
  have hfull : (∑ j ∈ Finset.range t, f j) =
      (∑ j ∈ Finset.range a, f j) +
      (∑ j ∈ Finset.Ico a b, f j) + f b + f n +
      (∑ j ∈ Finset.Ico (n + 1) e, f j) +
      (∑ j ∈ Finset.Ico e t, f j) := by
    calc
      (∑ j ∈ Finset.range t, f j) =
          (∑ j ∈ Finset.range e, f j) +
            (∑ j ∈ Finset.Ico e t, f j) :=
        (Finset.sum_range_add_sum_Ico f het).symm
      _ = ((∑ j ∈ Finset.range (n + 1), f j) +
            (∑ j ∈ Finset.Ico (n + 1) e, f j)) +
            (∑ j ∈ Finset.Ico e t, f j) := by
        rw [Finset.sum_range_add_sum_Ico f hne]
      _ = (∑ j ∈ Finset.range a, f j) +
          (∑ j ∈ Finset.Ico a b, f j) + f b + f n +
          (∑ j ∈ Finset.Ico (n + 1) e, f j) +
          (∑ j ∈ Finset.Ico e t, f j) := by
        rw [hprefix, ← Finset.sum_range_add_sum_Ico f hab]
  have hcenters := cycleBinomialMass_two_centers_eq hK hn
  have hleft := left_window_eq_interval (K := K) hn hR
  have hright := right_window_eq_interval K n R
  rw [← cycleBinomialMass_sum K n]
  dsimp [f, a, b, e, t] at hfull
  rw [← hcenters] at hfull
  rw [hleft, hright]
  dsimp [cycleLeftTail, cycleRightTail]
  linear_combination hfull

/-- A paired-window error can use the right-window mass as a weight bounded
by one, uniformly in both `K` and `R`. -/
lemma cycleRightWindow_le_one {K n R : ℕ}
    (hK : 0 < K) (hn : 0 < n) (hR : R ≤ n - 1) :
    cycleRightWindow K n R ≤ 1 := by
  have hpartition := cycleBinomialMass_window_partition hK hn hR
  have hcenter := cycleBinomialMass_nonneg K n (n - 1)
  have hleft := cycleLeftWindow_nonneg K n R
  have hleftTail := cycleLeftTail_nonneg K n R
  have hrightTail := cycleRightTail_nonneg K n R
  linarith

/-- Summing the pointwise cubic skew estimate costs no factor depending on
the number of pairs: the right-window mass is at most one. -/
lemma cycleWindow_pairing_error_le {K n R : ℕ}
    (hK : 0 < K) (hn : 0 < n) (hR : R ≤ n - 1) :
    |cycleLeftWindow K n R - cycleRightWindow K n R| ≤
      cyclePairedCubicAllowance n (R + 1) := by
  let E := cyclePairedCubicAllowance n (R + 1)
  have hpoint (r : ℕ) (hr : r ∈ Finset.Ico 1 (R + 1)) :
      cycleBinomialMass K n (n + r) -
          cycleBinomialMass K n (n - 1 - r) ≤
        E * cycleBinomialMass K n (n + r) := by
    have hrR : r ≤ R := by
      have := Finset.mem_Ico.mp hr
      omega
    have hrn : r < n := by omega
    have hallowance : cyclePairedCubicAllowance n r ≤ E := by
      have hreal : (r : ℝ) ≤ (((R + 1 : ℕ) : ℝ)) := by
        exact_mod_cast (show r ≤ R + 1 by omega)
      have hpow : (r : ℝ) ^ 3 ≤ (((R + 1 : ℕ) : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hreal 3
      dsimp [E, cyclePairedCubicAllowance]
      apply (div_le_div_iff_of_pos_right (by positivity :
        (0 : ℝ) < (n : ℝ) ^ 2)).2
      exact mul_le_mul_of_nonneg_left hpow (by norm_num)
    have hmass := cycleBinomialMass_nonneg K n (n + r)
    exact (cycleBinomialMass_paired_deficit_bound K n r hK hn hrn).trans
      (mul_le_mul_of_nonneg_right hallowance hmass)
  have hleftRight : cycleLeftWindow K n R ≤ cycleRightWindow K n R := by
    unfold cycleLeftWindow cycleRightWindow
    apply Finset.sum_le_sum
    intro r hr
    have hrR : r ≤ R := by
      have := Finset.mem_Ico.mp hr
      omega
    exact cycleBinomialMass_paired_le K n r hK hn (by omega)
  have hdeficit : cycleRightWindow K n R - cycleLeftWindow K n R ≤
      E * cycleRightWindow K n R := by
    unfold cycleRightWindow cycleLeftWindow
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum hpoint
  have hE : 0 ≤ E := cyclePairedCubicAllowance_nonneg n (R + 1)
  have hweight : E * cycleRightWindow K n R ≤ E := by
    have hRle := cycleRightWindow_le_one hK hn hR
    nlinarith [mul_nonneg hE (sub_nonneg.mpr hRle)]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hleftRight)]
  exact hdeficit.trans hweight

/-- The explicit range tails in this file are exactly the conditional-sum
tail used for the second-moment estimate. -/
lemma cycleWindow_tails_eq_paired {K n R : ℕ}
    (hK : 0 < K) (hn : 0 < n) (hR : R ≤ n - 1) :
    cycleLeftTail K n R + cycleRightTail K n R = cyclePairedTailMass K n R := by
  let a : ℕ := n - 1 - R
  let e : ℕ := n + R + 1
  let t : ℕ := cycleTrials K n + 1
  have het : e ≤ t := window_right_endpoint_le_support hK hn hR
  have hat : a ≤ t := by
    have hae : a ≤ e := by dsimp [a, e]; omega
    exact hae.trans het
  have hleftset : (Finset.range t).filter (fun j => j < a) = Finset.range a := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hrightset :
      (Finset.range t).filter (fun j => e ≤ j) = Finset.Ico e t := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have hleftsum :
      (∑ j ∈ Finset.range t,
        if j < a then cycleBinomialMass K n j else 0) = cycleLeftTail K n R := by
    rw [← Finset.sum_filter, hleftset]
    rfl
  have hrightsum :
      (∑ j ∈ Finset.range t,
        if e ≤ j then cycleBinomialMass K n j else 0) = cycleRightTail K n R := by
    rw [← Finset.sum_filter, hrightset]
    rfl
  rw [cyclePairedTailMass_eq_left_add_right K n R]
  dsimp [a, e, t] at hleftsum hrightsum
  rw [hleftsum, hrightsum]

lemma cycleWindow_tails_le {K n R : ℕ}
    (hK : 0 < K) (hn : 0 < n) (hR : R ≤ n - 1) :
    cycleLeftTail K n R + cycleRightTail K n R ≤
      (n : ℝ) / (((R + 1 : ℕ) : ℝ) ^ 2) := by
  rw [cycleWindow_tails_eq_paired hK hn hR]
  exact cyclePairedTailMass_le K n R hK hn

/-- The finite estimate needed to reduce the CDF theorem to local pairing
and tail estimates. -/
lemma cycleBinomialCDF_half_error_of_window {K n R : ℕ}
    (hK : 0 < K) (hn : 0 < n) (hR : R ≤ n - 1)
    {pairError tailError : ℝ}
    (hpair : |cycleLeftWindow K n R - cycleRightWindow K n R| ≤ pairError)
    (htail : cycleLeftTail K n R + cycleRightTail K n R ≤ tailError) :
    |cycleBinomialCDF K n - 1 / 2| ≤
      cycleBinomialMass K n (n - 1) + pairError / 2 + tailError / 2 := by
  have hcdf : cycleBinomialCDF K n =
      cycleLeftWindow K n R + cycleLeftTail K n R := by
    calc
      _ = cycleLeftTail K n R + cycleLeftWindow K n R :=
        cycleBinomialCDF_eq_leftTail_add_leftWindow hn hR
      _ = _ := add_comm _ _
  exact half_error_of_paired_mass
    (cycleBinomialMass_nonneg K n (n - 1))
    (cycleLeftTail_nonneg K n R)
    (cycleRightTail_nonneg K n R)
    (cycleBinomialMass_window_partition hK hn hR)
    hcdf
    hpair htail

/-- A finite error estimate valid for every positive `K` and `n` and every
radius `R ≤ n - 1`.  Choosing `R` of order `n^(7/12)` makes both explicit error
terms vanish uniformly in `K`. -/
lemma cycleBinomialCDF_half_error_bound {K n R : ℕ}
    (hK : 0 < K) (hn : 0 < n) (hR : R ≤ n - 1) :
    |cycleBinomialCDF K n - 1 / 2| ≤
      cycleBinomialMass K n (n - 1) +
      cyclePairedCubicAllowance n (R + 1) / 2 +
      ((n : ℝ) / (((R + 1 : ℕ) : ℝ) ^ 2)) / 2 := by
  exact cycleBinomialCDF_half_error_of_window hK hn hR
    (cycleWindow_pairing_error_le hK hn hR)
    (cycleWindow_tails_le hK hn hR)

end

end GinibreProducts
