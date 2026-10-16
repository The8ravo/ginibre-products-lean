import GinibreProducts.Tails.InitialMajorant
import GinibreProducts.Model.ScaleAsymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Factorial tail on a compact power window

The total power `p` is the sum of the actual trace powers.  The deterministic
window bounds make the constant independent of the factor count and the
individual admissible power vector.  This file bounds only the factorial
majorant; the matching-count comparison is proved separately.
-/

set_option autoImplicit false

open scoped BigOperators Topology
open Filter

namespace GinibreProducts.Tails
noncomputable section

/-- Finite high-defect tail of the factorial majorant, with an explicit
constant depending only on the fixed upper edge-window endpoint. -/
theorem factorialMajorant_powerWindow_tail
    {s N K : ℕ} {ε M : ℝ} (n : Fin s → ℕ)
    (hN : 0 < N) (hK : 0 < K) (hs : 0 < s)
    (hε : 0 < ε) (hεM : ε < M)
    (hw : powerWindow N K ε M n)
    (hlarge : 16 * ((s : ℝ) * M) ^ 3 ≤
      ((∑ j, n j : ℕ) : ℝ))
    (t : ℕ) :
    (∑ i ∈ Finset.range t,
      factorialMajorant N K (∑ j, n j) ((6 * (∑ j, n j) + 1) + i)) ≤
      2 * ((3 ^ 8 * (16 * ((s : ℝ) * M) ^ 3) ^ 3) /
        (((∑ j, n j : ℕ) : ℝ) ^ 2)) ^ (∑ j, n j) := by
  let p : ℕ := ∑ j, n j
  let C : ℝ := (s : ℝ) * M
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hM : 0 < M := lt_trans hε hεM
  have hscale := edgeScale_pos hN hK
  have hbounds := powerWindow_sum_bounds hN hK hw
  have hpcast : (p : ℝ) = ∑ j, (n j : ℝ) := by
    simp [p]
  have hpR : (0 : ℝ) < p := by
    rw [hpcast]
    have hlow : 0 < (s : ℝ) * ε * edgeScale N K :=
      mul_pos (mul_pos hsR hε) hscale
    exact lt_of_lt_of_le hlow hbounds.1
  have hp : 1 ≤ p := by
    have hpNat : 0 < p := by exact_mod_cast hpR
    omega
  have hupper : (p : ℝ) ≤ C * edgeScale N K := by
    change (p : ℝ) ≤ ((s : ℝ) * M) * edgeScale N K
    rw [hpcast]
    exact hbounds.2
  have hlarge' : 16 * C ^ 3 ≤ (p : ℝ) := by simpa [C, p] using hlarge
  have hgeo := factorialMajorant_large_tail_window hN hK hp hupper hlarge' t
  have hfirst := factorialMajorant_initial_window hN hK hp hupper hlarge'
  calc
    (∑ i ∈ Finset.range t,
      factorialMajorant N K p ((6 * p + 1) + i))
        ≤ 2 * factorialMajorant N K p (6 * p + 1) := hgeo
    _ ≤ 2 * ((3 ^ 8 * (16 * C ^ 3) ^ 3) / (p : ℝ) ^ 2) ^ p :=
      mul_le_mul_of_nonneg_left hfirst (by norm_num)

/-- The numerical threshold for the factorial tail is eventually uniform
over all admissible power vectors.  This theorem still has a finite tail
parameter `t`, matching the finite support of the original matching count. -/
theorem factorialMajorant_powerWindow_tail_eventually
    {s : ℕ} {K : ℕ → ℕ} (hK : sublinearFactors K) (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) :
    ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n → ∀ t : ℕ,
        (∑ i ∈ Finset.range t,
          factorialMajorant N (K N) (∑ j, n j)
            ((6 * (∑ j, n j) + 1) + i)) ≤
          2 * ((3 ^ 8 * (16 * ((s : ℝ) * M) ^ 3) ^ 3) /
            (((∑ j, n j : ℕ) : ℝ) ^ 2)) ^ (∑ j, n j) := by
  let C : ℝ := (s : ℝ) * M
  let D : ℝ := (s : ℝ) * ε
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (Nat.cast_pos.mpr hs) hε
  have hscale :=
    (edgeScale_tendsto_atTop hK).eventually_ge_atTop (16 * C ^ 3 / D)
  filter_upwards [eventually_gt_atTop 0, hscale] with N hN ha
  intro n hw t
  have hKn : 0 < K N := hK.1 N hN
  have hsum := powerWindow_sum_bounds hN hKn hw
  have hbound : 16 * C ^ 3 ≤ ((∑ j, n j : ℕ) : ℝ) := by
    have hmul : 16 * C ^ 3 ≤ D * edgeScale N (K N) := by
      calc
        16 * C ^ 3 ≤ edgeScale N (K N) * D := (div_le_iff₀ hD).mp ha
        _ = D * edgeScale N (K N) := mul_comm _ _
    calc
      16 * C ^ 3 ≤ D * edgeScale N (K N) := hmul
      _ = (s : ℝ) * ε * edgeScale N (K N) := by rfl
      _ ≤ ∑ j, (n j : ℝ) := hsum.1
      _ = ((∑ j, n j : ℕ) : ℝ) := by simp
  exact factorialMajorant_powerWindow_tail n hN hKn hs hε hεM hw
    (by simpa [C] using hbound) t

/-- The explicit amplitude in the finite bound tends to zero as the total
power grows.  This uses a geometric comparison once `p² ≥ 2C`. -/
theorem factorialMajorant_amplitude_tendsto_zero {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun p : ℕ => 2 * (C / (p : ℝ) ^ 2) ^ p)
      atTop (𝓝 0) := by
  have hlarge : ∀ᶠ p : ℕ in atTop, (1 : ℝ) ≤ p ∧ 2 * C ≤ (p : ℝ) := by
    have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (max 1 (2 * C))
    filter_upwards [hp] with p hp
    exact ⟨le_trans (le_max_left (1 : ℝ) (2 * C)) hp,
      le_trans (le_max_right (1 : ℝ) (2 * C)) hp⟩
  have hgeometric : Tendsto (fun p : ℕ => ((1 / 2 : ℝ) ^ p))
      atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsmall : Tendsto (fun p : ℕ => (C / (p : ℝ) ^ 2) ^ p)
      atTop (𝓝 0) := by
    apply squeeze_zero'
      (Eventually.of_forall fun p => pow_nonneg (div_nonneg hC (sq_nonneg _)) _)
      ?_ hgeometric
    filter_upwards [hlarge] with p hp
    have hp0 : (0 : ℝ) < p := by linarith [hp.1]
    have hp2 : 2 * C ≤ (p : ℝ) ^ 2 := by
      have hpp : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith [hp.1]
      linarith [hp.2]
    have hbase : C / (p : ℝ) ^ 2 ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ (pow_pos hp0 2)).2
      nlinarith
    exact pow_le_pow_left₀ (div_nonneg hC (sq_nonneg _)) hbase p
  simpa only [mul_zero] using hsmall.const_mul 2

/-- The factorial high-defect majorant has a uniform finite-tail bound which
vanishes with `N`.  The threshold in `N` precedes both the admissible powers
and the finite support length. -/
theorem factorialMajorant_powerWindow_tail_uniformly_small
    {s : ℕ} {K : ℕ → ℕ} (hK : sublinearFactors K) (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n → ∀ t : ℕ,
        (∑ i ∈ Finset.range t,
          factorialMajorant N (K N) (∑ j, n j)
            ((6 * (∑ j, n j) + 1) + i)) < η := by
  let C : ℝ := (s : ℝ) * M
  let D : ℝ := (s : ℝ) * ε
  let A : ℝ := 3 ^ 8 * (16 * C ^ 3) ^ 3
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (Nat.cast_pos.mpr hs) hε
  have hM : 0 < M := lt_trans hε hεM
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (Nat.cast_pos.mpr hs) hM
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hdecay : ∀ᶠ p : ℕ in atTop,
      2 * (A / (p : ℝ) ^ 2) ^ p < η :=
    (factorialMajorant_amplitude_tendsto_zero hA).eventually
      (Iio_mem_nhds hη)
  obtain ⟨P, hP⟩ := eventually_atTop.1 hdecay
  have hscale :=
    (edgeScale_tendsto_atTop hK).eventually_ge_atTop ((P : ℝ) / D)
  filter_upwards [factorialMajorant_powerWindow_tail_eventually hK hs hε hεM,
    eventually_gt_atTop 0, hscale] with N htail hN ha
  intro n hw t
  have hKn : 0 < K N := hK.1 N hN
  have hsum := powerWindow_sum_bounds hN hKn hw
  have hPReal : (P : ℝ) ≤ ((∑ j, n j : ℕ) : ℝ) := by
    calc
      (P : ℝ) ≤ D * edgeScale N (K N) := by
        calc
          (P : ℝ) ≤ edgeScale N (K N) * D := (div_le_iff₀ hD).mp ha
          _ = D * edgeScale N (K N) := mul_comm _ _
      _ = (s : ℝ) * ε * edgeScale N (K N) := by rfl
      _ ≤ ∑ j, (n j : ℝ) := hsum.1
      _ = ((∑ j, n j : ℕ) : ℝ) := by simp
  have hPNat : P ≤ ∑ j, n j := by exact_mod_cast hPReal
  calc
    (∑ i ∈ Finset.range t,
      factorialMajorant N (K N) (∑ j, n j)
        ((6 * (∑ j, n j) + 1) + i))
        ≤ 2 * ((3 ^ 8 * (16 * ((s : ℝ) * M) ^ 3) ^ 3) /
          (((∑ j, n j : ℕ) : ℝ) ^ 2)) ^ (∑ j, n j) := htail n hw t
    _ < η := by simpa only [A, C] using hP _ hPNat

end
end GinibreProducts.Tails
