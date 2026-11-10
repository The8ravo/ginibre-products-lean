import GinibreProducts.Probability.LayerEndpointBridge
import GinibreProducts.Ribbon.TraceWeight
import GinibreProducts.Ribbon.TraceConnected
import GinibreProducts.Tails.MatchingRow
import GinibreProducts.Model.ScaleComparison
import Mathlib.Analysis.SpecialFunctions.Exp

/-! An exponential tilt bounds the high-defect contribution of the actual Wick
matchings. The tilt depends only on the dimension, the factor count and the total
power. -/

set_option autoImplicit false
open Filter
open scoped BigOperators Topology

namespace GinibreProducts.Tails
noncomputable section

def highDefectTilt (K p : ℕ) : ℝ := (((K : ℝ) + 1) * (p : ℝ))⁻¹

theorem mul_highDefectTilt (K p : ℕ) (hp : 0 < p) :
    ((K : ℝ) + 1) * (p : ℝ) ^ 2 * highDefectTilt K p = p := by
  have hpR : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  unfold highDefectTilt
  field_simp

private theorem rho_le_inv_succ {K : ℕ} (hK : 0 < K) :
    rho K ≤ ((K : ℝ) + 1)⁻¹ := by
  have hpos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  apply inv_anti₀ (by positivity)
  rw [lambda, pow_succ]
  apply (le_div_iff₀ (pow_pos hpos _)).mpr
  rw [mul_comm ((K : ℝ) + 1)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hpos.le (by linarith) K) (by positivity)

private theorem scaled_power_cube_le {N K p : ℕ} {C : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hC : 0 ≤ C) (hp : (p : ℝ) ≤ C * edgeScale N K) :
    (((K : ℝ) + 1) / N) ^ 2 * (p : ℝ) ^ 3 ≤ 16 * C ^ 3 := by
  calc
    _ ≤ (((K : ℝ) + 1) / N) ^ 2 * (C * edgeScale N K) ^ 3 := by gcongr
    _ = ((((K : ℝ) + 1) / N) ^ 2 * edgeScale N K ^ 3) * C ^ 3 := by ring
    _ = 2 * (((K : ℝ) + 1) / K) ^ 3 * C ^ 3 := by
      rw [factorRatio_sq_mul_edgeScale_cube hN hK]
    _ ≤ 2 * (2 : ℝ) ^ 3 * C ^ 3 := by
      gcongr
      exact (one_le_factorSuccessorRatio_le_two hK).2
    _ = _ := by norm_num

private theorem highDefectTilt_window_bound {N K p : ℕ} {D : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hp : 0 < p)
    (hscaled : (((K : ℝ) + 1) / N) ^ 2 * (p : ℝ) ^ 3 ≤ D) (hD : D ≤ (p : ℝ)) :
    0 < highDefectTilt K p ∧ highDefectTilt K p ≤ 1 ∧
    1 ≤ highDefectTilt K p * N ∧
    (rho K * N * Real.exp 1 / (highDefectTilt K p * N) ^ 7) ≤
      Real.exp 1 * D ^ 3 / (p : ℝ) ^ 2 := by
  let r : ℝ := ((K : ℝ) + 1) / N
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hr : 0 < r := by dsimp [r]; positivity
  have htilt : highDefectTilt K p * N = (r * (p : ℝ))⁻¹ := by
    unfold highDefectTilt r
    field_simp [(Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne']
  have hsmall : r * (p : ℝ) ≤ 1 := by
    apply (sq_le_one_iff₀ (mul_nonneg hr.le hpR.le)).mp
    apply (mul_le_mul_iff_of_pos_right hpR).mp
    calc
      _ = r ^ 2 * (p : ℝ) ^ 3 := by ring
      _ ≤ D := hscaled
      _ ≤ _ := by simpa using hD
  refine ⟨by unfold highDefectTilt; positivity,
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) K]) hp1),
    by rw [htilt]; exact (one_le_inv₀ (mul_pos hr hpR)).2 hsmall, ?_⟩
  have hR : rho K * (N : ℝ) ≤ r⁻¹ := by
    change rho K * (N : ℝ) ≤ (((K : ℝ) + 1) / N)⁻¹
    rw [inv_div, div_eq_mul_inv, mul_comm (N : ℝ)]
    exact mul_le_mul_of_nonneg_right (rho_le_inv_succ hK) (Nat.cast_nonneg N)
  rw [htilt, inv_pow, div_inv_eq_mul]
  calc
    _ ≤ r⁻¹ * Real.exp 1 * (r * (p : ℝ)) ^ 7 := by gcongr
    _ = Real.exp 1 * (r ^ 2 * (p : ℝ) ^ 3) ^ 3 / (p : ℝ) ^ 2 := by
      field_simp [hr.ne', hpR.ne']
    _ ≤ _ := by gcongr

/-- A single dimension threshold controls the tilt for every admissible power vector. -/
theorem highDefectTilt_powerWindow_uniformly_small
    {s : ℕ} {K : ℕ → ℕ} (hK : sublinearFactors K) (hs : 0 < s)
    {ε M η : ℝ} (hε : 0 < ε) (hεM : ε < M) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ, powerWindow N (K N) ε M n →
      let p := ∑ j, n j
      0 < highDefectTilt (K N) p ∧ highDefectTilt (K N) p ≤ 1 ∧
        1 ≤ highDefectTilt (K N) p * N ∧
        (rho (K N) * N * Real.exp 1 / (highDefectTilt (K N) p * N) ^ 7) ^ p < η := by
  let C : ℝ := (s : ℝ) * M
  let D : ℝ := 16 * C ^ 3
  let L : ℝ := (s : ℝ) * ε
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg s) (hε.trans hεM).le
  have hL : 0 < L := mul_pos (Nat.cast_pos.mpr hs) hε
  let E := Real.exp 1 * D ^ 3
  let q := min 1 (η / 2)
  have hq : 0 < q := lt_min (by norm_num) (by positivity)
  let B := max 1 (max D (E / q))
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (edgeScale_tendsto_atTop hK).eventually_ge_atTop (B / L)] with N hN hscale
  intro n hw
  let p : ℕ := ∑ j, n j
  have hKn : 0 < K N := hK.1 N hN
  have hpL : B ≤ (p : ℝ) := by
    have hsum := (powerWindow_sum_bounds hN hKn hw).1
    rw [← Nat.cast_sum] at hsum
    exact (by simpa only [mul_comm] using (div_le_iff₀ hL).mp hscale :
      B ≤ L * edgeScale N (K N)).trans hsum
  simp only [B, max_le_iff] at hpL
  obtain ⟨hp1, hpD, hE⟩ := hpL
  have hpR : 0 < (p : ℝ) := zero_lt_one.trans_le hp1
  have hp : 0 < p := Nat.cast_pos.mp hpR
  have hpupper : (p : ℝ) ≤ C * edgeScale N (K N) := by
    simpa only [p, C, Nat.cast_sum] using (powerWindow_sum_bounds hN hKn hw).2
  obtain ⟨hpos, htilt, hNtilt, hbase⟩ := highDefectTilt_window_bound hN hKn hp
    (scaled_power_cube_le hN hKn hC hpupper) hpD
  refine ⟨hpos, htilt, hNtilt, ?_⟩
  have hbase' : _ ≤ q := hbase.trans <| calc
    E / (p : ℝ) ^ 2 ≤ E / (p : ℝ) :=
      div_le_div_of_nonneg_left (by dsimp [E, D]; positivity) hpR (by nlinarith)
    _ ≤ q := (div_le_iff₀ hpR).2 (by
      simpa only [mul_comm] using (div_le_iff₀ hq).1 hE)
  have hrho := (rho_pos hKn).le
  exact ((pow_le_of_le_one (by positivity) (hbase'.trans (min_le_left ..)) hp.ne').trans
    (hbase'.trans (min_le_right ..))).trans_lt (by linarith)


end
end GinibreProducts.Tails

namespace GinibreProducts.Ribbon
noncomputable section
attribute [local instance] Classical.propDecidable

open Probability Probability.LayerMatchings Tails

/-- A graph defect cannot exceed the number of Wick edges. -/
theorem connectedGraphDefectImage_le_edgeCount
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j)
    {h : ℤ} (hh : h ∈ connectedGraphDefectImage K n) :
    h ≤ ((K * ∑ j, n j : ℕ) : ℤ) := by
  obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hh
  rw [traceGraph_defect K n M.val.val hK hn]
  exact sub_le_self _ (Int.natCast_nonneg _)

/-- Coefficients beyond the edge-count support vanish. -/
theorem connectedGraphDefectCount_eq_zero_of_edgeCount_lt
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j)
    {h : ℤ} (hh : ((K * ∑ j, n j : ℕ) : ℤ) < h) :
    connectedGraphDefectCount K n h = 0 := by
  by_contra hzero
  have hmem := (connectedGraphDefectCount_pos_iff_mem_image K n h).mp
    (Nat.pos_of_ne_zero hzero)
  exact hh.not_ge (connectedGraphDefectImage_le_edgeCount K n hK hn hmem)

private theorem grouped_high_weight_eq_sum {s : ℕ} (N K H : ℕ) (n : Fin s → ℕ) :
    (∑ h ∈ (connectedGraphDefectImage K n).filter (fun h => (H : ℤ) < h),
      (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h)) =
    ∑ M ∈ (Finset.univ : Finset (Cumulants.CompatibleTraceConnectedMatching K n)).filter
      (fun M => (H : ℤ) < (traceGraph K n M.val.val).defect),
        (N : ℝ) ^ (-(traceGraph K n M.val.val).defect) := by
  let A := Cumulants.CompatibleTraceConnectedMatching K n
  let d (M : A) := (traceGraph K n M.val.val).defect
  let T := (connectedGraphDefectImage K n).filter (fun h => (H : ℤ) < h)
  change (∑ h ∈ T, ((Finset.univ.filter (fun M : A => d M = h)).card : ℝ) *
      (N : ℝ) ^ (-h)) = ∑ M ∈ Finset.univ.filter (fun M : A => (H : ℤ) < d M),
      (N : ℝ) ^ (-d M)
  simp_rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_fiberwise_eq_sum_filter']
  congr 1
  ext M
  simp [T, d, connectedGraphDefect_mem_image]

private theorem chainDefect_eq_graphDefect {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Cumulants.CompatibleTraceConnectedMatching K n)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (matchingChainDefect (∑ j, n j) K (lowerBoundaryMatching (finiteFactorNext n))
      upperBoundaryMatching (actualFiniteLayerMatchingsEquiv K n ⟨M.val.val, M.property⟩) : ℤ) =
      ((∑ j, n j : ℕ) : ℤ) + (traceGraph K n M.val.val).defect := by
  rw [traceGraph_defect K n M.val.val hK hn]
  let A : {M : PerfectMatching (TraceExpansion.MixedTraceSlots K n) //
      WickQuotient.traceColorCompatible K n M} := ⟨M.val.val, M.property⟩
  have h := actual_finite_sum_distance_eq_defect K n A hK hn
  rw [actualFiniteMatchingChain_eq] at h
  simpa only [matchingChainDefect, matchingChain, Nat.cast_sum, Nat.cast_mul] using h

private theorem defectWeight_le_tilt {N z : ℝ} (hN : 0 < N) (hz : 0 < z)
    (hzN : 1 ≤ z * N) {p D : ℕ} {h : ℤ} (hD : (D : ℤ) = (p : ℤ) + h)
    (hlarge : ((6 * p : ℕ) : ℤ) < h) :
    N ^ (-h) ≤ N ^ p / (z * N) ^ (7 * p) * z ^ D := by
  have hdegree : 7 * p ≤ D := by omega
  have hexponent : (p : ℤ) - (D : ℤ) = -h := by omega
  calc
    N ^ (-h) = N ^ p / (z * N) ^ D * z ^ D := by
      rw [← hexponent, zpow_sub₀ hN.ne', zpow_natCast, zpow_natCast, mul_pow]
      field_simp [hz.ne', hN.ne']
    _ ≤ _ := by gcongr

private theorem highDefect_weight_le_tilt {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (hN : 0 < N) (hK : 0 < K) (hn : ∀ j, 0 < n j)
    {z : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1) (hzN : 1 ≤ z * (N : ℝ)) :
    let p := ∑ j, n j
    (lambda K)⁻¹ ^ p *
      (∑ h ∈ (connectedGraphDefectImage K n).filter (fun h => ((6 * p : ℕ) : ℤ) < h),
        (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h)) ≤
    rho K ^ p * ((N : ℝ) ^ p / (z * N) ^ (7 * p) *
      Real.exp ((K : ℝ) * (p : ℝ) ^ 2 * z)) := by
  let p := ∑ j, n j
  let A := Cumulants.CompatibleTraceConnectedMatching K n
  let d (M : A) := (traceGraph K n M.val.val).defect
  let S := (Finset.univ : Finset A).filter (fun M => ((6 * p : ℕ) : ℤ) < d M)
  let e := actualFiniteLayerMatchingsEquiv K n
  let encode : A ↪ (Fin K → PerfectMatching (Fin p × Bool)) :=
    ⟨fun M => e ⟨M.val.val, M.property⟩, fun _ _ h => Subtype.ext (Subtype.ext
      (congrArg (fun x : {m : PerfectMatching (TraceExpansion.MixedTraceSlots K n) //
        WickQuotient.traceColorCompatible K n m} => x.val) (e.injective h)))⟩
  let D := matchingChainDefect p K (lowerBoundaryMatching (finiteFactorNext n)) upperBoundaryMatching
  have hchain (M : A) : (D (encode M) : ℤ) = (p : ℤ) + d M :=
    chainDefect_eq_graphDefect K n M hK hn
  have hcoef : 0 ≤ (N : ℝ) ^ p / (z * N) ^ (7 * p) := by positivity
  dsimp only
  rw [grouped_high_weight_eq_sum N K (6 * p) n]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (rho_pos hK).le _)
  change (∑ M ∈ S, (N : ℝ) ^ (-d M)) ≤ _
  calc
    _ ≤ ∑ M ∈ S, ((N : ℝ) ^ p / (z * N) ^ (7 * p)) * z ^ D (encode M) := by
      apply Finset.sum_le_sum
      intro M hM
      exact defectWeight_le_tilt (Nat.cast_pos.mpr hN) hz hzN (hchain M) (Finset.mem_filter.mp hM).2
    _ = ((N : ℝ) ^ p / (z * N) ^ (7 * p)) * ∑ l ∈ S.map encode, z ^ D l := by
      rw [Finset.sum_map]
      exact (Finset.mul_sum S (fun M => z ^ D (encode M)) _).symm
    _ ≤ ((N : ℝ) ^ p / (z * N) ^ (7 * p)) * ∑ l, z ^ D l :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg
        (fun _ => pow_nonneg hz.le _)) hcoef
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (matchingChainTiltedSum_le_exp p K (lowerBoundaryMatching (finiteFactorNext n))
        upperBoundaryMatching (by simp [p, Nat.mul_comm]) hz.le hz₁) hcoef

/-- The grouped high-defect contribution tends to zero uniformly over the
admissible power vectors. -/
theorem connectedGraphDefectImage_high_tail_uniformly_small
    {s : ℕ} {K : ℕ → ℕ} (hK : sublinearFactors K) (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n →
        (lambda (K N))⁻¹ ^ (∑ j, n j) *
          (∑ h ∈ (connectedGraphDefectImage (K N) n).filter
              (fun h => ((6 * (∑ j, n j) : ℕ) : ℤ) < h),
            (connectedGraphDefectCount (K N) n h : ℝ) * (N : ℝ) ^ (-h)) < η := by
  filter_upwards [highDefectTilt_powerWindow_uniformly_small hK hs hε hεM hη,
    eventually_gt_atTop 0] with N htilt hN
  intro n hw
  let p := ∑ j, n j
  let z := highDefectTilt (K N) p
  obtain ⟨hz, hz₁, hzN, hη'⟩ := htilt n hw
  have hKn := hK.1 N hN
  let j : Fin s := ⟨0, hs⟩
  have hp : 0 < p := (hw j).1.trans_le (Finset.single_le_sum
    (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have hexp : (K N : ℝ) * (p : ℝ) ^ 2 * z ≤ (p : ℝ) := by
    calc
      _ ≤ ((K N : ℝ) + 1) * (p : ℝ) ^ 2 * z := by
        gcongr
        exact le_add_of_nonneg_right zero_le_one
      _ = _ := mul_highDefectTilt (K N) p hp
  refine (highDefect_weight_le_tilt N (K N) n hN hKn (fun j => (hw j).1) hz hz₁ hzN).trans_lt ?_
  calc
    _ ≤ rho (K N) ^ p * ((N : ℝ) ^ p / (z * N) ^ (7 * p) * Real.exp (p : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (rho_pos hKn).le _)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = (rho (K N) * N * Real.exp 1 / (z * N) ^ 7) ^ p := by
      rw [show Real.exp (p : ℝ) = (Real.exp 1) ^ p by rw [← Real.exp_nat_mul, mul_one]]
      simp only [div_pow, mul_pow, ← pow_mul]
      ring
    _ < η := hη'

end
end GinibreProducts.Ribbon
