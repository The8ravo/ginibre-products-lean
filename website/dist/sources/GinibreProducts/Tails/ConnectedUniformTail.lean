import GinibreProducts.Probability.LayerEndpointBridge
import GinibreProducts.Ribbon.TraceWeight
import GinibreProducts.Ribbon.TraceConnected
import GinibreProducts.Model.ScaleAsymptotics
import GinibreProducts.Tails.AlternatingCycles
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Prod
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare high-defect weights at a smaller dimension, then bound the
resulting sum by the exponential matching-row estimate. -/

set_option autoImplicit false
open Filter
open scoped BigOperators Topology

namespace GinibreProducts.Tails
noncomputable section

section MatchingRows

open Probability Probability.WickMatching

universe u

variable {S : Type u}

/-- Total lost-cycle defect of the chain with initial matching `η`, final
matching `ζ`, and `K` freely chosen interior matchings. -/
def matchingChainDefect (p K : ℕ) (η ζ : PerfectMatching S)
    (layers : Fin K → PerfectMatching S) : ℕ :=
  let chain : Fin (K + 2) → PerfectMatching S :=
    Fin.cons η (Fin.snoc layers ζ)
  Finset.univ.sum (fun i : Fin (K + 1) =>
    p - alternatingCycleCount (chain (Fin.castSucc i)) (chain (Fin.succ i)))
theorem matchingChainDefect_zero (p : ℕ)
    (η ζ : PerfectMatching S) (layers : Fin 0 → PerfectMatching S) :
    matchingChainDefect p 0 η ζ layers =
      p - alternatingCycleCount η ζ := by
  simp [matchingChainDefect, Fin.snoc_zero]
theorem matchingChainDefect_succ (p K : ℕ)
    (η ζ π : PerfectMatching S) (layers : Fin K → PerfectMatching S) :
    matchingChainDefect p (K + 1) η ζ (Fin.cons π layers) =
      (p - alternatingCycleCount η π) +
        matchingChainDefect p K π ζ layers := by
  unfold matchingChainDefect
  dsimp only
  rw [Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, Fin.castSucc_succ,
    Fin.cons_zero, Fin.cons_succ]
  simp_rw [← Fin.cons_snoc_eq_snoc_cons π layers ζ]
  simp only [Fin.cons_zero, Fin.cons_succ]

variable {T : Type*} [Fintype S] [Fintype T]

private def rowSum (p : ℕ) (z : ℝ) (η : PerfectMatching S) : ℝ :=
  ∑ π : PerfectMatching S, z ^ (p - alternatingCycleCount η π)

private theorem rowSum_congr (p : ℕ) (z : ℝ) (e : S ≃ T)
    (η : PerfectMatching S) : rowSum p z η = rowSum p z (transportMatching e η) := by
  unfold rowSum
  refine Fintype.sum_equiv (perfectMatchingCongr e) _ _ (fun π => ?_)
  change z ^ (p - alternatingCycleCount η π) =
    z ^ (p - alternatingCycleCount (transportMatching e η) (transportMatching e π))
  rw [alternatingCycleCount_congr]

private theorem rowSum_succ (p : ℕ) (z : ℝ) (η : PerfectMatching S)
    (hcard : Fintype.card S = 2 * p) :
    rowSum (p + 1) z (addPair η) = (1 + 2 * (p : ℝ) * z) * rowSum p z η := by
  classical
  let e := matchingInsertionEquiv S
  have hleft (π : PerfectMatching S) :
      p + 1 - alternatingCycleCount (addPair η) (e.symm (Sum.inl π)) =
        p - alternatingCycleCount η π := by
    rw [show e.symm (Sum.inl π) = addPair π from matchingInsertionEquiv_symm_inl π,
      alternatingCycleCount_addPair]
    omega
  have hright (π : PerfectMatching S) (x : S) :
      p + 1 - alternatingCycleCount (addPair η) (e.symm (Sum.inr (π, x))) =
        (p - alternatingCycleCount η π) + 1 := by
    rw [show e.symm (Sum.inr (π, x)) = insertAt π x from matchingInsertionEquiv_symm_inr π x,
      alternatingCycleCount_insertAt]
    have := alternatingCycleCount_le_pairs η π p hcard
    omega
  unfold rowSum
  calc
    _ = ∑ q : PerfectMatching S ⊕ (PerfectMatching S × S),
          z ^ (p + 1 - alternatingCycleCount (addPair η) (e.symm q)) :=
      Fintype.sum_equiv e _ _ (by intro M; simp)
    _ = _ := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp_rw [hleft, hright, pow_succ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcard, Nat.cast_mul, Nat.cast_ofNat, add_mul, one_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun π _ => by ring)

omit [Fintype T] in
/-- For a fixed reference matching, the total transition weight is bounded by
the exponential of its pair-insertion weights. -/
theorem matchingRowTiltedSum_le_exp (p : ℕ) (η : PerfectMatching S)
    (hcard : Fintype.card S = 2 * p) {z : ℝ} (hz : 0 ≤ z) :
    (∑ π : PerfectMatching S, z ^ (p - alternatingCycleCount η π)) ≤
      Real.exp ((p : ℝ) ^ 2 * z) := by
  change rowSum p z η ≤ _
  induction p generalizing S with
  | zero =>
    haveI : IsEmpty S := Fintype.card_eq_zero_iff.mp (by simpa using hcard)
    letI : Subsingleton (PerfectMatching S) := ⟨fun M N => perfectMatching_ext isEmptyElim⟩
    simp [rowSum, Fintype.sum_subsingleton _ η]
  | succ p ih =>
    let T := ULift.{u} (Fin (2 * p))
    let e : S ≃ Option (Option T) := Fintype.equivOfCardEq (by simp [hcard, T, Nat.mul_succ])
    let M := transportMatching e η
    let d := outerSwap (outerPartner M)
    let A := normalizeMatching M
    have hA : transportMatching d M = addPair (removeOuterPair A) := by
      rw [addPair_eq_addOuterPair]
      exact (congrArg Subtype.val (addOuterPair_removeOuterPair A)).symm
    rw [rowSum_congr (p + 1) z e η]
    change rowSum (p + 1) z M ≤ _
    rw [rowSum_congr (p + 1) z d M, hA, rowSum_succ p z (removeOuterPair A) (by simp [T])]
    calc
      _ ≤ (1 + 2 * (p : ℝ) * z) * Real.exp ((p : ℝ) ^ 2 * z) := by
        gcongr
        exact ih (removeOuterPair A) (by simp [T])
      _ ≤ Real.exp (2 * (p : ℝ) * z + (p : ℝ) ^ 2 * z) := by
        rw [Real.exp_add]
        gcongr
        simpa only [add_comm] using Real.add_one_le_exp (2 * (p : ℝ) * z)
      _ ≤ _ := by
        rw [Real.exp_le_exp]
        push_cast
        nlinarith

/-- Tilt a chain by its total loss. The final endpoint is prescribed, and
the final transition has weight at most one. -/
theorem matchingChainTiltedSum_le_exp (p K : ℕ) (η ζ : PerfectMatching S)
    (hcard : Fintype.card S = 2 * p) {z : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1) :
    (∑ layers : Fin K → PerfectMatching S, z ^ matchingChainDefect p K η ζ layers) ≤
      Real.exp ((K : ℝ) * (p : ℝ) ^ 2 * z) := by
  classical
  induction K generalizing η with
  | zero =>
    simp only [matchingChainDefect_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, pow_zero, one_nsmul, Nat.cast_zero, zero_mul, Real.exp_zero]
    exact pow_le_one₀ hz hz₁
  | succ K ih =>
    let e : PerfectMatching S × (Fin K → PerfectMatching S) ≃
        (Fin (K + 1) → PerfectMatching S) :=
      Fin.consEquiv (fun _ : Fin (K + 1) => PerfectMatching S)
    rw [← e.sum_comp (fun layers => z ^ matchingChainDefect p (K + 1) η ζ layers),
      Fintype.sum_prod_type]
    simp_rw [show ∀ q, e q = Fin.cons q.1 q.2 by intro; rfl, matchingChainDefect_succ, pow_add]
    calc
      _ ≤ ∑ π : PerfectMatching S, z ^ (p - alternatingCycleCount η π) *
          Real.exp ((K : ℝ) * (p : ℝ) ^ 2 * z) := by
        simp_rw [← Finset.mul_sum]
        gcongr with π
        exact ih π
      _ ≤ Real.exp ((p : ℝ) ^ 2 * z) * Real.exp ((K : ℝ) * (p : ℝ) ^ 2 * z) := by
        rw [← Finset.sum_mul]
        gcongr
        exact matchingRowTiltedSum_le_exp p η hcard hz
      _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

end MatchingRows

private theorem rho_mul_le_one {K : ℕ} : rho K * (K : ℝ) ≤ 1 := by
  rw [rho, lambda, inv_div, div_mul_eq_mul_div, ← pow_succ, ← div_pow]
  exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr
    (le_add_of_nonneg_right zero_le_one))

private theorem scaled_power_cube_le {N K p : ℕ} {C : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hC : 0 ≤ C) (hp : (p : ℝ) ≤ C * edgeScale N K) :
    ((K : ℝ) / N) ^ 2 * (p : ℝ) ^ 3 ≤ 4 * C ^ 3 := by
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  calc
    _ ≤ ((K : ℝ) / N) ^ 2 * (C * edgeScale N K) ^ 3 := by gcongr
    _ = (2 * ((K : ℝ) + 1) / K) * C ^ 3 := by
      rw [mul_pow C, edgeScale_cube hK]
      field_simp [hk.ne', (Nat.cast_pos.mpr hN).ne']
    _ ≤ 4 * C ^ 3 := by
      gcongr
      exact (div_le_iff₀ hk).mpr (by linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK])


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
    (matchingChainDefect (∑ j, n j) K (lowerBoundaryMatching (factorNext n))
      upperBoundaryMatching (actualLayerMatchingsEquiv K n ⟨M.val.val, M.property⟩) : ℤ) =
      ((∑ j, n j : ℕ) : ℤ) + (traceGraph K n M.val.val).defect := by
  rw [traceGraph_defect K n M.val.val hK hn]
  let A : {M : PerfectMatching (TraceExpansion.MixedTraceSlots K n) //
      WickQuotient.traceColorCompatible K n M} := ⟨M.val.val, M.property⟩
  simpa only [matchingChainDefect, actualMatchingChain, matchingChain, Nat.cast_sum, Nat.cast_mul]
    using actual_sum_distance_eq_defect K n A hK hn

private theorem defectWeight_le_scaled {N m : ℝ} (hN : 0 < N) (hm : 1 ≤ m)
    (hmN : m ≤ N) {p D : ℕ} {h : ℤ} (hD : (D : ℤ) = (p : ℤ) + h)
    (hlarge : ((6 * p : ℕ) : ℤ) < h) :
    N ^ (-h) ≤ (m / N) ^ (6 * p) * m ^ p * (m⁻¹) ^ D := by
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hweight : m ^ (-h) = m ^ p * (m⁻¹) ^ D := by
    rw [inv_pow, ← zpow_natCast m p, ← zpow_natCast m D, ← zpow_neg,
      ← zpow_add₀ hm0.ne']
    congr 1
    omega
  calc
    _ = (m / N) ^ h * m ^ (-h) := by
      rw [div_zpow, zpow_neg m, div_mul_eq_mul_div, mul_inv_cancel₀ (zpow_ne_zero _ hm0.ne'),
        one_div, zpow_neg]
    _ ≤ (m / N) ^ (6 * p) * m ^ (-h) := by
      rw [← zpow_natCast]
      exact mul_le_mul_of_nonneg_right
        (zpow_le_zpow_right_of_le_one₀ (div_pos hm0 hN) ((div_le_one hN).2 hmN) hlarge.le)
        (zpow_nonneg hm0.le _)
    _ = _ := by rw [hweight, mul_assoc]

/-- Compare with the matching weights at dimension `m = Kp`, where the
tilted matching sum is at most `exp p`. -/
private theorem highDefect_weight_le_scaled {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (hN : 0 < N) (hK : 0 < K) (hn : ∀ j, 0 < n j) (hp : 0 < ∑ j, n j)
    (hmN : (K : ℝ) * (∑ j, n j : ℕ) ≤ N) :
    let p := ∑ j, n j
    (lambda K)⁻¹ ^ p *
      (∑ h ∈ (connectedGraphDefectImage K n).filter (fun h => ((6 * p : ℕ) : ℤ) < h),
        (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h)) ≤
    (Real.exp 1 * (p : ℝ) * (((K : ℝ) * (p : ℝ)) / N) ^ 6) ^ p := by
  let p := ∑ j, n j
  let m : ℝ := (K : ℝ) * p
  let A := Cumulants.CompatibleTraceConnectedMatching K n
  let d (M : A) := (traceGraph K n M.val.val).defect
  let S := (Finset.univ : Finset A).filter (fun M => ((6 * p : ℕ) : ℤ) < d M)
  let e := actualLayerMatchingsEquiv K n
  let encode : A ↪ (Fin K → PerfectMatching (TraceFactors n × Bool)) :=
    ⟨fun M => e ⟨M.val.val, M.property⟩, fun _ _ h => Subtype.ext (Subtype.ext
      (congrArg (fun x : {m : PerfectMatching (TraceExpansion.MixedTraceSlots K n) //
        WickQuotient.traceColorCompatible K n m} => x.val) (e.injective h)))⟩
  let D := matchingChainDefect p K (lowerBoundaryMatching (factorNext n)) upperBoundaryMatching
  let c := (m / N) ^ (6 * p) * m ^ p
  have hm : 1 ≤ m := by
    dsimp [m]
    exact_mod_cast Nat.mul_pos hK hp
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hrho : rho K * m ≤ p := by
    rw [show rho K * m = (rho K * (K : ℝ)) * p by simp only [m, mul_assoc]]
    simpa using mul_le_mul_of_nonneg_right rho_mul_le_one (Nat.cast_nonneg (α := ℝ) p)
  have hexp : (K : ℝ) * (p : ℝ) ^ 2 * m⁻¹ = p := by
    dsimp [m]
    field_simp [(Nat.cast_pos.mpr hK).ne', (Nat.cast_pos.mpr hp).ne']
  have hrow : (∑ l, (m⁻¹) ^ D l) ≤ (Real.exp 1) ^ p := by
    rw [← Real.exp_nat_mul, mul_one]
    exact (matchingChainTiltedSum_le_exp p K (lowerBoundaryMatching (factorNext n))
      upperBoundaryMatching (by simp [p, Nat.mul_comm]) (inv_nonneg.mpr hm0.le)
      (inv_le_one_of_one_le₀ hm)).trans (le_of_eq (congrArg Real.exp hexp))
  dsimp only
  rw [grouped_high_weight_eq_sum N K (6 * p) n]
  change rho K ^ p * (∑ M ∈ S, (N : ℝ) ^ (-d M)) ≤ _
  calc
    _ ≤ rho K ^ p * (∑ M ∈ S, c * (m⁻¹) ^ D (encode M)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (rho_pos hK).le _)
      apply Finset.sum_le_sum
      intro M hM
      exact defectWeight_le_scaled (Nat.cast_pos.mpr hN) hm hmN
        (chainDefect_eq_graphDefect K n M hK hn) (Finset.mem_filter.mp hM).2
    _ = rho K ^ p * (c * ∑ l ∈ S.map encode, (m⁻¹) ^ D l) := by
      rw [Finset.sum_map]
      congr 1
      exact (Finset.mul_sum S (fun M => (m⁻¹) ^ D (encode M)) c).symm
    _ ≤ rho K ^ p * (c * (Real.exp 1) ^ p) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          ((Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)).trans hrow) hc)
        (pow_nonneg (rho_pos hK).le _)
    _ = (Real.exp 1 * (rho K * m) * (m / N) ^ 6) ^ p := by
      dsimp [c]
      simp only [mul_pow, ← pow_mul]
      ring
    _ ≤ _ := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (rho_pos hK).le hm0.le))
        (by positivity)) (by gcongr) p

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
  let C : ℝ := (s : ℝ) * M
  let D := 4 * C ^ 3
  let E := Real.exp 1 * D ^ 3
  let q := min 1 (η / 2)
  let B := max 1 (max D (E / q))
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg s) (hε.trans hεM).le
  have hq : 0 < q := lt_min (by norm_num) (by positivity)
  have hL : 0 < (s : ℝ) * ε := mul_pos (Nat.cast_pos.mpr hs) hε
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (edgeScale_tendsto_atTop hK).eventually_ge_atTop (B / ((s : ℝ) * ε))] with N hN hscale
  intro n hw
  let p := ∑ j, n j
  let r : ℝ := ((K N : ℝ) * (p : ℝ)) / N
  have hKn := hK.1 N hN
  obtain ⟨hlo, hhi⟩ := powerWindow_sum_bounds hN hKn hw
  rw [← Nat.cast_sum] at hlo hhi
  have hpB : B ≤ (p : ℝ) := (by
    simpa only [mul_comm] using (div_le_iff₀ hL).mp hscale :
      B ≤ (s : ℝ) * ε * edgeScale N (K N)).trans hlo
  simp only [B, max_le_iff] at hpB
  obtain ⟨hp1, hpD, hpE⟩ := hpB
  have hpR : 0 < (p : ℝ) := zero_lt_one.trans_le hp1
  have hp := Nat.cast_pos.mp hpR
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hscaled : r ^ 2 * (p : ℝ) ≤ D := by
    convert scaled_power_cube_le hN hKn hC hhi using 1
    dsimp [r, p]
    ring
  have hr1 : r ≤ 1 := (sq_le_one_iff₀ hr0).mp <|
    (le_div_iff₀ hpR).mpr hscaled |>.trans ((div_le_one hpR).mpr hpD)
  have hbase : Real.exp 1 * (p : ℝ) * r ^ 6 ≤ q := calc
    _ = Real.exp 1 * (r ^ 2 * (p : ℝ)) ^ 3 / (p : ℝ) ^ 2 := by field_simp
    _ ≤ E / (p : ℝ) ^ 2 := by
      unfold E
      gcongr
    _ ≤ E / p := div_le_div_of_nonneg_left (by dsimp [E, D]; positivity) hpR (by nlinarith)
    _ ≤ q := (div_le_iff₀ hpR).2 (by simpa [mul_comm] using (div_le_iff₀ hq).1 hpE)
  refine (highDefect_weight_le_scaled N (K N) n hN hKn (fun j => (hw j).1) hp
    ((div_le_one (Nat.cast_pos.mpr hN)).1 hr1)).trans_lt ?_
  exact ((pow_le_of_le_one (by positivity) (hbase.trans (min_le_left ..)) hp.ne').trans
    (hbase.trans (min_le_right ..))).trans_lt (by linarith)

end
end GinibreProducts.Ribbon
