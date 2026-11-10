import GinibreProducts.Limits.MarkedCornerLatticeBound
import GinibreProducts.Limits.RetainedGraphSideLimit
import GinibreProducts.Limits.RetainedLeadingMass
import GinibreProducts.Main.ProfileComparison
import GinibreProducts.Model.ScaleComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! From the retained local coefficients to the fixed marked-diagram profile. -/

set_option autoImplicit false
open scoped BigOperators Topology
open Filter MeasureTheory

namespace GinibreProducts.Limits.RetainedGraphIntegral
noncomputable section

open Ribbon ActualMapClass Estimates UniformAssembly ProfileComparison

variable {E s V h : ℕ} (A : RetainedMarkedMap E s V)

local instance fixedLimitEdgeFintype : Fintype A.map.Edge := Fintype.ofFinite _
local instance fixedLimitEdgeDecidableEq : DecidableEq A.map.Edge := Classical.decEq _
local instance fixedLimitSideFintype : Fintype A.map.Side := Fintype.ofFinite _
attribute [local instance] Classical.propDecidable

private theorem scaling_le {N K : ℕ} (hN : 0 < N) (hK : 0 < K) (h : ℕ) (t : ℝ) :
    (N : ℝ) ^ (-(h : ℝ)) * ((K : ℝ) + 1) ^ h * edgeScale N K ^ t ≤
      (4 : ℝ) ^ h * edgeScale N K ^ (t - 3 * (h : ℝ) / 2) := by
  have ha := edgeScale_pos hN hK
  calc
    _ = (((K : ℝ) + 1) / (N : ℝ)) ^ h * edgeScale N K ^ t := by
      rw [Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_natCast, div_pow]
      ring
    _ ≤ (4 * edgeScale N K ^ (-3 / 2 : ℝ)) ^ h * edgeScale N K ^ t :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (factorRatio_edgeScale_bounds hN hK).2 h)
        (Real.rpow_nonneg ha.le _)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (edgeScale N K ^ (-3 / 2 : ℝ)) h,
        ← Real.rpow_mul ha.le, mul_assoc, ← Real.rpow_add ha]
      congr 2
      ring

private theorem fixedBoundary_lt {K : ℕ → ℕ} (hK : sublinearFactors K)
    {ε M δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (L : ℕ) :
    ∀ᶠ N in atTop, ∀ n ∈ tracePowerWindow K s ε M N,
      edgeScale N (K N) ^ (-((E : ℝ) - s) / 2) *
        markedCornerBoundarySum (sideDimensions A) (retainedIncidence A) n L < δ := by
  obtain ⟨C, _, hbound⟩ :=
    markedCornerBoundarySum_compact_bound (sideDimensions A) (retainedIncidence A) (M := M) hε
  let a : ℕ → ℝ := fun N => edgeScale N (K N)
  have ha : Tendsto a atTop atTop := edgeScale_tendsto_atTop hK
  have hlim : Tendsto (fun N => C * (((L : ℝ) + 1) * (a N)⁻¹) ^ (1 / 4 : ℝ))
      atTop (𝓝 0) := by
    have hi : Tendsto (fun N => (a N)⁻¹) atTop (𝓝 0) := ha.inv_tendsto_atTop
    have hm : Tendsto (fun N => ((L : ℝ) + 1) * (a N)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hi.const_mul ((L : ℝ) + 1)
    simpa only [mul_zero] using (hm.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
  filter_upwards [ha.eventually_ge_atTop 1, ha.eventually_ge_atTop (2 * (L : ℝ) / ε),
    hlim.eventually (Iio_mem_nhds hδ)] with N ha1 haL hsmall n hn
  have ha0 : 0 < a N := zero_lt_one.trans_le ha1
  have hη : 2 * ((L : ℝ) / a N) ≤ ε := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ ha0).2 (by simpa only [mul_comm ε (a N)] using (div_le_iff₀ hε).1 haL)
  have hb := hbound n ha1 (div_nonneg (Nat.cast_nonneg L) ha0.le) hη
    (fun r => (hn r).2.1) (fun r => (hn r).2.2)
  have heq : (L : ℝ) / a N + (a N)⁻¹ = ((L : ℝ) + 1) * (a N)⁻¹ := by
    rw [div_eq_mul_inv, add_mul, one_mul]
  rw [div_mul_cancel₀ _ ha0.ne', Nat.floor_natCast, edge_card A, Fintype.card_fin, heq] at hb
  simpa only [neg_div] using hb.trans_lt hsmall

set_option maxHeartbeats 1600000 in
/-- The sector envelope and the interior relative coefficient estimate
imply the fixed-diagram limit with the marked corners still present. -/
theorem fixedDiagramLimit_of_local_coefficients {K : ℕ → ℕ} (hK : sublinearFactors K)
    (hdefect : V + h = E) {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M)
    (coeff : (K : ℕ) → Finset A.map.Edge → (n : Fin s → ℕ) →
      LiteralSideCounts (sideDimensions A) n → ℝ)
    (henvelope : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 0 < k → ∀ J n m,
      |coeff k J n m| ≤ C * ((k : ℝ) + 1) ^ h *
        markedCornerGraphTerm (sideDimensions A) (retainedIncidence A) J n m)
    (hinterior : E = 3 * h + s → ∀ η : ℝ, 0 < η → ∃ L : ℕ,
      ∀ k : ℕ, 0 < k → ∀ n (m : LiteralSideCounts (sideDimensions A) n),
        (∀ σ, L ≤ m.val σ) →
        |coeff k ∅ n m - retainedLeadingMass k E s V *
          markedCornerGraphTerm (sideDimensions A) (retainedIncidence A) ∅ n m| ≤
            η * (retainedLeadingMass k E s V *
              markedCornerGraphTerm (sideDimensions A) (retainedIncidence A) ∅ n m)) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => (N : ℝ) ^ (-(h : ℝ)) *
        ∑ J : Finset A.map.Edge, ∑ m : LiteralSideCounts (sideDimensions A) n, coeff (K N) J n m)
      (fun N n => if E = 3 * h + s then
        (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)) *
          integral A (normalizedPowers N (K N) n) else 0) := by
  classical
  obtain ⟨C, hC, hcoef⟩ := henvelope
  let d := sideDimensions A
  let S := retainedIncidence A
  let a : ℕ → ℝ := fun N => edgeScale N (K N)
  let b : ℕ → ℝ := fun N => (N : ℝ) ^ (-(h : ℝ))
  let W := tracePowerWindow K s ε M
  let w (J : Finset A.map.Edge) (n : Fin s → ℕ) (m : LiteralSideCounts d n) :=
    markedCornerGraphTerm d S J n m
  let f (J : Finset A.map.Edge) (N : ℕ) (n : Fin s → ℕ) :=
    ∑ m : LiteralSideCounts d n, b N * coeff (K N) J n m
  let P (N : ℕ) (n : Fin s → ℕ) :=
    (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)) * integral A (normalizedPowers N (K N) n)
  have ha : Tendsto a atTop atTop := edgeScale_tendsto_atTop hK
  have hb (N : ℕ) : 0 ≤ b N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hw (J n m) : 0 ≤ w J n m := markedCornerGraphTerm_nonneg _ _ _ _ m
  have hcoef' (N : ℕ) (hN : 0 < N) (J n m) :
      |b N * coeff (K N) J n m| ≤ C * (b N * ((K N : ℝ) + 1) ^ h) * w J n m := by
    rw [abs_mul, abs_of_nonneg (hb N)]
    simpa only [mul_left_comm C (b N), mul_assoc] using
      mul_le_mul_of_nonneg_left (hcoef (K N) (hK.1 N hN) J n m) (hb N)
  have hsum (J : Finset A.map.Edge) :
      ∃ D : ℝ, 0 < D ∧ ∀ N, 1 ≤ a N → ∀ n ∈ W N,
        (∑ m : LiteralSideCounts d n, w J n m) ≤ D * a N ^ (((E : ℝ) - s - J.card) / 2) := by
    obtain ⟨D, hD, hbound⟩ := markedCornerGraphSum_compact_bound d S J (M := M) hε
    refine ⟨D, hD, fun N ha1 n hn => ?_⟩
    have hh := hbound n ha1 (fun r => (hn r).2.1) (fun r => (hn r).2.2)
    rw [edge_card A, Fintype.card_fin, sub_right_comm _ (J.card : ℝ) s] at hh
    exact hh
  have hvanish (J : Finset A.map.Edge) (hstrict : E < 3 * h + s + J.card) :
      UniformlyCloseOn atTop W (f J) (fun _ _ => 0) := by
    obtain ⟨D, hD, hsumJ⟩ := hsum J
    let t : ℝ := ((E : ℝ) - s - J.card) / 2
    have ht : t - 3 * (h : ℝ) / 2 < 0 := by
      have hr : (E : ℝ) < 3 * (h : ℝ) + s + J.card := by exact_mod_cast hstrict
      dsimp [t]
      linarith
    have hlim : Tendsto (fun N => C * D * 4 ^ h * a N ^ (t - 3 * (h : ℝ) / 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_neg, mul_zero] using
        ((tendsto_rpow_neg_atTop (neg_pos.mpr ht)).comp ha).const_mul (C * D * 4 ^ h)
    intro δ hδ
    filter_upwards [eventually_gt_atTop 0, ha.eventually_ge_atTop 1,
      hlim.eventually (Iio_mem_nhds hδ)] with N hN ha1 hsmall n hn
    rw [Real.norm_eq_abs, sub_zero]
    apply lt_of_le_of_lt _ hsmall
    calc
      |f J N n| ≤ ∑ m : LiteralSideCounts d n, |b N * coeff (K N) J n m| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ (C * (b N * ((K N : ℝ) + 1) ^ h)) * ∑ m : LiteralSideCounts d n, w J n m := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun m _ => hcoef' N hN J n m
      _ ≤ C * (b N * ((K N : ℝ) + 1) ^ h) * (D * a N ^ t) :=
        mul_le_mul_of_nonneg_left (hsumJ N ha1 n hn) (by positivity)
      _ = C * D * (b N * ((K N : ℝ) + 1) ^ h * a N ^ t) := by ring
      _ ≤ _ := by
        rw [mul_assoc (C * D)]
        exact mul_le_mul_of_nonneg_left (scaling_le hN (hK.1 N hN) h t) (by positivity)
  have hlead (htyp : E = 3 * h + s) : UniformlyCloseOn atTop W (f ∅) P := by
    let t : ℝ := ((E : ℝ) - s) / 2
    let κ : ℝ := (4 * Real.pi) ^ (-(s : ℝ)) *
      (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ))
    let u (N : ℕ) (n : Fin s → ℕ) (m : LiteralSideCounts d n) := a N ^ (-t) * w ∅ n m
    let B : ℝ := C * 4 ^ h + κ
    have hκ : 0 < κ := by dsimp [κ]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hu (N n m) : 0 ≤ u N n m :=
      mul_nonneg (Real.rpow_nonneg (by unfold a edgeScale alpha; positivity) _) (hw ∅ n m)
    have hmass (N : ℕ) (hN : 0 < N) :
        b N * retainedLeadingMass (K N) E s V = κ * a N ^ (-t) := by
      have ha0 := edgeScale_pos hN (hK.1 N hN)
      have hV : V = 2 * h + s := by omega
      have hm : b N * a N ^ t * retainedLeadingMass (K N) E s V = κ :=
        retained_leading_dimensional_cancellation hN (hK.1 N hN) htyp hV
      have hinv : a N ^ t * a N ^ (-t) = 1 := by
        rw [← Real.rpow_add ha0, add_neg_cancel, Real.rpow_zero]
      calc
        _ = (b N * a N ^ t * retainedLeadingMass (K N) E s V) * a N ^ (-t) := by
          rw [mul_right_comm (b N), mul_assoc, hinv, mul_one]
        _ = _ := by rw [hm]
    have hscale (N : ℕ) (hN : 0 < N) :
        b N * ((K N : ℝ) + 1) ^ h ≤ (4 : ℝ) ^ h * a N ^ (-t) := by
      have ha0 := edgeScale_pos hN (hK.1 N hN)
      have hz : t - 3 * (h : ℝ) / 2 = 0 := by
        dsimp [t]
        rw [htyp]
        push_cast
        ring
      have hh := scaling_le hN (hK.1 N hN) h t
      rw [hz, Real.rpow_zero, mul_one] at hh
      have hmul := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg ha0.le (-t))
      change (b N * ((K N : ℝ) + 1) ^ h * a N ^ t) * a N ^ (-t) ≤ _ at hmul
      have hinv : a N ^ t * a N ^ (-t) = 1 := by
        rw [← Real.rpow_add ha0, add_neg_cancel, Real.rpow_zero]
      rwa [mul_assoc (b N * ((K N : ℝ) + 1) ^ h), hinv, mul_one] at hmul
    have hrough (N n m) (hN : 0 < N) :
        |b N * coeff (K N) ∅ n m - κ * u N n m| ≤ B * u N n m := by
      calc
        _ ≤ |b N * coeff (K N) ∅ n m| + |κ * u N n m| := by
          simpa using abs_sub_le (b N * coeff (K N) ∅ n m) 0 (κ * u N n m)
        _ ≤ C * (b N * ((K N : ℝ) + 1) ^ h) * w ∅ n m + κ * u N n m := by
          rw [abs_of_nonneg (mul_nonneg hκ.le (hu N n m))]
          exact add_le_add (hcoef' N hN ∅ n m) le_rfl
        _ ≤ C * (4 ^ h * a N ^ (-t)) * w ∅ n m + κ * u N n m :=
          add_le_add (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hscale N hN) hC) (hw ∅ n m)) le_rfl
        _ = _ := by dsimp [B, u]; ring
    have hgsum (N n) : (∑ m : LiteralSideCounts d n, κ * u N n m) =
        κ * normalizedMarkedGraphSum A (a N) n := by
      simp only [u, w, normalizedMarkedGraphSum, markedGraphSum_eq_lattice,
        ← Finset.mul_sum, markedCornerGraphSum, d, S, t, neg_div]
    have happrox : UniformlyCloseOn atTop W (f ∅)
        (fun N n => κ * normalizedMarkedGraphSum A (a N) n) := by
      obtain ⟨D, hD, hsum0⟩ := hsum ∅
      intro δ hδ
      let τ := δ / (D * κ + B + 1)
      have hτ : 0 < τ := by dsimp [τ]; positivity
      obtain ⟨L, hL⟩ := hinterior htyp τ hτ
      filter_upwards [eventually_gt_atTop 0, ha.eventually_ge_atTop 1,
        fixedBoundary_lt A hK (M := M) hε hτ L] with N hN ha1 hsmall n hn
      have ha0 : 0 < a N := zero_lt_one.trans_le ha1
      have htotal : (∑ m : LiteralSideCounts d n, u N n m) ≤ D := by
        have hh := hsum0 N ha1 n hn
        rw [Finset.card_empty, Nat.cast_zero, sub_zero] at hh
        change _ ≤ D * a N ^ t at hh
        simp only [u, ← Finset.mul_sum]
        calc
          _ ≤ a N ^ (-t) * (D * a N ^ t) := mul_le_mul_of_nonneg_left hh (by positivity)
          _ = D := by rw [mul_left_comm, ← Real.rpow_add ha0, neg_add_cancel, Real.rpow_zero, mul_one]
      let cut (m : LiteralSideCounts d n) := if ∃ σ, m.val σ ≤ L then u N n m else 0
      have hcut : (∑ m : LiteralSideCounts d n, cut m) < τ := by
        simpa only [cut, u, mul_ite, mul_zero, Finset.mul_sum, markedCornerBoundarySum,
          w, d, S, t, neg_div] using hsmall n hn
      have hterm (m : LiteralSideCounts d n) :
          |b N * coeff (K N) ∅ n m - κ * u N n m| ≤ τ * κ * u N n m + B * cut m := by
        by_cases hm : ∃ σ, m.val σ ≤ L
        · simpa only [cut, if_pos hm] using
            (hrough N n m hN).trans
              (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hτ.le hκ.le) (hu N n m)))
        · have hh := mul_le_mul_of_nonneg_left
            (hL (K N) (hK.1 N hN) n m (fun σ => by
              have hσ : ¬ m.val σ ≤ L := fun hσ => hm ⟨σ, hσ⟩
              omega)) (hb N)
          have hright : b N * (τ * (retainedLeadingMass (K N) E s V * w ∅ n m)) =
              τ * κ * u N n m := by
            rw [show b N * (τ * (retainedLeadingMass (K N) E s V * w ∅ n m)) =
              τ * (b N * retainedLeadingMass (K N) E s V) * w ∅ n m by ring, hmass N hN]
            dsimp [u]
            ring
          change _ ≤ b N * (τ * (retainedLeadingMass (K N) E s V * w ∅ n m)) at hh
          rw [hright, ← abs_of_nonneg (hb N), ← abs_mul, mul_sub,
            ← mul_assoc (b N) (retainedLeadingMass (K N) E s V), hmass N hN] at hh
          simpa only [cut, if_neg hm, mul_zero, add_zero, u, mul_assoc] using hh
      change ‖(∑ m : LiteralSideCounts d n, b N * coeff (K N) ∅ n m) -
        κ * normalizedMarkedGraphSum A (a N) n‖ < δ
      rw [Real.norm_eq_abs, ← hgsum, ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ m : LiteralSideCounts d n, |b N * coeff (K N) ∅ n m - κ * u N n m| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m : LiteralSideCounts d n, (τ * κ * u N n m + B * cut m) :=
          Finset.sum_le_sum fun m _ => hterm m
        _ = τ * κ * (∑ m : LiteralSideCounts d n, u N n m) +
            B * (∑ m : LiteralSideCounts d n, cut m) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ τ * κ * D + B * τ := add_le_add
          (mul_le_mul_of_nonneg_left htotal (by positivity))
          (mul_le_mul_of_nonneg_left hcut.le hB)
        _ < δ := by
          have hτδ : τ * (D * κ + B + 1) = δ := div_mul_cancel₀ _ (by positivity)
          nlinarith
    apply happrox.trans
    intro δ hδ
    filter_upwards [side_sum_limit_comp A ε M hε hεM ha (δ / κ) (div_pos hδ hκ)]
      with N hN n hn
    rw [Real.norm_eq_abs]
    have h := hN n (fun r => (hn r).2)
    change |normalizedMarkedGraphSum A (a N) n -
      (4 * Real.pi) ^ s * integral A (normalizedPowers N (K N) n)| < δ / κ at h
    have hP : P N n = κ * ((4 * Real.pi) ^ s * integral A (normalizedPowers N (K N) n)) := by
      dsimp [P, κ]
      rw [Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi), Real.rpow_natCast]
      field_simp
    rw [hP, ← mul_sub, abs_mul, abs_of_nonneg hκ.le]
    simpa only [mul_comm] using (lt_div_iff₀ hκ).mp h
  have hE : E ≤ 3 * h + s := by have hh := A.edge_le_three_defect_add_marks; omega
  have hEach (J : Finset A.map.Edge) : UniformlyCloseOn atTop W (f J)
      (fun N n => if E = 3 * h + s ∧ J = ∅ then P N n else 0) := by
    by_cases ht : E = 3 * h + s
    · by_cases hJ : J = ∅
      · subst J
        simpa [ht] using hlead ht
      · have hp : 0 < J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ)
        simpa only [hJ, and_false, if_false] using hvanish J (by omega)
    · simpa only [ht, false_and, if_false] using hvanish J (by omega)
  have hSum := uniformlyCloseOn_finset_sum (Finset.univ : Finset (Finset A.map.Edge)) f
    (fun J N n => if E = 3 * h + s ∧ J = ∅ then P N n else 0) (fun J _ => hEach J)
  by_cases ht : E = 3 * h + s <;>
    simpa [ht, Finset.sum_ite_eq', f, b, d, W, P, Finset.mul_sum] using hSum

end
end GinibreProducts.Limits.RetainedGraphIntegral
