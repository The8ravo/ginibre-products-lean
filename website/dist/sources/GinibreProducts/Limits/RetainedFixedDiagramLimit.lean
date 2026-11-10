import GinibreProducts.Limits.MarkedCornerLatticeBound
import GinibreProducts.Limits.RetainedGraphSideLimit
import GinibreProducts.Limits.RetainedLeadingMass
import GinibreProducts.Limits.RetainedSectorLimit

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

/-- For every fixed integer cutoff, the rescaled contribution of arrays
with a small side or marked corner tends to zero. -/
theorem fixedCutoff_lattice_tends_to_zero {K : ℕ → ℕ} (hK : sublinearFactors K)
    {ε M : ℝ} (hε : 0 < ε) (L : ℕ) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => edgeScale N (K N) ^ (-((E : ℝ) - s) / 2) *
        markedCornerBoundarySum (sideDimensions A) (retainedIncidence A) n L)
      (fun _ _ => 0) := by
  obtain ⟨C, hC, hbound⟩ :=
    markedCornerBoundarySum_compact_bound (sideDimensions A) (retainedIncidence A) (M := M) hε
  let a : ℕ → ℝ := fun N => edgeScale N (K N)
  have ha : Tendsto a atTop atTop := edgeScale_tendsto_atTop hK
  have hi : Tendsto (fun N => (a N)⁻¹) atTop (𝓝 0) := ha.inv_tendsto_atTop
  have hscale : Tendsto (fun N => C * (((L : ℝ) + 1) * (a N)⁻¹) ^ (1 / 4 : ℝ))
      atTop (𝓝 0) := by
    have hm : Tendsto (fun N => ((L : ℝ) + 1) * (a N)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hi.const_mul ((L : ℝ) + 1)
    simpa only [mul_zero] using (hm.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
  intro δ hδ
  filter_upwards [ha.eventually_ge_atTop 1,
    ha.eventually_ge_atTop (2 * (L : ℝ) / ε), hscale.eventually (Iio_mem_nhds hδ)]
    with N ha1 haL hsmall
  intro n hn
  have ha0 : 0 < a N := zero_lt_one.trans_le ha1
  have hη : 2 * ((L : ℝ) / a N) ≤ ε := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ ha0).mpr (by
      simpa only [mul_comm ε (a N)] using (div_le_iff₀ hε).mp haL)
  have hfloor : ⌊((L : ℝ) / a N * a N)⌋₊ = L := by
    rw [div_mul_cancel₀ _ ha0.ne', Nat.floor_natCast]
  have hb := hbound n ha1 (div_nonneg (Nat.cast_nonneg L) ha0.le) hη
    (fun r => (hn r).2.1) (fun r => (hn r).2.2)
  rw [hfloor, edge_card A, Fintype.card_fin] at hb
  have heq : (L : ℝ) / a N + (a N)⁻¹ = ((L : ℝ) + 1) * (a N)⁻¹ := by
    rw [div_eq_mul_inv, add_mul, one_mul]
  rw [heq] at hb
  have hpos : 0 ≤ a N ^ (-((E : ℝ) - s) / 2) *
      markedCornerBoundarySum (sideDimensions A) (retainedIncidence A) n L := by
    apply mul_nonneg (Real.rpow_nonneg ha0.le _)
    unfold markedCornerBoundarySum
    exact Finset.sum_nonneg fun m _ => by
      split_ifs
      · exact markedCornerGraphTerm_nonneg _ _ _ _ m
      · exact le_rfl
  change ‖a N ^ (-((E : ℝ) - s) / 2) *
    markedCornerBoundarySum (sideDimensions A) (retainedIncidence A) n L - 0‖ < δ
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hpos]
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
  let f : Finset A.map.Edge → ℕ → (Fin s → ℕ) → ℝ :=
    fun J N n => ∑ m : LiteralSideCounts d n, b N * coeff (K N) J n m
  have ha : Tendsto a atTop atTop := edgeScale_tendsto_atTop hK
  have hRiemann : UniformlyCloseOn atTop W (fun N n => normalizedMarkedGraphSum A (a N) n)
      (fun N n => ∫ y, integrand A (normalizedPowers N (K N) n) y) := by
    intro δ hδ
    filter_upwards [side_sum_limit_comp A ε M hε hεM ha δ hδ] with N hN
    intro n hn
    rw [Real.norm_eq_abs, rawIntegral_eq]
    exact hN n (fun r => (hn r).2)
  have hE : E ≤ 3 * h + s := by
    have he := A.edge_le_three_defect_add_marks
    omega
  suffices hmain : UniformlyCloseOn atTop W (fun N n => ∑ J, f J N n)
      (fun N n => if E = 3 * h + s then
        (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)) *
          integral A (normalizedPowers N (K N) n) else 0) by
    simpa only [f, b, W, d, Finset.mul_sum] using hmain
  apply retainedSector_sum_limit W E s h hE
  · intro J hstrict
    obtain ⟨D, hD, hbound⟩ := markedCornerGraphSum_compact_bound d S J (M := M) hε
    apply retainedSector_uniformly_zero hK h E s J.card hstrict W (f J) (C := C * D)
    filter_upwards [eventually_gt_atTop 0, ha.eventually_ge_atTop 1] with N hN ha1
    intro n hn
    have hKN := hK.1 N hN
    have hsum := hbound n ha1 (fun r => (hn r).2.1) (fun r => (hn r).2.2)
    rw [edge_card A, Fintype.card_fin] at hsum
    unfold f
    calc
      _ ≤ ∑ m : LiteralSideCounts d n, |b N * coeff (K N) J n m| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ b N * (C * ((K N : ℝ) + 1) ^ h) * markedCornerGraphSum d S J n := by
        unfold markedCornerGraphSum
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro m _
        have hb : 0 ≤ b N := Real.rpow_nonneg (Nat.cast_nonneg N) _
        rw [abs_mul, abs_of_nonneg hb, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hcoef (K N) hKN J n m) hb
      _ ≤ b N * (C * ((K N : ℝ) + 1) ^ h) * (D * a N ^ (((E : ℝ) - J.card - s) / 2)) :=
        mul_le_mul_of_nonneg_left hsum (by dsimp [b]; positivity)
      _ = _ := by
        have he : ((E : ℝ) - J.card - s) / 2 = ((E : ℝ) - s - J.card) / 2 := by ring
        rw [he]
        ring
  · intro htyp
    have hV : V = 2 * h + s := by omega
    let t : ℝ := ((E : ℝ) - s) / 2
    let κ : ℝ := (4 * Real.pi) ^ (-(s : ℝ)) *
      (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ))
    have hκ : 0 < κ := by dsimp [κ]; positivity
    let g : (N : ℕ) → (n : Fin s → ℕ) → LiteralSideCounts d n → ℝ :=
      fun N n m => (κ * a N ^ (-t)) * markedCornerGraphTerm d S ∅ n m
    have hmass (N : ℕ) (hN : 0 < N) :
        b N * retainedLeadingMass (K N) E s V = κ * a N ^ (-t) := by
      have ha0 := edgeScale_pos hN (hK.1 N hN)
      have hm := retained_leading_dimensional_cancellation hN (hK.1 N hN) htyp hV
      have hinv : a N ^ t * a N ^ (-t) = 1 := by
        rw [← Real.rpow_add ha0, add_neg_cancel, Real.rpow_zero]
      calc
        _ = (b N * a N ^ t * retainedLeadingMass (K N) E s V) * a N ^ (-t) := by
          rw [show (b N * a N ^ t * retainedLeadingMass (K N) E s V) * a N ^ (-t) =
            (b N * retainedLeadingMass (K N) E s V) * (a N ^ t * a N ^ (-t)) by ring,
            hinv, mul_one]
        _ = _ := by rw [show b N * a N ^ t * retainedLeadingMass (K N) E s V = κ from hm]
    have hscale (N : ℕ) (hN : 0 < N) :
        b N * ((K N : ℝ) + 1) ^ h ≤ (4 : ℝ) ^ h * a N ^ (-t) := by
      have ha0 := edgeScale_pos hN (hK.1 N hN)
      have hz : -((3 : ℝ) * (h : ℝ) - (E : ℝ) + s) / 2 = 0 := by
        rw [htyp]
        push_cast
        ring
      have hb := defect_scaling_le hN (hK.1 N hN) h E s
      rw [hz, Real.rpow_zero, mul_one] at hb
      have hmul := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg ha0.le (-t))
      change (b N * ((K N : ℝ) + 1) ^ h * a N ^ t) * a N ^ (-t) ≤ _ at hmul
      rwa [mul_assoc (b N * ((K N : ℝ) + 1) ^ h),
        ← Real.rpow_add ha0, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
    have hg (N : ℕ) (n : Fin s → ℕ) (m : LiteralSideCounts d n) : 0 ≤ g N n m := by
      unfold g
      exact mul_nonneg (mul_nonneg hκ.le
        (Real.rpow_nonneg (by unfold a edgeScale alpha; positivity) _))
        (markedCornerGraphTerm_nonneg _ _ _ _ _)
    have hgsum (N : ℕ) (n : Fin s → ℕ) :
        (∑ m : LiteralSideCounts d n, g N n m) = κ * normalizedMarkedGraphSum A (a N) n := by
      simp only [g, normalizedMarkedGraphSum, markedGraphSum_eq_lattice, ← Finset.mul_sum,
        markedCornerGraphSum, mul_assoc, t, neg_div, d, S]
    have happrox : UniformlyCloseOn atTop W (f ∅)
        (fun N n => ∑ m : LiteralSideCounts d n, g N n m) := by
      apply retainedSideArray_sum_close d W (fun N n m => b N * coeff (K N) ∅ n m) g hg
        (C := C * (4 : ℝ) ^ h / κ + 1)
      · obtain ⟨D, hD, hbound⟩ := markedCornerGraphSum_compact_bound d S ∅ (M := M) hε
        refine ⟨κ * D, by positivity, ?_⟩
        filter_upwards [ha.eventually_ge_atTop 1] with N ha1
        intro n hn
        have ha0 : 0 < a N := zero_lt_one.trans_le ha1
        have hsum := hbound n ha1 (fun r => (hn r).2.1) (fun r => (hn r).2.2)
        rw [edge_card A, Fintype.card_fin, Finset.card_empty, Nat.cast_zero, sub_zero] at hsum
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun m _ => hg N n m), hgsum,
          normalizedMarkedGraphSum, markedGraphSum_eq_lattice]
        apply mul_le_mul_of_nonneg_left _ hκ.le
        have hb := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg ha0.le (-t))
        change a N ^ (-t) * markedCornerGraphSum d S ∅ n ≤ a N ^ (-t) * (D * a N ^ t) at hb
        rw [mul_left_comm (a N ^ (-t)) D,
          ← Real.rpow_add ha0, neg_add_cancel, Real.rpow_zero, mul_one] at hb
        simpa only [t, neg_div] using hb
      · positivity
      · filter_upwards [eventually_gt_atTop 0] with N hN
        intro n hn m
        have hcoefN := hcoef (K N) (hK.1 N hN) ∅ n m
        let U := markedCornerGraphTerm d S ∅ n m
        have hU : 0 ≤ U := markedCornerGraphTerm_nonneg _ _ _ _ _
        calc
          _ ≤ |b N * coeff (K N) ∅ n m| + |g N n m| := by
            simpa using abs_sub_le (b N * coeff (K N) ∅ n m) 0 (g N n m)
          _ ≤ b N * (C * ((K N : ℝ) + 1) ^ h * U) + g N n m := by
            rw [abs_mul, abs_of_nonneg (show 0 ≤ b N by dsimp [b]; positivity),
              abs_of_nonneg (hg N n m)]
            exact add_le_add (mul_le_mul_of_nonneg_left hcoefN
              (show 0 ≤ b N by dsimp [b]; positivity)) le_rfl
          _ = C * (b N * ((K N : ℝ) + 1) ^ h) * U + g N n m := by ring
          _ ≤ C * ((4 : ℝ) ^ h * a N ^ (-t)) * U + g N n m :=
            add_le_add (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hscale N hN) hC) hU) le_rfl
          _ = _ := by dsimp [g, U]; field_simp [hκ.ne']
      · intro η hη
        obtain ⟨L, hL⟩ := hinterior htyp η hη
        refine ⟨L, ?_⟩
        filter_upwards [eventually_gt_atTop 0] with N hN
        intro n hn m hm
        have h := hL (K N) (hK.1 N hN) n m hm
        have hb : 0 ≤ b N := by dsimp [b]; positivity
        have h' := mul_le_mul_of_nonneg_left h hb
        rw [show b N * (η * (retainedLeadingMass (K N) E s V *
          markedCornerGraphTerm d S ∅ n m)) = η * g N n m by
            dsimp [g]; rw [← hmass N hN]; ring] at h'
        rw [← abs_of_nonneg hb, ← abs_mul, mul_sub,
          ← mul_assoc (b N) (retainedLeadingMass (K N) E s V), hmass N hN] at h'
        exact h'
      · intro L δ hδ
        have hsmall := fixedCutoff_lattice_tends_to_zero A hK (M := M) hε L (δ / κ) (by positivity)
        filter_upwards [hsmall] with N hN
        intro n hn
        let U := fun m : LiteralSideCounts d n => markedCornerGraphTerm d S ∅ n m
        have hU (m : LiteralSideCounts d n) : 0 ≤ U m := markedCornerGraphTerm_nonneg _ _ _ _ _
        have hle : (∑ m : LiteralSideCounts d n, if ∃ σ, m.val σ < L then g N n m else 0) ≤
            κ * (a N ^ (-t) * markedCornerBoundarySum d S n L) := by
          unfold markedCornerBoundarySum
          rw [← mul_assoc, Finset.mul_sum]
          apply Finset.sum_le_sum
          intro m _
          by_cases hm : ∃ σ, m.val σ < L
          · rw [if_pos hm, if_pos (hm.imp fun σ hσ => hσ.le)]
          · rw [if_neg hm]
            exact mul_nonneg (mul_nonneg hκ.le
              (Real.rpow_nonneg (by unfold a edgeScale alpha; positivity) _))
              (by split_ifs <;> first | exact hU m | exact le_rfl)
        have hnonneg : 0 ≤ ∑ m : LiteralSideCounts d n,
            if ∃ σ, m.val σ < L then g N n m else 0 :=
          Finset.sum_nonneg fun m _ => by split_ifs <;> first | exact hg N n m | exact le_rfl
        have hb : a N ^ (-t) * markedCornerBoundarySum d S n L < δ / κ := by
          apply (le_abs_self _).trans_lt
          simpa only [a, t, neg_div, Real.norm_eq_abs, sub_zero] using hN n hn
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hnonneg]
        exact hle.trans_lt ((mul_lt_mul_of_pos_left hb hκ).trans_eq
          (by field_simp [hκ.ne']))
    apply happrox.trans
    intro δ hδ
    filter_upwards [hRiemann (δ / κ) (by positivity)] with N hN
    intro n hn
    rw [hgsum, integral]
    have hN' := hN n hn
    rw [← mul_assoc ((8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ))),
      mul_comm ((8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ))) ((4 * Real.pi) ^ (-(s : ℝ)))]
    change ‖κ * normalizedMarkedGraphSum A (a N) n -
      κ * ∫ y, integrand A (normalizedPowers N (K N) n) y‖ < δ
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hκ.le]
    exact (mul_lt_mul_of_pos_left (by simpa only [a, Real.norm_eq_abs] using hN') hκ).trans_eq
      (by field_simp [hκ.ne'])

end
end GinibreProducts.Limits.RetainedGraphIntegral
