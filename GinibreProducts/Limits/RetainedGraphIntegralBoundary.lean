import GinibreProducts.Limits.RetainedGraphCoordinates
import GinibreProducts.Limits.RetainedGraphCutoff
import GinibreProducts.Estimates.FaceEnvelopeBoundary
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrability and boundary control in all retained side coordinates

Each edge factor is split between its two actual sides. The marked residual
factor has exponent −1/2 and is dominated by its −3/4 simplex factor on a
bounded positive face window. The existing product simplex estimates apply
after an index permutation that preserves Lebesgue measure.
-/

set_option autoImplicit false
open scoped BigOperators Topology
open MeasureTheory Filter

namespace GinibreProducts.Limits.RetainedGraphIntegral

noncomputable section

open Ribbon Ribbon.ActualMapClass Estimates

variable {E s V : ℕ} (A : RetainedMarkedMap E s V)

local instance boundarySideFintype : Fintype A.map.Side := Fintype.ofFinite _
local instance boundaryEdgeFintype : Fintype A.map.Edge := Fintype.ofFinite _
local instance boundarySideDecidableEq : DecidableEq A.map.Side := Classical.decEq _
local instance boundaryEdgeDecidableEq : DecidableEq A.map.Edge := Classical.decEq _

private def faceCoordinates (y : A.map.Side → ℝ) : FreeSide (sideDimensions A) → ℝ :=
  fun i => y ((sideCoordinates A).symm i)

private def faceCoordinateEquiv :
    (A.map.Side → ℝ) ≃ᵐ (FreeSide (sideDimensions A) → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : FreeSide (sideDimensions A) => ℝ) (sideCoordinates A)

private theorem faceCoordinateEquiv_coe :
    (faceCoordinateEquiv A : (A.map.Side → ℝ) → FreeSide (sideDimensions A) → ℝ) =
      faceCoordinates A := by
  funext y i
  change MeasurableEquiv.piCongrLeft (fun _ : FreeSide (sideDimensions A) => ℝ)
    (sideCoordinates A) y i = y ((sideCoordinates A).symm i)
  simpa only [Equiv.apply_symm_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply (sideCoordinates A)
      (β := fun _ => ℝ) y ((sideCoordinates A).symm i))

private theorem faceCoordinates_measurePreserving :
    MeasurePreserving (faceCoordinates A) volume volume := by
  rw [← faceCoordinateEquiv_coe A]
  exact volume_measurePreserving_piCongrLeft (fun _ : FreeSide (sideDimensions A) => ℝ)
    (sideCoordinates A)

private theorem sideLength_faceCoordinates (x : Fin s → ℝ) (y : A.map.Side → ℝ)
    (r : Fin s) (i : Option (Fin (sideDimensions A r))) :
    sideLength (sideDimensions A) x (faceCoordinates A y) ⟨r, i⟩ =
      match i with
      | none => cornerLength A x y r
      | some j => y ((sideCoordinates A).symm ⟨r, j⟩) := by
  cases i with
  | none =>
    simp only [sideLength_marked, cornerLength, faceLength_eq_sum_coordinates, faceCoordinates]
  | some j => rfl

private theorem ae_side_ne_zero :
    ∀ᵐ y : A.map.Side → ℝ ∂volume, ∀ σ, y σ ≠ 0 := by
  rw [volume_pi]
  exact eventually_all.mpr fun σ =>
    Measure.ae_eval_ne (fun _ : A.map.Side => (volume : Measure ℝ)) σ 0

private theorem positiveFaceFiber_of_domain {x : Fin s → ℝ} {y : A.map.Side → ℝ}
    (hy : y ∈ domain A x) (hn : ∀ σ, y σ ≠ 0) :
    faceCoordinates A y ∈ positiveFaceFiber (sideDimensions A) x := by
  rintro ⟨r, i⟩
  rw [sideLength_faceCoordinates]
  cases i with
  | none => exact cornerLength_pos A hy r
  | some j => exact lt_of_le_of_ne (hy.1 _) (Ne.symm (hn _))

private theorem sidePowerEnvelope_faceCoordinates (x : Fin s → ℝ)
    (y : A.map.Side → ℝ) (hy : faceCoordinates A y ∈ positiveFaceFiber (sideDimensions A) x) :
    sidePowerEnvelope (sideDimensions A) x (faceCoordinates A y) =
      (∏ r, cornerLength A x y r ^ (-3 / 4 : ℝ)) *
        ∏ σ, y σ ^ (-3 / 4 : ℝ) := by
  classical
  rw [sidePowerEnvelope, if_pos hy, Fintype.prod_sigma]
  simp_rw [Fintype.prod_option, sideLength_faceCoordinates]
  rw [Finset.prod_mul_distrib,
    ← Fintype.prod_sigma' (fun r j => y ((sideCoordinates A).symm ⟨r, j⟩) ^ (-3 / 4 : ℝ))]
  exact congrArg ((∏ r, cornerLength A x y r ^ (-3 / 4 : ℝ)) * ·)
    ((sideCoordinates A).symm.prod_comp (fun σ => y σ ^ (-3 / 4 : ℝ)))

private theorem edgeFactors_le_sideFactors (y : A.map.Side → ℝ)
    (hy : ∀ σ, 0 < y σ) :
    (∏ e, edgeLength A y e ^ (-3 / 2 : ℝ)) ≤ ∏ σ, y σ ^ (-3 / 4 : ℝ) := by
  classical
  calc
    _ ≤ ∏ e : A.map.Edge, y (edgeSideEquiv A (e, false)) ^ (-3 / 4 : ℝ) *
        y (edgeSideEquiv A (e, true)) ^ (-3 / 4 : ℝ) := by
      apply Finset.prod_le_prod
      · intro e _
        exact Real.rpow_nonneg (edgeLength_nonneg A (fun σ => (hy σ).le) e) _
      · intro e _
        rw [edgeLength_eq_sum_coordinates]
        simp only [retainedIncidence, Equiv.trans_apply, Equiv.symm_apply_apply]
        exact singular_edge_le_side_powers (hy _) (hy _)
    _ = ∏ p : A.map.Edge × Bool, y (edgeSideEquiv A p) ^ (-3 / 4 : ℝ) := by
      rw [Fintype.prod_prod_type]
      simp [mul_comm]
    _ = _ := (edgeSideEquiv A).prod_comp (fun σ => y σ ^ (-3 / 4 : ℝ))

private theorem density_le_envelope {M : ℝ} {x : Fin s → ℝ}
    (hM : 0 ≤ M) (hx : ∀ r, x r ≤ M) {y : A.map.Side → ℝ}
    (hy : y ∈ domain A x) (hn : ∀ σ, y σ ≠ 0) :
    density A x y ≤
      (M ^ (1 / 4 : ℝ)) ^ s * sidePowerEnvelope (sideDimensions A) x (faceCoordinates A y) := by
  classical
  have hmark (r : Fin s) : cornerLength A x y r ^ (-1 / 2 : ℝ) ≤
      M ^ (1 / 4 : ℝ) * cornerLength A x y r ^ (-3 / 4 : ℝ) := by
    have hp := cornerLength_pos A hy r
    have hle : cornerLength A x y r ≤ M := by
      have hface := faceLength_nonneg A hy.1 r
      exact (sub_le_self _ hface).trans (hx r)
    calc
      _ = cornerLength A x y r ^ (1 / 4 : ℝ) *
          cornerLength A x y r ^ (-3 / 4 : ℝ) := by
        rw [← Real.rpow_add hp]
        congr 1
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hp.le hle (by norm_num))
        (Real.rpow_nonneg hp.le _)
  have hmarks :
      (∏ r, cornerLength A x y r ^ (-1 / 2 : ℝ)) ≤
        (M ^ (1 / 4 : ℝ)) ^ s * ∏ r, cornerLength A x y r ^ (-3 / 4 : ℝ) := by
    calc
      _ ≤ ∏ r : Fin s, M ^ (1 / 4 : ℝ) * cornerLength A x y r ^ (-3 / 4 : ℝ) :=
        Finset.prod_le_prod (fun r _ => Real.rpow_nonneg (cornerLength_pos A hy r).le _)
          (fun r _ => hmark r)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  rw [sidePowerEnvelope_faceCoordinates A x y (positiveFaceFiber_of_domain A hy hn)]
  unfold density
  rw [← mul_assoc]
  exact mul_le_mul hmarks (edgeFactors_le_sideFactors A y
      (fun σ => lt_of_le_of_ne (hy.1 σ) (Ne.symm (hn σ))))
    (Finset.prod_nonneg fun e _ => Real.rpow_nonneg (edgeLength_nonneg A hy.1 e) _)
    (mul_nonneg (pow_nonneg (Real.rpow_nonneg hM _) _)
      (Finset.prod_nonneg fun r _ => Real.rpow_nonneg (cornerLength_pos A hy r).le _))

private theorem measurable_integrand (x : Fin s → ℝ) : Measurable (integrand A x) := by
  classical
  have hDensity : Measurable (density A x) := by
    unfold density
    apply Measurable.mul
    · exact Finset.measurable_fun_prod _ fun r _ =>
        ((continuous_const.sub (continuous_faceLength A r)).measurable).pow_const _
    · apply Finset.measurable_fun_prod
      intro e _
      have he : Continuous (fun y : A.map.Side → ℝ => edgeLength A y e) := by
        unfold edgeLength
        fun_prop
      exact he.measurable.pow_const _
  exact Measurable.ite (measurable_domain A x) hDensity measurable_const

private theorem sidePowerEnvelope_nonneg (x : Fin s → ℝ)
    (z : FreeSide (sideDimensions A) → ℝ) :
    0 ≤ sidePowerEnvelope (sideDimensions A) x z := by
  classical
  unfold sidePowerEnvelope
  split_ifs with h
  · exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (h i).le _
  · exact le_rfl

/-- The retained integral is finite for each positive perimeter vector. -/
theorem integrable_integrand (x : Fin s → ℝ) (hx : ∀ r, 0 < x r) :
    Integrable (integrand A x) := by
  classical
  let M : ℝ := 1 + ∑ r, x r
  have hM : 0 < M := by
    dsimp [M]
    exact add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun r _ => (hx r).le)
  have hxM : ∀ r, x r ≤ M := fun r =>
    (Finset.single_le_sum (f := x) (fun j _ => (hx j).le) (Finset.mem_univ r)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hEnv := ((faceCoordinates_measurePreserving A).integrable_comp_of_integrable
    (integrable_sidePowerEnvelope (sideDimensions A) x hx)).const_mul ((M ^ (1 / 4 : ℝ)) ^ s)
  refine hEnv.mono' (measurable_integrand A x).aestronglyMeasurable ?_
  filter_upwards [ae_side_ne_zero A] with y hn
  rw [Real.norm_eq_abs, abs_of_nonneg (integrand_nonneg A x y)]
  by_cases hy : y ∈ domain A x
  · simpa only [integrand, if_pos hy, Function.comp_apply] using
      density_le_envelope A hM.le hxM hy hn
  · rw [integrand, if_neg hy]
    exact mul_nonneg (pow_nonneg (Real.rpow_nonneg hM.le _) _)
      (sidePowerEnvelope_nonneg A x _)

private theorem cutoffIntegral_eq_integral {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (x : Fin s → ℝ) (hx : ∀ r, x r ≤ M) :
    cutoffIntegral A η (2 * M + 1) x = ∫ y, gatedKernel A η 0 x y := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  by_contra h
  exact hy (gatedKernel_support_box A hη hM hx 0 h)

private theorem integrable_gatedKernel {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (x : Fin s → ℝ) (hx : ∀ r, x r ≤ M) :
    Integrable (gatedKernel A η 0 x) := by
  have h : Continuous (gatedKernel A η 0 x) :=
    (continuous_gatedKernel A hη).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  apply h.integrable_of_hasCompactSupport
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (gatedKernel_support_box A hη hM hx 0) isClosed_Icc)

private theorem gatedKernel_le_integrand {η : ℝ} (hη : 0 < η)
    (x : Fin s → ℝ) (y : A.map.Side → ℝ) :
    gatedKernel A η 0 x y ≤ integrand A x y := by
  rw [gatedKernel_zero_eq_cutoffGate_mul_integrand A hη x y]
  exact mul_le_of_le_one_left (integrand_nonneg A x y) (cutoffGate_le_one A η x y)

private theorem integrand_sub_gatedKernel_le {η M : ℝ}
    (hη : 0 < η) (hM : 0 ≤ M) (x : Fin s → ℝ) (hx : ∀ r, x r ≤ M)
    {y : A.map.Side → ℝ} (hn : ∀ σ, y σ ≠ 0) :
    integrand A x y - gatedKernel A η 0 x y ≤
      (M ^ (1 / 4 : ℝ)) ^ s *
        sidePowerBoundaryEnvelope (sideDimensions A) x (2 * η) (faceCoordinates A y) := by
  classical
  rw [gatedKernel_zero_eq_cutoffGate_mul_integrand A hη x y]
  by_cases hsmall : ∃ i : FaceSide (sideDimensions A),
      sideLength (sideDimensions A) x (faceCoordinates A y) i ≤ 2 * η
  · rw [sidePowerBoundaryEnvelope, if_pos hsmall]
    apply le_trans (sub_le_self _ (mul_nonneg
      (cutoffGate_nonneg A η x y) (integrand_nonneg A x y)))
    by_cases hy : y ∈ domain A x
    · simpa only [integrand, if_pos hy] using density_le_envelope A hM hx hy hn
    · rw [integrand, if_neg hy]
      exact mul_nonneg (pow_nonneg (Real.rpow_nonneg hM _) _)
        (sidePowerEnvelope_nonneg A x _)
  · have hlen (i : FaceSide (sideDimensions A)) :
        2 * η < sideLength (sideDimensions A) x (faceCoordinates A y) i :=
      lt_of_not_ge fun hi => hsmall ⟨i, hi⟩
    have hq (r : Fin s) : 2 * η ≤ cornerLength A x y r := by
      simpa only [sideLength_faceCoordinates] using (hlen ⟨r, none⟩).le
    have hs (σ : A.map.Side) : 2 * η ≤ y σ := by
      let i := sideCoordinates A σ
      simpa only [sideLength_faceCoordinates, Sigma.eta, Equiv.symm_apply_apply, i]
        using (hlen ⟨i.1, some i.2⟩).le
    rw [cutoffGate_eq_one A hη hs hq, one_mul, sub_self,
      sidePowerBoundaryEnvelope, if_neg hsmall, mul_zero]

private theorem abs_integral_sub_cutoffIntegral_le_envelope {η M : ℝ}
    (hη : 0 < η) (hM : 0 ≤ M) (x : Fin s → ℝ)
    (hx : ∀ r, 0 < x r) (hxM : ∀ r, x r ≤ M) :
    |(∫ y, integrand A x y) - cutoffIntegral A η (2 * M + 1) x| ≤
      (M ^ (1 / 4 : ℝ)) ^ s *
        ∫ z, sidePowerBoundaryEnvelope (sideDimensions A) x (2 * η) z := by
  have hI := integrable_integrand A x hx
  have hC := integrable_gatedKernel A hη hM x hxM
  have hEnv := (faceCoordinates_measurePreserving A).integrable_comp_of_integrable
    (integrable_sidePowerBoundaryEnvelope (sideDimensions A) x hx (2 * η))
  rw [cutoffIntegral_eq_integral A hη hM x hxM, ← integral_sub hI hC]
  rw [abs_of_nonneg (MeasureTheory.integral_nonneg (fun y =>
    sub_nonneg.mpr (gatedKernel_le_integrand A hη x y)))]
  calc
    _ ≤ ∫ y, (M ^ (1 / 4 : ℝ)) ^ s *
        sidePowerBoundaryEnvelope (sideDimensions A) x (2 * η) (faceCoordinates A y) :=
      integral_mono_ae (hI.sub hC) (hEnv.const_mul _) (by
        filter_upwards [ae_side_ne_zero A] with y hn
        exact integrand_sub_gatedKernel_le A hη hM x hxM hn)
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      refine (faceCoordinates_measurePreserving A).integral_comp ?_
        (sidePowerBoundaryEnvelope (sideDimensions A) x (2 * η))
      rw [← faceCoordinateEquiv_coe A]
      exact (faceCoordinateEquiv A).measurableEmbedding

/-- The cutoff approximates the unnormalized integral uniformly on positive face windows. -/
theorem eventually_uniform_cutoffIntegral_error (ε M : ℝ) (hε : 0 < ε) (hεM : ε ≤ M)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x : Fin s → ℝ, (∀ r, ε ≤ x r ∧ x r ≤ M) →
      |(∫ y, integrand A x y) - cutoffIntegral A η (2 * M + 1) x| < δ := by
  have hM := hε.trans_le hεM
  let W := (M ^ (1 / 4 : ℝ)) ^ s
  have hW : 0 < W := pow_pos (Real.rpow_pos_of_pos hM _) _
  have hmul : Tendsto (fun η : ℝ => 2 * η) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      ((tendsto_id : Tendsto (fun η : ℝ => η) (𝓝 0) (𝓝 0)).const_mul 2).mono_left nhdsWithin_le_nhds
  filter_upwards [hmul.eventually
    (eventually_uniform_sidePowerBoundary_small (sideDimensions A) ε M hε (δ / W) (div_pos hδ hW)),
    (self_mem_nhdsWithin : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η)] with η hb hη x hx
  refine (abs_integral_sub_cutoffIntegral_le_envelope A hη hM.le x
    (fun r => hε.trans_le (hx r).1) (fun r => (hx r).2)).trans_lt ?_
  simpa only [mul_comm] using (lt_div_iff₀ hW).mp
    (hb x hx (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt (show 0 < η from hη))))

end
end GinibreProducts.Limits.RetainedGraphIntegral
