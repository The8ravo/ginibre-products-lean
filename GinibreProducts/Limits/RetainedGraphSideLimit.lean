import GinibreProducts.Limits.RetainedGraphRiemann
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Data.Finset.DenselyOrdered

/-! The moving-perimeter side sum and its graph integral. -/

set_option autoImplicit false
open scoped BigOperators Topology ENNReal
open MeasureTheory Filter

namespace GinibreProducts.Limits.RetainedGraphIntegral
noncomputable section

open Ribbon Ribbon.ActualMapClass Estimates

variable {E s V : ℕ} (A : RetainedMarkedMap E s V)

local instance : Fintype A.map.Side := Fintype.ofFinite _
local instance : Fintype A.map.Edge := Fintype.ofFinite _
local instance : DecidableEq A.map.Side := Classical.decEq _
local instance : DecidableEq A.map.Edge := Classical.decEq _

/-- The difference of two cutoff integrals is bounded by their respective
discrete boundary errors, after taking the limit along rounded perimeters. -/
private theorem cutoffIntegral_cauchy_bound {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η θ : ℝ}, 0 < η → η ≤ ε / 8 → 0 < θ → θ ≤ ε / 8 →
      ∀ x : Fin s → ℝ, (∀ r, ε ≤ x r ∧ x r ≤ M) →
        |cutoffIntegral A θ (2 * M + 1) x - cutoffIntegral A η (2 * M + 1) x| ≤
          C * (η ^ (1 / 4 : ℝ) + θ ^ (1 / 4 : ℝ)) := by
  obtain ⟨D, hD, hbound⟩ :=
    normalizedBoundarySum_compact_bound A (M := M) (half_pos hε)
  refine ⟨D * (2 : ℝ) ^ (1 / 4 : ℝ), by positivity, ?_⟩
  intro η θ hη hηε hθ hθε x hx
  let n (a : ℝ) (r : Fin s) : ℕ := ⌊a * x r⌋₊
  let p (a : ℝ) (r : Fin s) : ℝ := (n a r : ℝ) / a
  have hsample : ∀ᶠ a : ℝ in atTop, 2 ≤ a ∧ ∀ r, x r - 1 / a ≤ p a r ∧ p a r ≤ x r := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with a ha
    have ha0 : 0 < a := by linarith
    refine ⟨ha, fun r => ⟨?_, ?_⟩⟩
    · apply (le_div_iff₀ ha0).mpr
      rw [sub_mul, div_mul_cancel₀ _ ha0.ne']
      dsimp [n]
      linarith [Nat.lt_floor_add_one (a * x r)]
    · apply (div_le_iff₀ ha0).mpr
      rw [mul_comm (x r) a]
      exact Nat.floor_le (mul_nonneg ha0.le (hε.le.trans (hx r).1))
  have hwin : ∀ᶠ a : ℝ in atTop, ∀ r, ε / 2 ≤ p a r ∧ p a r ≤ M := by
    filter_upwards [hsample, eventually_ge_atTop (2 / ε)] with a ha hbig r
    have hsmall : 1 / a ≤ ε / 2 := (div_le_iff₀ (by linarith [ha.1] : 0 < a)).mpr
      (by nlinarith [(div_le_iff₀ hε).mp hbig])
    exact ⟨by linarith [(ha.2 r).1, (hx r).1], (ha.2 r).2.trans (hx r).2⟩
  have hinv : Tendsto (fun a : ℝ => 1 / a) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0))
  have hp : Tendsto p atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun r => tendsto_iff_dist_tendsto_zero.mpr ?_
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ hinv
    filter_upwards [hsample] with a ha
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ha.2 r).2)]
    linarith [(ha.2 r).1]
  have hcut {τ : ℝ} (hτ : 0 < τ) :
      Tendsto (fun a => normalizedCutoffSum A τ a (n a)) atTop
        (𝓝 (cutoffIntegral A τ (2 * M + 1) x)) := by
    apply ((continuous_cutoffIntegral A hτ _).continuousAt.tendsto.comp hp).congr_dist
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [normalizedCutoffSum_limit A hτ (ε / 2) M (hε.le.trans hεM) δ hδ, hwin]
      with a hc hw
    simpa only [Function.comp_apply, Real.dist_eq, sub_zero, abs_abs, abs_sub_comm] using
      hc (n a) hw
  have hpow (τ : ℝ) : Tendsto (fun a : ℝ => (2 * τ + 1 / a) ^ (1 / 4 : ℝ)) atTop
      (𝓝 ((2 * τ) ^ (1 / 4 : ℝ))) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hinv).rpow_const
      (x := 2 * τ + 0) (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hlim : |cutoffIntegral A θ (2 * M + 1) x - cutoffIntegral A η (2 * M + 1) x| ≤
      D * ((2 * η) ^ (1 / 4 : ℝ) + (2 * θ) ^ (1 / 4 : ℝ)) := by
    apply le_of_tendsto_of_tendsto ((hcut hθ).sub (hcut hη)).abs
      (((hpow η).add (hpow θ)).const_mul D)
    filter_upwards [hsample, hwin] with a ha hw
    have ha0 : 0 < a := by linarith [ha.1]
    have hb {τ : ℝ} (hτ : 0 < τ) (hτε : τ ≤ ε / 8) :
        |normalizedMarkedGraphSum A a (n a) - normalizedCutoffSum A τ a (n a)| ≤
          D * (2 * τ + 1 / a) ^ (1 / 4 : ℝ) := by
      rw [one_div]
      exact (abs_normalizedMarkedGraphSum_sub_cutoff_le_boundary A hτ ha0 (n a)).trans
        (hbound (n a) (by linarith [ha.1]) (by positivity) (by linarith)
          (fun r => (hw r).1) (fun r => (hw r).2))
    calc
      _ ≤ |normalizedCutoffSum A θ a (n a) - normalizedMarkedGraphSum A a (n a)| +
          |normalizedMarkedGraphSum A a (n a) - normalizedCutoffSum A η a (n a)| :=
        abs_sub_le _ _ _
      _ ≤ D * (2 * θ + 1 / a) ^ (1 / 4 : ℝ) + D * (2 * η + 1 / a) ^ (1 / 4 : ℝ) :=
        add_le_add (by rw [abs_sub_comm]; exact hb hθ hθε) (hb hη hηε)
      _ = _ := by ring
  simpa only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hη.le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hθ.le, ← mul_add, mul_assoc] using hlim

private theorem cutoffIntegral_eq_integral {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (x : Fin s → ℝ) (hx : ∀ r, x r ≤ M) :
    cutoffIntegral A η (2 * M + 1) x = ∫ y, gatedKernel A η 0 x y :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy =>
    not_not.mp fun h => hy (gatedKernel_support_box A hη hM hx 0 h)

private theorem integrable_gatedKernel {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (x : Fin s → ℝ) (hx : ∀ r, x r ≤ M) : Integrable (gatedKernel A η 0 x) := by
  have h : Continuous (gatedKernel A η 0 x) :=
    (continuous_gatedKernel A hη).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact h.integrable_of_hasCompactSupport (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (gatedKernel_support_box A hη hM hx 0) isClosed_Icc))

private theorem measurable_integrand (x : Fin s → ℝ) : Measurable (integrand A x) := by
  unfold integrand density
  exact Measurable.ite (measurable_domain A x)
    ((Finset.measurable_fun_prod _ fun r _ =>
      ((continuous_const.sub (continuous_faceLength A r)).measurable).pow_const _).mul
      (Finset.measurable_fun_prod _ fun e _ => by
        have he : Continuous (fun y => edgeLength A y e) := by unfold edgeLength; fun_prop
        exact he.measurable.pow_const _)) measurable_const

private theorem sideCutoff_antitone {η θ t : ℝ} (hθ : 0 < θ) (h : θ ≤ η) :
    sideCutoff η t ≤ sideCutoff θ t := by
  by_cases ht : 0 ≤ t
  · exact max_le_max_left _ (min_le_min_left _
      (sub_le_sub_right (div_le_div_of_nonneg_left ht hθ h) _))
  · rw [sideCutoff_eq_zero (hθ.trans_le h) (by linarith)]
    exact sideCutoff_nonneg _ _

private theorem cutoffGate_antitone {η θ : ℝ} (hθ : 0 < θ) (h : θ ≤ η)
    (x : Fin s → ℝ) (y : A.map.Side → ℝ) :
    cutoffGate A η x y ≤ cutoffGate A θ x y := by
  unfold cutoffGate
  exact mul_le_mul
    (Finset.prod_le_prod (fun _ _ => sideCutoff_nonneg _ _) (fun _ _ => sideCutoff_antitone hθ h))
    (Finset.prod_le_prod (fun _ _ => sideCutoff_nonneg _ _) (fun _ _ => sideCutoff_antitone hθ h))
    (Finset.prod_nonneg fun _ _ => sideCutoff_nonneg _ _)
    (Finset.prod_nonneg fun _ _ => sideCutoff_nonneg _ _)

/-- Uniform boundedness of the cutoff integrals suffices for the real integral limit. -/
private theorem cutoffIntegral_tendsto_integral {M B : ℝ} (hM : 0 ≤ M)
    (x : Fin s → ℝ) (hx : ∀ r, x r ≤ M) (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n)
    (hθmono : Antitone θ) (hθlim : Tendsto θ atTop (𝓝 0))
    (hB : ∀ n, cutoffIntegral A (θ n) (2 * M + 1) x ≤ B) :
    Tendsto (fun n => cutoffIntegral A (θ n) (2 * M + 1) x) atTop
      (𝓝 (∫ y, integrand A x y)) := by
  let f (n : ℕ) := gatedKernel A (θ n) 0 x
  have hnonneg (n) (y : A.map.Side → ℝ) : 0 ≤ f n y := by
    change 0 ≤ gatedKernel A (θ n) 0 x y
    rw [gatedKernel_zero_eq_cutoffGate_mul_integrand A (hθ n)]
    exact mul_nonneg (cutoffGate_nonneg A ..) (integrand_nonneg A ..)
  have hmono (y : A.map.Side → ℝ) : Monotone (fun n => f n y) := by
    intro i j hij
    change gatedKernel A (θ i) 0 x y ≤ gatedKernel A (θ j) 0 x y
    rw [gatedKernel_zero_eq_cutoffGate_mul_integrand A (hθ i),
      gatedKernel_zero_eq_cutoffGate_mul_integrand A (hθ j)]
    exact mul_le_mul_of_nonneg_right (cutoffGate_antitone A (hθ j) (hθmono hij) x y)
      (integrand_nonneg A x y)
  have hae : ∀ᵐ y : A.map.Side → ℝ ∂volume, ∀ σ, y σ ≠ 0 := by
    rw [volume_pi]
    exact eventually_all.mpr fun σ =>
      Measure.ae_eval_ne (fun _ : A.map.Side => (volume : Measure ℝ)) σ 0
  have hpoint : ∀ᵐ y : A.map.Side → ℝ ∂volume,
      Tendsto (fun n => f n y) atTop (𝓝 (integrand A x y)) := by
    filter_upwards [hae] with y hy
    apply tendsto_const_nhds.congr'
    by_cases hd : y ∈ domain A x
    · have hsmall : Tendsto (fun n => 2 * θ n) atTop (𝓝 0) := by
        simpa only [mul_zero] using hθlim.const_mul (2 : ℝ)
      have hs : ∀ᶠ n in atTop, ∀ σ, 2 * θ n ≤ y σ := eventually_all.mpr fun σ =>
        (hsmall.eventually (Iio_mem_nhds (lt_of_le_of_ne (hd.1 σ) (Ne.symm (hy σ))))).mono
          fun _ hn => (show _ < _ from hn).le
      have hq : ∀ᶠ n in atTop, ∀ r, 2 * θ n ≤ cornerLength A x y r :=
        eventually_all.mpr fun r => (hsmall.eventually (Iio_mem_nhds (cornerLength_pos A hd r))).mono
          fun _ hn => (show _ < _ from hn).le
      filter_upwards [hs, hq] with n hsn hqn
      change integrand A x y = gatedKernel A (θ n) 0 x y
      rw [gatedKernel_zero_eq_cutoffGate_mul_integrand A (hθ n),
        cutoffGate_eq_one A (hθ n) hsn hqn, one_mul]
    · exact Eventually.of_forall fun n => by
        change integrand A x y = gatedKernel A (θ n) 0 x y
        simp [gatedKernel_zero_eq_cutoffGate_mul_integrand A (hθ n), integrand, hd]
  have hL := lintegral_tendsto_of_tendsto_of_monotone (μ := volume)
    (f := fun n y => ENNReal.ofReal (f n y)) (F := fun y => ENNReal.ofReal (integrand A x y))
    (fun n => (integrable_gatedKernel A (hθ n) hM x hx).aemeasurable.ennreal_ofReal)
    (Eventually.of_forall fun y i j hij => ENNReal.ofReal_le_ofReal (hmono y hij))
    (hpoint.mono fun _ h => (ENNReal.continuous_ofReal.tendsto _).comp h)
  have heq (n : ℕ) : ∫⁻ y, ENNReal.ofReal (f n y) =
      ENNReal.ofReal (cutoffIntegral A (θ n) (2 * M + 1) x) := by
    rw [cutoffIntegral_eq_integral A (hθ n) hM x hx]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_gatedKernel A (hθ n) hM x hx)
      (Eventually.of_forall (hnonneg n))).symm
  have hfin : (∫⁻ y, ENNReal.ofReal (integrand A x y)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| le_of_tendsto' hL fun n =>
      (heq n).le.trans (ENNReal.ofReal_le_ofReal (hB n))
  have hto (n : ℕ) : (∫⁻ y, ENNReal.ofReal (f n y)).toReal =
      cutoffIntegral A (θ n) (2 * M + 1) x := by
    rw [heq, ENNReal.toReal_ofReal]
    rw [cutoffIntegral_eq_integral A (hθ n) hM x hx]
    exact MeasureTheory.integral_nonneg (hnonneg n)
  have hF : (∫⁻ y, ENNReal.ofReal (integrand A x y)).toReal = ∫ y, integrand A x y :=
    (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (integrand_nonneg A x))
      (measurable_integrand A x).aestronglyMeasurable).symm
  simpa only [Function.comp_def, hto, hF] using (ENNReal.continuousAt_toReal hfin).tendsto.comp hL

/-- The cutoff approximates the unnormalized integral uniformly on positive face windows. -/
private theorem eventually_uniform_cutoffIntegral_error (ε M : ℝ) (hε : 0 < ε) (hεM : ε ≤ M)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x : Fin s → ℝ, (∀ r, ε ≤ x r ∧ x r ≤ M) →
      |(∫ y, integrand A x y) - cutoffIntegral A η (2 * M + 1) x| < δ := by
  obtain ⟨C, hC, hcmp⟩ := cutoffIntegral_cauchy_bound A hε hεM
  let θ (n : ℕ) : ℝ := (ε / 8) / ((n : ℝ) + 1)
  have hθ (n : ℕ) : 0 < θ n := by dsimp [θ]; positivity
  have hθcap (n : ℕ) : θ n ≤ ε / 8 := by
    exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hθmono : Antitone θ := by
    intro i j hij
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  have hθlim : Tendsto θ atTop (𝓝 0) := by
    have hNat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
    simpa only [θ, div_eq_mul_inv, Pi.inv_apply, mul_zero] using hNat.inv_tendsto_atTop.const_mul (ε / 8)
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hθpow : Tendsto (fun n => θ n ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    hθlim.rpow_const_nhds_zero hr
  have hηpos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have hηcap : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ ε / 8 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by positivity))
  have hηlim : Tendsto (fun η : ℝ => C * η ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      ((tendsto_id : Tendsto (fun η : ℝ => η) (𝓝 0) (𝓝 0)).rpow_const_nhds_zero hr
        |>.const_mul C).mono_left nhdsWithin_le_nhds
  filter_upwards [hηpos, hηcap, hηlim.eventually (Iio_mem_nhds hδ)] with η hη hcap hsmall x hx
  let G (ζ : ℝ) := cutoffIntegral A ζ (2 * M + 1) x
  have hb (n : ℕ) : G (θ n) ≤ G η + C * (η ^ (1 / 4 : ℝ) + (ε / 8) ^ (1 / 4 : ℝ)) := by
    have hd := (le_abs_self (G (θ n) - G η)).trans (hcmp hη hcap (hθ n) (hθcap n) x hx)
    have hp := Real.rpow_le_rpow (hθ n).le (hθcap n) hr.le
    linarith [mul_le_mul_of_nonneg_left (add_le_add_left hp (η ^ (1 / 4 : ℝ))) hC]
  have hlim := cutoffIntegral_tendsto_integral A (hε.trans_le hεM).le x (fun r => (hx r).2)
    θ hθ hθmono hθlim hb
  have hl : Tendsto (fun n => |G (θ n) - G η|) atTop
      (𝓝 |(∫ y, integrand A x y) - G η|) := (hlim.sub_const (G η)).abs
  have hu : Tendsto (fun n => C * (η ^ (1 / 4 : ℝ) + θ n ^ (1 / 4 : ℝ))) atTop
      (𝓝 (C * η ^ (1 / 4 : ℝ))) := by
    simpa only [add_zero] using (hθpow.const_add (η ^ (1 / 4 : ℝ))).const_mul C
  exact (le_of_tendsto_of_tendsto' hl hu
    (fun n => hcmp hη hcap (hθ n) (hθcap n) x hx)).trans_lt hsmall

/-- The retained marked integral is continuous on each compact positive
perimeter window. -/
theorem continuousOn_integral_window (ε M : ℝ) (hε : 0 < ε) (hεM : ε ≤ M) :
    ContinuousOn (integral A) (Set.Icc (fun _ : Fin s => ε) (fun _ => M)) := by
  exact continuousOn_integral_window_of_boundary A ε M
    (eventually_uniform_cutoffIntegral_error A ε M hε hεM)

/-- Continuity for strictly positive perimeters follows by taking a window
with the given perimeter vector in its interior. -/
theorem continuousOn_integral :
    ContinuousOn (integral A) {x : Fin s → ℝ | ∀ r, 0 < x r} := by
  intro x hx
  obtain ⟨ε, hε, hεlt⟩ := (Set.finite_singleton (0 : ℝ)).exists_between'
    (Set.finite_range x) (by rintro y rfl z ⟨r, rfl⟩; exact hx r)
  obtain ⟨M, hM⟩ := Finite.exists_le x
  let b := max M ε + 1
  have hb (r : Fin s) : x r < b := by dsimp [b]; linarith [hM r, le_max_left M ε]
  have hεb : ε ≤ b := by dsimp [b]; linarith [le_max_right M ε]
  exact ((continuousOn_integral_window A ε b (hε 0 rfl) hεb).continuousAt
    (pi_Icc_mem_nhds (fun r => hεlt (x r) ⟨r, rfl⟩) hb)).continuousWithinAt

/-- Uniform convergence of the uncut side sum to the marked graph integral,
before multiplying by the manuscript's normalization constant. -/
theorem side_sum_limit (ε M : ℝ) (hε : 0 < ε) (hεM : ε ≤ M) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ a : ℝ in atTop, ∀ n : Fin s → ℕ,
      (∀ r, ε ≤ (n r : ℝ) / a ∧ (n r : ℝ) / a ≤ M) →
      |normalizedMarkedGraphSum A a n -
        (4 * Real.pi) ^ s * integral A (fun r => (n r : ℝ) / a)| < δ := by
  obtain ⟨Cd, hCd, hd⟩ := normalizedBoundarySum_compact_bound A (M := M) hε
  let C := Cd * (2 : ℝ) ^ (1 / 4 : ℝ)
  have hC : 0 ≤ C := mul_nonneg hCd.le (by positivity)
  have hDisc (a η : ℝ) (n : Fin s → ℕ) (ha : 2 ≤ a) (hη : 0 < η) (hητ : η ≤ ε / 4)
      (hn : ∀ r, ε ≤ (n r : ℝ) / a ∧ (n r : ℝ) / a ≤ M) :
      normalizedBoundarySum A a n ⌊(2 * η * a)⌋₊ ≤ C * (η + 1 / a) ^ (1 / 4 : ℝ) := by
    have ha0 : 0 < a := by linarith
    have h4η : 2 * (2 * η) ≤ ε := by linarith
    have hpow : (2 * η + a⁻¹) ^ (1 / 4 : ℝ) ≤
        (2 : ℝ) ^ (1 / 4 : ℝ) * (η + 1 / a) ^ (1 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
        (show 0 ≤ η + 1 / a by positivity)]
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      rw [one_div]
      have hInv := inv_nonneg.mpr ha0.le
      linarith
    calc
      _ ≤ Cd * (2 * η + a⁻¹) ^ (1 / 4 : ℝ) :=
        hd n (by linarith) (by positivity) h4η (fun r => (hn r).1) (fun r => (hn r).2)
      _ ≤ Cd * ((2 : ℝ) ^ (1 / 4 : ℝ) * (η + 1 / a) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow hCd.le
      _ = _ := (mul_assoc _ _ _).symm
  simpa only [rawIntegral_eq A] using
    normalizedMarkedGraphSum_limit_of_boundary A ε M C (ε / 4) (hε.trans_le hεM).le hC
      (by positivity) hDisc (eventually_uniform_cutoffIntegral_error A ε M hε hεM)

/-- The same limit along any diverging scale. -/
theorem side_sum_limit_comp (ε M : ℝ) (hε : 0 < ε) (hεM : ε ≤ M)
    {ι : Type*} {l : Filter ι} {a : ι → ℝ} (ha : Tendsto a l atTop) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ n : Fin s → ℕ,
      (∀ r, ε ≤ (n r : ℝ) / a i ∧ (n r : ℝ) / a i ≤ M) →
      |normalizedMarkedGraphSum A (a i) n -
        (4 * Real.pi) ^ s * integral A (fun r => (n r : ℝ) / a i)| < δ := by
  intro δ hδ
  exact ha.eventually (side_sum_limit A ε M hε hεM δ hδ)

end
end GinibreProducts.Limits.RetainedGraphIntegral
