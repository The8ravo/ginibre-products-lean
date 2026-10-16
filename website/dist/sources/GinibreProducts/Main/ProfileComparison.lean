import GinibreProducts.Main.FullTraceTransfer
import GinibreProducts.Main.TargetEquivalence
import GinibreProducts.Model.MatchedWindow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Conditional comparison from common continuous cumulant profiles

This module assembles actual Gaussian trace cumulants from a common limiting
profile.  The analytic profile convergence is an explicit hypothesis, rather
than a theorem proved here.  Compactness supplies the bounds needed for
moment--cumulant inversion; the proved uniform floor estimate identifies the
profile at matched powers.
-/

set_option autoImplicit false
open Filter Topology

namespace GinibreProducts
noncomputable section

namespace UniformAssembly

variable {I X E : Type*} [NormedAddCommGroup E]
variable {L : Filter I} {W : I → Set X} {f g h : I → X → E}

theorem UniformlyCloseOn.symm (hfg : UniformlyCloseOn L W f g) :
    UniformlyCloseOn L W g f := by
  intro η hη
  filter_upwards [hfg η hη] with N hN
  intro x hx
  simpa only [norm_sub_rev] using hN x hx

theorem UniformlyCloseOn.trans (hfg : UniformlyCloseOn L W f g)
    (hgh : UniformlyCloseOn L W g h) : UniformlyCloseOn L W f h := by
  intro η hη
  filter_upwards [hfg (η / 2) (by positivity), hgh (η / 2) (by positivity)]
    with N hN hN'
  intro x hx
  have htri : ‖f N x - h N x‖ ≤ ‖f N x - g N x‖ + ‖g N x - h N x‖ := by
    calc
      ‖f N x - h N x‖ = ‖(f N x - g N x) + (g N x - h N x)‖ := by
        congr 1
        abel
      _ ≤ ‖f N x - g N x‖ + ‖g N x - h N x‖ := norm_add_le _ _
  exact htri.trans_lt (by linarith [hN x hx, hN' x hx])

theorem UniformlyCloseOn.eventuallyBoundedOn (hfg : UniformlyCloseOn L W f g)
    (hg : EventuallyBoundedOn L W g) : EventuallyBoundedOn L W f := by
  obtain ⟨C, hC, hbound⟩ := hg
  refine ⟨1 + C, by positivity, ?_⟩
  filter_upwards [hfg 1 zero_lt_one, hbound] with N hN hN'
  intro x hx
  calc
    ‖f N x‖ ≤ ‖f N x - g N x‖ + ‖g N x‖ := by
      calc
        ‖f N x‖ = ‖(f N x - g N x) + g N x‖ := by
          congr 1
          abel
        _ ≤ ‖f N x - g N x‖ + ‖g N x‖ := norm_add_le _ _
    _ ≤ 1 + C := add_le_add (hN x hx).le (hN' x hx)

end UniformAssembly

namespace ProfileComparison

/-- The continuum time variables associated to the actual integer powers. -/
def normalizedPowers {r : ℕ} (N K : ℕ) (n : Fin r → ℕ) : Fin r → ℝ :=
  fun j => (n j : ℝ) / edgeScale N K

/-- A compact coordinate box, with the standard maximum metric on `Fin r → ℝ`. -/
def timeBox (r : ℕ) (a b : ℝ) : Set (Fin r → ℝ) :=
  Set.Icc (fun _ => a) (fun _ => b)

/-- The natural domain of each continuum cumulant profile. -/
def positiveTimes (r : ℕ) : Set (Fin r → ℝ) :=
  {x | ∀ j, 0 < x j}

theorem isCompact_timeBox (r : ℕ) (a b : ℝ) : IsCompact (timeBox r a b) :=
  isCompact_Icc

theorem timeBox_subset_positiveTimes {r : ℕ} {a b : ℝ} (ha : 0 < a) :
    timeBox r a b ⊆ positiveTimes r :=
  fun _ hx j => ha.trans_le (hx.1 j)

theorem normalizedPowers_mem_timeBox {r N K : ℕ} {a b : ℝ} {n : Fin r → ℕ}
    (hn : powerWindow N K a b n) : normalizedPowers N K n ∈ timeBox r a b :=
  ⟨fun j => (hn j).2.1, fun j => (hn j).2.2⟩

theorem timeBox_mono {r : ℕ} {a b c d : ℝ} (hca : c ≤ a) (hbd : b ≤ d) :
    timeBox r a b ⊆ timeBox r c d :=
  fun _ hx => ⟨fun j => hca.trans (hx.1 j), fun j => (hx.2 j).trans hbd⟩

/-- Continuity on a positive compact box gives one bound for every power in
the corresponding moving discrete window. -/
theorem profile_eventuallyBoundedOn {K : ℕ → ℕ} {r : ℕ} {a b : ℝ}
    {P : (Fin r → ℝ) → ℝ} (hP : ContinuousOn P (timeBox r a b)) :
    UniformAssembly.EventuallyBoundedOn atTop (tracePowerWindow K r a b)
      (fun N n => P (normalizedPowers N (K N) n)) := by
  obtain ⟨C, hC⟩ := (isCompact_timeBox r a b).exists_bound_of_continuousOn hP
  refine ⟨max C 0, le_max_right _ _, Filter.Eventually.of_forall ?_⟩
  intro N n hn
  exact (hC _ (normalizedPowers_mem_timeBox hn)).trans (le_max_left _ _)

/-- The floor error vanishes in the maximum metric, uniformly in every power
and hence uniformly on every moving window. -/
theorem normalizedPowers_matched_eventually_dist_lt {K : ℕ → ℕ}
    (hK : sublinearFactors K) (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ n : Fin r → ℕ,
      dist (normalizedPowers N (K N) n)
        (normalizedPowers N 1 (matchedPowers (K N) n)) < δ := by
  filter_upwards [matchedPower_normalized_error_eventually_uniform hK hδ] with N hN
  intro n
  apply (dist_pi_lt_iff hδ).mpr
  intro j
  simpa only [normalizedPowers, matchedPowers, Real.dist_eq, abs_sub_comm]
    using hN (n j)

/-- A continuous profile is insensitive, uniformly on the moving window, to
the integer-floor change in the matched powers. -/
theorem profile_matched_uniformlyCloseOn {K : ℕ → ℕ}
    (hK : sublinearFactors K) {r : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {P : (Fin r → ℝ) → ℝ}
    (hP : ContinuousOn P (timeBox r (ε / 2) (M + 1))) :
    UniformAssembly.UniformlyCloseOn atTop (tracePowerWindow K r ε M)
      (fun N n => P (normalizedPowers N (K N) n))
      (fun N n => P (normalizedPowers N 1 (matchedPowers (K N) n))) := by
  have hu := (isCompact_timeBox r (ε / 2) (M + 1)).uniformContinuousOn_of_continuous hP
  intro η hη
  obtain ⟨δ, hδ, hcontrol⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  filter_upwards [normalizedPowers_matched_eventually_dist_lt hK r hδ,
    matchedPowers_eventually_powerWindow hK hε] with N hdist hwindow
  intro n hn
  have hsource : normalizedPowers N (K N) n ∈ timeBox r (ε / 2) (M + 1) :=
    timeBox_mono (by linarith) (by linarith) (normalizedPowers_mem_timeBox hn)
  have htarget := normalizedPowers_mem_timeBox (hwindow n hn)
  simpa only [Real.dist_eq, Real.norm_eq_abs] using
    hcontrol _ hsource _ htarget (hdist n)

/-- Uniform convergence of full actual connected trace sums to `P` on every
fixed positive coordinate box.  This is the analytic input, not a disguised
moment-comparison conclusion. -/
def FullConnectedProfileLimit (K : ℕ → ℕ) (r : ℕ)
    (P : (Fin r → ℝ) → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b →
    UniformAssembly.UniformlyCloseOn atTop (tracePowerWindow K r a b)
      (fun N n => Cumulants.traceConnectedSum N (K N) n Finset.univ)
      (fun N n => P (normalizedPowers N (K N) n))

/-- A common continuous full-cumulant profile for each cardinality up to `s`
implies the original comparison of actual Gaussian mixed trace moments. -/
theorem wishartComparisonUniform_of_common_profiles {K : ℕ → ℕ}
    (hK : sublinearFactors K) (s : ℕ) {ε M : ℝ} (hε : 0 < ε) (hM : ε < M)
    (P : ∀ r : ℕ, (Fin r → ℝ) → ℝ)
    (hcontinuous : ∀ r : ℕ, 0 < r → r ≤ s → ContinuousOn (P r) (positiveTimes r))
    (hlimitK : ∀ r : ℕ, 0 < r → r ≤ s → FullConnectedProfileLimit K r (P r))
    (hlimitOne : ∀ r : ℕ, 0 < r → r ≤ s →
      FullConnectedProfileLimit (fun _ => 1) r (P r)) :
    WishartComparisonUniform K s ε M := by
  have hbox : ε / 2 < M + 1 := by linarith
  have hcont : ∀ r : ℕ, 0 < r → r ≤ s →
      ContinuousOn (P r) (timeBox r (ε / 2) (M + 1)) :=
    fun r hr hrs => (hcontinuous r hr hrs).mono
      (timeBox_subset_positiveTimes (half_pos hε))
  have hKclose := fun r hr hrs => hlimitK r hr hrs ε M hε hM
  have hOneclose : ∀ r : ℕ, 0 < r → r ≤ s →
      UniformAssembly.UniformlyCloseOn atTop (tracePowerWindow K r ε M)
        (fun N n => Cumulants.traceConnectedSum N 1
          (matchedPowers (K N) n) Finset.univ)
        (fun N n => P r (normalizedPowers N 1 (matchedPowers (K N) n))) := by
    intro r hr hrs η hη
    filter_upwards [hlimitOne r hr hrs (ε / 2) (M + 1) (half_pos hε) hbox η hη,
      matchedPowers_eventually_powerWindow hK hε] with N hN hwindow
    intro n hn
    exact hN _ (hwindow n hn)
  have hprofile := fun r hr hrs => profile_matched_uniformlyCloseOn hK hε (hcont r hr hrs)
  have hprofileBound : ∀ r : ℕ, 0 < r → r ≤ s →
      UniformAssembly.EventuallyBoundedOn atTop (tracePowerWindow K r ε M)
        (fun N n => P r (normalizedPowers N (K N) n)) := by
    intro r hr hrs
    apply profile_eventuallyBoundedOn
    exact (hcontinuous r hr hrs).mono (timeBox_subset_positiveTimes hε)
  apply wishartComparisonUniform_of_fullConnectedSums K s ε M
  · intro r hr hrs
    exact ((hKclose r hr hrs).trans (hprofile r hr hrs)).trans (hOneclose r hr hrs).symm
  · intro r hr hrs
    exact (hKclose r hr hrs).eventuallyBoundedOn (hprofileBound r hr hrs)
  · intro r hr hrs
    exact ((hOneclose r hr hrs).trans (hprofile r hr hrs).symm).eventuallyBoundedOn
      (hprofileBound r hr hrs)

/-- The literal finite supremum tends to zero under the same explicit profile
convergence hypotheses. -/
theorem supremum_tendsto_zero_of_common_profiles {K : ℕ → ℕ}
    (hK : sublinearFactors K) (s : ℕ) {ε M : ℝ} (hε : 0 < ε) (hM : ε < M)
    (P : ∀ r : ℕ, (Fin r → ℝ) → ℝ)
    (hcontinuous : ∀ r : ℕ, 0 < r → r ≤ s → ContinuousOn (P r) (positiveTimes r))
    (hlimitK : ∀ r : ℕ, 0 < r → r ≤ s → FullConnectedProfileLimit K r (P r))
    (hlimitOne : ∀ r : ℕ, 0 < r → r ≤ s →
      FullConnectedProfileLimit (fun _ => 1) r (P r)) :
    Tendsto (fun N : ℕ => uniformErrorSup (s := s) N (K N) ε M) atTop (𝓝 0) := by
  exact (wishartComparisonUniform_iff_supremum_of_sublinear hK s ε M).mp
    (wishartComparisonUniform_of_common_profiles hK s hε hM P hcontinuous hlimitK hlimitOne)

/-- To obtain the full target it suffices to construct common continuous
profiles and prove their actual-cumulant convergence for every sublinear
factor sequence.  Those graph, tail, and exceptional estimates remain inputs. -/
theorem mainTheoremStatement_of_common_profiles
    (P : ∀ r : ℕ, (Fin r → ℝ) → ℝ)
    (hcontinuous : ∀ r : ℕ, 0 < r → ContinuousOn (P r) (positiveTimes r))
    (hlimit : ∀ K : ℕ → ℕ, sublinearFactors K →
      ∀ r : ℕ, 0 < r → FullConnectedProfileLimit K r (P r)) :
    MainTheoremStatement := by
  intro K hK s _ ε M hε hM
  exact wishartComparisonUniform_of_common_profiles hK s hε hM P
    (fun r hr _ => hcontinuous r hr)
    (fun r hr _ => hlimit K hK r hr)
    (fun r hr _ => hlimit (fun _ => 1) sublinearFactors_one r hr)

theorem mainSupremumStatement_of_common_profiles
    (P : ∀ r : ℕ, (Fin r → ℝ) → ℝ)
    (hcontinuous : ∀ r : ℕ, 0 < r → ContinuousOn (P r) (positiveTimes r))
    (hlimit : ∀ K : ℕ → ℕ, sublinearFactors K →
      ∀ r : ℕ, 0 < r → FullConnectedProfileLimit K r (P r)) :
    MainSupremumStatement :=
  mainTheoremStatement_iff_mainSupremumStatement.mp
    (mainTheoremStatement_of_common_profiles P hcontinuous hlimit)

end ProfileComparison
end
end GinibreProducts
