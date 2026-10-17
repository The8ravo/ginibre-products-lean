import GinibreProducts.Main.FullTraceTransfer
import GinibreProducts.Model.MatchedWindow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform transport and bounds for continuous profiles

Compactness bounds continuous profiles on positive coordinate boxes. The
proved uniform floor estimate compares their values at matched powers.
These tools support the actual tree, cycle, and trivalent graph limits.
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

end ProfileComparison
end
end GinibreProducts
