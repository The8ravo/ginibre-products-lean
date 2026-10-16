import GinibreProducts.Estimates.WeightedEquicontinuity
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.Order.Bornology

/-!
# Uniform lattice quadrature on a compact parameter space

The integer lattice theorem in mathlib is pointwise in its integrand.  For a
jointly continuous integrand and a compact parameter space, positivity of the
quadrature and boundedness of its total mass upgrade it to uniform convergence.
The mass bound used below is a consequence of the actual lattice counting
theorem, rather than an additional quadrature assumption.
-/

set_option autoImplicit false
open scoped BigOperators Pointwise Topology
open MeasureTheory Filter Bornology

namespace GinibreProducts.Estimates
noncomputable section

variable {ι P : Type*} [Fintype ι] [PseudoMetricSpace P] [CompactSpace P]

/-- The standard integer lattice in the free Euclidean coordinates. -/
def standardIntegerLattice (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))

/-- The lattice sample points, with the positive denominator indexed by `n+1`.
This avoids any special convention at denominator zero in finite sums. -/
abbrev positiveLatticePoints (s : Set (ι → ℝ)) (n : ℕ) :=
  ↥(s ∩ ((n + 1 : ℕ) : ℝ)⁻¹ • standardIntegerLattice ι)

theorem finite_positiveLatticePoints {s : Set (ι → ℝ)} (hs : IsBounded s) (n : ℕ) :
    Finite (positiveLatticePoints s n) := by
  have hn : (((n + 1 : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hfinite : (s ∩ ((n + 1 : ℕ) : ℝ)⁻¹ • standardIntegerLattice ι).Finite := by
    change (s ∩ ((n + 1 : ℕ) : ℝ)⁻¹ •
      (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))).Finite
    rw [← Submodule.coe_pointwise_smul, ZSpan.smul _ (inv_ne_zero hn)]
    exact ZSpan.setFinite_inter _ hs
  exact hfinite.to_subtype

/-- A normalized integer lattice quadrature, using mathlib's `tsum` convention. -/
def integerLatticeQuadrature (s : Set (ι → ℝ)) (F : P → (ι → ℝ) → ℝ)
    (n : ℕ) (p : P) : ℝ :=
  (∑' z : ↥(s ∩ (n : ℝ)⁻¹ • standardIntegerLattice ι), F p z) /
    (n : ℝ) ^ Fintype.card ι

omit [CompactSpace P] in
theorem integerLatticeQuadrature_tendsto {s : Set (ι → ℝ)}
    (hs : IsBounded s) (hsMeas : MeasurableSet s)
    (hsFrontier : volume (frontier s) = 0) (F : P → (ι → ℝ) → ℝ)
    (hF : Continuous (Function.uncurry F)) (p : P) :
    Tendsto (fun n => integerLatticeQuadrature s F n p) atTop
      (𝓝 (∫ z in s, F p z)) := by
  exact tendsto_tsum_div_pow_atTop_integral s (F p)
    (hF.comp (continuous_const.prodMk continuous_id)) hs hsMeas hsFrontier

/-- The normalized number of lattice points is bounded uniformly in the mesh.
This follows from its convergence to the volume of the Jordan set. -/
theorem integerLatticeMass_bounded {s : Set (ι → ℝ)}
    (hs : IsBounded s) (hsMeas : MeasurableSet s)
    (hsFrontier : volume (frontier s) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (Nat.card ↥(s ∩ (n : ℝ)⁻¹ • standardIntegerLattice ι) : ℝ) /
        (n : ℝ) ^ Fintype.card ι ≤ C := by
  let m : ℕ → ℝ := fun n =>
    (Nat.card ↥(s ∩ (n : ℝ)⁻¹ • standardIntegerLattice ι) : ℝ) /
      (n : ℝ) ^ Fintype.card ι
  have hm : Tendsto m atTop (𝓝 (volume.real s)) :=
    tendsto_card_div_pow_atTop_volume s hs hsMeas hsFrontier
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto m hm).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
  exact (hC (Set.mem_range_self n)).trans (le_max_left _ _)

/-- A continuous compact family of integrands has equicontinuous normalized
lattice quadratures.  The only hypotheses on the sampling set are precisely
those of the lattice Riemann theorem. -/
theorem equicontinuous_integerLatticeQuadrature {s : Set (ι → ℝ)}
    (hs : IsBounded s) (hsMeas : MeasurableSet s)
    (hsFrontier : volume (frontier s) = 0) (F : P → (ι → ℝ) → ℝ)
    (hF : Continuous (Function.uncurry F)) :
    Equicontinuous (fun n : ℕ => integerLatticeQuadrature s F (n + 1)) := by
  classical
  letI : CompactSpace ↥(closure s) := isCompact_iff_compactSpace.mp hs.isCompact_closure
  letI : ∀ n : ℕ, Fintype (positiveLatticePoints s n) := fun n =>
    @Fintype.ofFinite _ (finite_positiveLatticePoints hs n)
  let sample : ∀ n : ℕ, positiveLatticePoints s n → ↥(closure s) :=
    fun _ z => ⟨z.1, subset_closure z.2.1⟩
  let w : ∀ n : ℕ, positiveLatticePoints s n → ℝ :=
    fun n _ => (((n + 1 : ℕ) : ℝ) ^ Fintype.card ι)⁻¹
  obtain ⟨C, hC, hMass⟩ := integerLatticeMass_bounded hs hsMeas hsFrontier
  have hw : ∀ (n : ℕ) (z : positiveLatticePoints s n), 0 ≤ w n z := by
    intro n z
    exact inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)
  have hsum : ∀ n : ℕ, (∑ z : positiveLatticePoints s n, w n z) ≤ C := by
    intro n
    simpa only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, div_eq_mul_inv] using hMass (n + 1)
  have hFc : Continuous (fun q : P × ↥(closure s) => F q.1 q.2) :=
    hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hEq := equicontinuous_weightedQuadrature (positiveLatticePoints s) w sample
    (fun (p : P) (z : ↥(closure s)) => F p z) C hC hw hsum hFc
  have hRules : (fun n : ℕ => integerLatticeQuadrature s F (n + 1)) =
      weightedQuadrature (positiveLatticePoints s) w sample
        (fun (p : P) (z : ↥(closure s)) => F p z) := by
    funext n p
    dsimp [integerLatticeQuadrature, weightedQuadrature]
    rw [tsum_fintype, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z hz
    simp only [w, sample, div_eq_mul_inv, mul_comm]
  rw [hRules]
  exact hEq

/-- The true integer-lattice Riemann sums converge uniformly over any compact
metric parameter space when the integrand is jointly continuous. -/
theorem tendstoUniformly_integerLatticeQuadrature {s : Set (ι → ℝ)}
    (hs : IsBounded s) (hsMeas : MeasurableSet s)
    (hsFrontier : volume (frontier s) = 0) (F : P → (ι → ℝ) → ℝ)
    (hF : Continuous (Function.uncurry F)) :
    TendstoUniformly (integerLatticeQuadrature s F)
      (fun p => ∫ z in s, F p z) atTop := by
  have hEq := equicontinuous_integerLatticeQuadrature hs hsMeas hsFrontier F hF
  have hPoint : Tendsto (fun n => integerLatticeQuadrature s F (n + 1)) atTop
      (𝓝 (fun p => ∫ z in s, F p z)) := by
    apply tendsto_pi_nhds.mpr
    intro p
    exact (integerLatticeQuadrature_tendsto hs hsMeas hsFrontier F hF p).comp
      (tendsto_add_atTop_nat 1)
  have hUniform := (hEq.tendsto_uniformFun_iff_pi atTop
    (fun p => ∫ z in s, F p z)).mpr hPoint
  have hUniformAll : Tendsto (UniformFun.ofFun ∘ integerLatticeQuadrature s F)
      atTop (𝓝 (UniformFun.ofFun (fun p => ∫ z in s, F p z))) :=
    (tendsto_add_atTop_iff_nat 1).mp hUniform
  exact UniformFun.tendsto_iff_tendstoUniformly.mp hUniformAll

/-- The subtype formulation makes the same theorem available on a compact
parameter set inside an arbitrary metric parameter space. -/
theorem tendstoUniformlyOn_integerLatticeQuadrature
    {Q : Type*} [PseudoMetricSpace Q] {t : Set Q} (ht : IsCompact t)
    {s : Set (ι → ℝ)} (hs : IsBounded s) (hsMeas : MeasurableSet s)
    (hsFrontier : volume (frontier s) = 0) (F : Q → (ι → ℝ) → ℝ)
    (hF : Continuous (Function.uncurry F)) :
    TendstoUniformlyOn (integerLatticeQuadrature s F)
      (fun p => ∫ z in s, F p z) atTop t := by
  letI : CompactSpace t := isCompact_iff_compactSpace.mp ht
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have hFc : Continuous (Function.uncurry (fun (p : t) z => F p z)) :=
    hF.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact tendstoUniformly_integerLatticeQuadrature hs hsMeas hsFrontier
    (fun (p : t) z => F p z) hFc

end
end GinibreProducts.Estimates
