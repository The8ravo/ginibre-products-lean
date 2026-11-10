import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Lattice quadrature at the integer part of a diverging real scale. -/

set_option autoImplicit false
open scoped BigOperators Pointwise Topology
open MeasureTheory Filter Bornology

namespace GinibreProducts.Estimates
noncomputable section

section Quadrature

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
private theorem integerLatticeMass_bounded {s : Set (ι → ℝ)}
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

/-- The bound on lattice mass transfers the kernel's continuity modulus. -/
private theorem equicontinuous_integerLatticeQuadrature {s : Set (ι → ℝ)}
    (hs : IsBounded s) (hsMeas : MeasurableSet s) (hsFrontier : volume (frontier s) = 0)
    (F : P → (ι → ℝ) → ℝ) (hF : Continuous (Function.uncurry F)) :
    Equicontinuous (fun n : ℕ => integerLatticeQuadrature s F (n + 1)) := by
  classical
  letI (n : ℕ) : Fintype (positiveLatticePoints s n) :=
    @Fintype.ofFinite _ (finite_positiveLatticePoints hs n)
  obtain ⟨C, hC, hMass⟩ := integerLatticeMass_bounded hs hsMeas hsFrontier
  apply UniformEquicontinuous.equicontinuous
  refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ?_
  have hb : 0 < ε / (C + 1) := by positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_univ.prod hs.isCompact_closure).uniformContinuousOn_of_continuous hF.continuousOn)
    _ hb
  refine ⟨δ, hδ, fun p q hpq n => ?_⟩
  let L := positiveLatticePoints s n
  let d : ℝ := ((n + 1 : ℕ) : ℝ) ^ Fintype.card ι
  have hd : 0 < d := by dsimp [d]; positivity
  have hz (z : L) : |F p z - F q z| ≤ ε / (C + 1) := by
    have h := hmod (p, z.1) ⟨Set.mem_univ _, subset_closure z.2.1⟩
      (q, z.1) ⟨Set.mem_univ _, subset_closure z.2.1⟩
      (by simpa only [dist_prod_same_right] using hpq)
    exact (by simpa only [Real.dist_eq, Function.uncurry] using h :
      |F p z - F q z| < ε / (C + 1)).le
  have hcard : (Fintype.card L : ℝ) / d ≤ C := by
    simpa only [L, d, ← Nat.card_eq_fintype_card] using hMass (n + 1)
  change |(∑' z : L, F p z) / d - (∑' z : L, F q z) / d| < ε
  rw [tsum_fintype, tsum_fintype, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hd]
  calc
    _ ≤ (∑ z : L, |F p z - F q z|) / d := by gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ _ : L, ε / (C + 1)) / d := by gcongr with z; exact hz z
    _ = ((Fintype.card L : ℝ) / d) * (ε / (C + 1)) := by simp [nsmul_eq_mul]; ring
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_right hcard hb.le
    _ < ε := by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith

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


end Quadrature

def naturalMeshIndex (a : ℝ) : ℕ := Nat.floor a

def naturalMeshRatio (a : ℝ) : ℝ := (naturalMeshIndex a : ℝ) / a

def naturalMeshRegularizer (a : ℝ) : ℝ := a⁻¹

theorem naturalMeshIndex_pos {a : ℝ} (ha : 2 ≤ a) :
    0 < naturalMeshIndex a :=
  Nat.floor_pos.mpr (by linarith)

theorem naturalMeshIndex_lower {a : ℝ} (ha : 2 ≤ a) :
    a / 2 ≤ (naturalMeshIndex a : ℝ) := by
  have hfloor : a < (naturalMeshIndex a : ℝ) + 1 := Nat.lt_floor_add_one a
  linarith

theorem tendsto_naturalMeshRatio_atTop :
    Tendsto naturalMeshRatio atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop

theorem naturalMesh_coordinate {a : ℝ} (ha : 2 ≤ a) (m : ℝ) :
    m / a = naturalMeshRatio a * (m / (naturalMeshIndex a : ℝ)) := by
  have hb : (naturalMeshIndex a : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (naturalMeshIndex_pos ha))
  have ha₀ : a ≠ 0 := by linarith
  unfold naturalMeshRatio
  field_simp [hb, ha₀]

/-- The dilation and regularizer eventually lie in a compact neighborhood of
their limit. Apply uniform quadrature and uniform continuity on that set. -/
theorem tendstoUniformly_naturalMeshQuadrature_physical
    {P J ι : Type*} [MetricSpace P] [CompactSpace P] [Fintype ι]
    {s : Set (ι → ℝ)} (hs : IsCompact s)
    (hsFrontier : volume (frontier s) = 0)
    (F : (P × (ℝ × ℝ)) → (ι → ℝ) → ℝ)
    (hF : Continuous (Function.uncurry F))
    (l : Filter J) (a : J → ℝ) (ha : Tendsto a l atTop) :
    TendstoUniformly
      (fun j p => integerLatticeQuadrature s F (naturalMeshIndex (a j))
        (p, (naturalMeshRatio (a j), naturalMeshRegularizer (a j))))
      (fun p => ∫ z in s, F (p, (1, 0)) z) l := by
  let c₀ : ℝ × ℝ := (1, 0)
  let c (j : J) := (naturalMeshRatio (a j), naturalMeshRegularizer (a j))
  have hc : Tendsto c l (𝓝 c₀) :=
    (tendsto_naturalMeshRatio_atTop.comp ha).prodMk_nhds (tendsto_inv_atTop_zero.comp ha)
  let C : Set (P × (ℝ × ℝ)) := Set.univ ×ˢ Metric.closedBall c₀ 1
  have hC : IsCompact C := isCompact_univ.prod (isCompact_closedBall c₀ 1)
  have hQ := tendstoUniformlyOn_integerLatticeQuadrature hC hs.isBounded hs.measurableSet
    hsFrontier F hF
  have hI : Continuous (fun q => ∫ z in s, F q z) :=
    continuous_parametric_integral_of_continuous hF hs
  have hn : Tendsto (fun j => naturalMeshIndex (a j)) l atTop :=
    tendsto_nat_floor_atTop.comp ha
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hC.uniformContinuousOn_of_continuous hI.continuousOn) (ε / 2) (half_pos hε)
  filter_upwards [hn.eventually (Metric.tendstoUniformlyOn_iff.mp hQ (ε / 2) (half_pos hε)),
    hc.eventually (Metric.closedBall_mem_nhds c₀ zero_lt_one),
    Metric.tendsto_nhds.mp hc δ hδ] with j hj hcj hclose
  intro p
  have h₀ : (p, c₀) ∈ C := ⟨Set.mem_univ _, Metric.mem_closedBall_self zero_le_one⟩
  have h₁ : (p, c j) ∈ C := ⟨Set.mem_univ _, hcj⟩
  have hpair : dist (p, c₀) (p, c j) < δ := by
    simpa only [dist_prod_same_left, dist_comm] using hclose
  exact (dist_triangle _ (∫ z in s, F (p, c j) z) _).trans_lt
    (by simpa only [add_halves] using add_lt_add (hmod _ h₀ _ h₁ hpair) (hj _ h₁))

end
end GinibreProducts.Estimates
