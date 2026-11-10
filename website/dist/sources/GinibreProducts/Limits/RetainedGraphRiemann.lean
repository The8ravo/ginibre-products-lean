import GinibreProducts.Limits.RetainedGraphCutoff
import GinibreProducts.Limits.RetainedGraphCoordinates
import GinibreProducts.Limits.MarkedCornerLatticeBound
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Marked-corner Riemann sums in the actual strip-side coordinates
-/

set_option autoImplicit false
open scoped BigOperators Topology
open MeasureTheory Filter

namespace GinibreProducts.Limits.RetainedGraphIntegral

noncomputable section

open Ribbon Ribbon.ActualMapClass Estimates

/-! The edge envelope is independent of the order of its two sides. -/

theorem markedCornerEdgeWeight_sideOrder {Face Edge : Type*} [DecidableEq Edge]
    {d n : Face → ℕ} (S T : Edge × Bool ≃ FreeSide d)
    (hT : ∀ p, (S.symm (T p)).1 = p.1)
    (J : Finset Edge) (m : LiteralSideCounts d n) (e : Edge) :
    markedCornerEdgeWeight T J m e = markedCornerEdgeWeight S J m e := by
  let b := fun i => (S.symm (T (e, i))).2
  have hside (i : Bool) : T (e, i) = S (e, b i) := by
    apply S.symm.injective
    rw [Equiv.symm_apply_apply]
    exact Prod.ext (hT (e, i)) rfl
  have hne : b false ≠ b true := by
    intro he
    have hp := T.injective ((hside false).trans (by rw [he, ← hside true]))
    exact Bool.false_ne_true (congrArg (fun p : Edge × Bool => p.2) hp)
  unfold markedCornerEdgeWeight
  rw [hside false, hside true]
  cases h0 : b false <;> cases h1 : b true
  · exact (hne (h0.trans h1.symm)).elim
  · rfl
  · simp only [mul_comm, add_comm]
  · exact (hne (h0.trans h1.symm)).elim

variable {E s V : ℕ} (A : RetainedMarkedMap E s V)

local instance riemannSideFintype : Fintype A.map.Side := Fintype.ofFinite _
local instance riemannEdgeFintype : Fintype A.map.Edge := Fintype.ofFinite _
local instance riemannEdgeDecidableEq : DecidableEq A.map.Edge := Classical.decEq _

/-- The weight at a side array, including the residual at each face mark. -/
def markedGraphWeight (n : Fin s → ℕ) (m : AdmissibleCounts A n) : ℝ :=
  (∏ r, ((countAtCorner A n (fun σ => (m.val σ).val) r : ℝ) + 1) ^ (-1 / 2 : ℝ)) *
    ∏ e, ((countOnEdge A (fun σ => (m.val σ).val) e : ℝ) + 1) ^ (-3 / 2 : ℝ)

theorem markedGraphWeight_nonneg (n : Fin s → ℕ) (m : AdmissibleCounts A n) :
    0 ≤ markedGraphWeight A n m := by
  unfold markedGraphWeight
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)
    (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)

def markedGraphSum (n : Fin s → ℕ) : ℝ :=
  ∑ m : AdmissibleCounts A n, markedGraphWeight A n m

def normalizedMarkedGraphSum (a : ℝ) (n : Fin s → ℕ) : ℝ :=
  a ^ (-((E : ℝ) - s) / 2) * markedGraphSum A n

theorem rawIntegral_eq (x : Fin s → ℝ) :
    (∫ y, integrand A x y) = (4 * Real.pi) ^ s * integral A x := by
  have hpi : 0 < 4 * Real.pi := by positivity
  rw [integral, Real.rpow_neg hpi.le, Real.rpow_natCast, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hpi.ne'), one_mul]

/-- A finite sum with the physical coordinates m/a and regularizer 1/a. -/
def normalizedCutoffSum (η a : ℝ) (n : Fin s → ℕ) : ℝ :=
  a ^ (-(Fintype.card A.map.Side : ℝ)) *
    ∑ m : AdmissibleCounts A n,
      gatedKernel A η (1 / a) (fun r => (n r : ℝ) / a) (sideCountCoord A a n m)

private theorem rpow_div_nat_add_one (a : ℝ) (ha : 0 < a) (k : ℕ) (t : ℝ) :
    ((k : ℝ) / a + 1 / a) ^ t = a ^ (-t) * ((k : ℝ) + 1) ^ t := by
  rw [← add_div, Real.div_rpow (by positivity) ha.le, Real.rpow_neg ha.le]
  rw [div_eq_mul_inv, mul_comm]

theorem shiftedDensity_sideCountCoord (n : Fin s → ℕ) {a : ℝ} (ha : 0 < a)
    (m : AdmissibleCounts A n) :
    shiftedDensity A (1 / a) (fun r => (n r : ℝ) / a) (sideCountCoord A a n m) =
      a ^ ((s : ℝ) / 2 + 3 * (E : ℝ) / 2) * markedGraphWeight A n m := by
  have he (e : A.map.Edge) :
      edgeLength A (sideCountCoord A a n m) e =
        (countOnEdge A (fun σ => (m.val σ).val) e : ℝ) / a :=
    edgeLength_countCoord A a (fun σ => (m.val σ).val) e
  simp only [shiftedDensity, cornerLength_sideCountCoord, he,
    rpow_div_nat_add_one a ha, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, edge_card, markedGraphWeight]
  have hscale :
      (a ^ (-(-1 / 2) : ℝ)) ^ s * (a ^ (-(-3 / 2) : ℝ)) ^ E =
        a ^ ((s : ℝ) / 2 + 3 * (E : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le, ← Real.rpow_add ha]
    congr 1
    ring
  rw [← hscale]
  ring

theorem normalizedCutoffSum_eq_weighted {η a : ℝ}
    (hη : 0 < η) (ha : 0 < a) (n : Fin s → ℕ) :
    normalizedCutoffSum A η a n =
      a ^ (-((E : ℝ) - s) / 2) *
        ∑ m : AdmissibleCounts A n,
          cutoffGate A η (fun r => (n r : ℝ) / a) (sideCountCoord A a n m) *
            markedGraphWeight A n m := by
  have hscale : a ^ (-(Fintype.card A.map.Side : ℝ)) *
      a ^ ((s : ℝ) / 2 + 3 * (E : ℝ) / 2) =
      a ^ (-((E : ℝ) - s) / 2) := by
    rw [← Real.rpow_add ha, side_card]
    congr 1
    push_cast
    ring
  unfold normalizedCutoffSum
  simp_rw [gatedKernel_eq_cutoffGate_mul_shiftedDensity A hη (one_div_pos.mpr ha).le,
    shiftedDensity_sideCountCoord A n ha]
  rw [← hscale, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- Arrays omitted by a sharp cutoff in at least one side or marked corner. -/
def onBoundary (n : Fin s → ℕ) (B : ℕ) (m : AdmissibleCounts A n) : Prop :=
  (∃ σ, (m.val σ).val ≤ B) ∨
    ∃ r, countAtCorner A n (fun σ => (m.val σ).val) r ≤ B

def normalizedBoundarySum (a : ℝ) (n : Fin s → ℕ) (B : ℕ) : ℝ := by
  classical
  exact a ^ (-((E : ℝ) - s) / 2) *
    ∑ m : AdmissibleCounts A n, if onBoundary A n B m then markedGraphWeight A n m else 0

theorem markedGraphWeight_eq_lattice (n : Fin s → ℕ) (m : AdmissibleCounts A n) :
    markedGraphWeight A n m =
      markedCornerGraphTerm (sideDimensions A) (retainedIncidence A) ∅ n
        (literalCoordinates A n m) := by
  classical
  unfold markedGraphWeight markedCornerGraphTerm
  congr 1
  · simp only [markedCornerLatticeWeight, literalCoordinates_corner]
  · apply Finset.prod_congr rfl
    intro e _
    simp only [markedCornerEdgeWeight, Finset.notMem_empty, if_false,
      markedCornerFreeCount, literalCoordinates_side,
      countOnEdge_eq_sum_coordinates, sideWeight]

theorem markedGraphSum_eq_lattice (n : Fin s → ℕ) :
    markedGraphSum A n =
      markedCornerGraphSum (sideDimensions A) (retainedIncidence A) ∅ n := by
  unfold markedGraphSum markedCornerGraphSum
  simp_rw [markedGraphWeight_eq_lattice A n]
  exact (literalCoordinates A n).sum_comp _

theorem onBoundary_iff_literal (n : Fin s → ℕ) (B : ℕ) (m : AdmissibleCounts A n) :
    onBoundary A n B m ↔ ∃ σ : FaceSide (sideDimensions A),
      (literalCoordinates A n m).val σ ≤ B := by
  have hside (r : Fin s) (i : Fin (sideDimensions A r)) :
      (literalCoordinates A n m).val ⟨r, some i⟩ =
        (m.val ((sideCoordinates A).symm ⟨r, i⟩)).val :=
    literalCoordinates_side A n m ⟨r, i⟩
  rw [onBoundary, (sideCoordinates A).exists_congr_left]
  simp only [Sigma.exists, Option.exists, literalCoordinates_corner, hside, exists_or]
  exact or_comm

set_option maxHeartbeats 1000000 in
theorem normalizedBoundarySum_eq_lattice (a : ℝ) (n : Fin s → ℕ) (B : ℕ) :
    normalizedBoundarySum A a n B = a ^ (-((E : ℝ) - s) / 2) *
      markedCornerBoundarySum (sideDimensions A) (retainedIncidence A) n B := by
  classical
  unfold normalizedBoundarySum markedCornerBoundarySum
  simp_rw [markedGraphWeight_eq_lattice A n, onBoundary_iff_literal A n B]
  congr 1
  exact (literalCoordinates A n).sum_comp (fun m : LiteralSideCounts (sideDimensions A) n =>
    if ∃ σ, m.val σ ≤ B then markedCornerGraphTerm (sideDimensions A) (retainedIncidence A) ∅ n m else 0)

/-- The sharp compact boundary bound in the actual diagram coordinates. -/
theorem normalizedBoundarySum_compact_bound {ε M : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a η : ℝ} (n : Fin s → ℕ), 1 ≤ a → 0 ≤ η → 2 * η ≤ ε →
      (∀ f, ε ≤ (n f : ℝ) / a) → (∀ f, (n f : ℝ) / a ≤ M) →
      normalizedBoundarySum A a n ⌊(η * a)⌋₊ ≤ C * (η + a⁻¹) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, hb⟩ :=
    markedCornerBoundarySum_compact_bound (sideDimensions A) (retainedIncidence A) (M := M) hε
  refine ⟨C, hC, fun n ha hη hηε hlo hhi => ?_⟩
  rw [normalizedBoundarySum_eq_lattice]
  simpa only [edge_card A, Fintype.card_fin, neg_div] using hb n ha hη hηε hlo hhi

theorem abs_normalizedMarkedGraphSum_sub_cutoff_le_boundary {η a : ℝ}
    (hη : 0 < η) (ha : 0 < a) (n : Fin s → ℕ) :
    |normalizedMarkedGraphSum A a n - normalizedCutoffSum A η a n| ≤
      normalizedBoundarySum A a n ⌊(2 * η * a)⌋₊ := by
  classical
  rw [normalizedCutoffSum_eq_weighted A hη ha]
  let x : Fin s → ℝ := fun r => (n r : ℝ) / a
  let g : AdmissibleCounts A n → ℝ :=
    fun m => cutoffGate A η x (sideCountCoord A a n m)
  let W : AdmissibleCounts A n → ℝ := markedGraphWeight A n
  have hg0 (m : AdmissibleCounts A n) : 0 ≤ g m :=
    cutoffGate_nonneg A η x (sideCountCoord A a n m)
  have hg1 (m : AdmissibleCounts A n) : g m ≤ 1 :=
    cutoffGate_le_one A η x (sideCountCoord A a n m)
  have hw (m : AdmissibleCounts A n) : 0 ≤ W m := markedGraphWeight_nonneg A n m
  have hfac : 0 ≤ a ^ (-((E : ℝ) - s) / 2) := Real.rpow_nonneg ha.le _
  change |a ^ (-((E : ℝ) - s) / 2) * (∑ m, W m) -
      a ^ (-((E : ℝ) - s) / 2) * (∑ m, g m * W m)| ≤
    a ^ (-((E : ℝ) - s) / 2) *
      ∑ m, if onBoundary A n ⌊(2 * η * a)⌋₊ m then W m else 0
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_of_nonneg
    (mul_nonneg hfac (Finset.sum_nonneg fun m _ =>
      sub_nonneg.mpr (mul_le_of_le_one_left (hw m) (hg1 m))))]
  apply mul_le_mul_of_nonneg_left _ hfac
  apply Finset.sum_le_sum
  intro m _
  by_cases hb : onBoundary A n ⌊(2 * η * a)⌋₊ m
  · rw [if_pos hb]
    exact sub_le_self _ (mul_nonneg (hg0 m) (hw m))
  rw [if_neg hb]
  have hbig : ∀ k : ℕ, ¬ k ≤ ⌊(2 * η * a)⌋₊ → 2 * η ≤ (k : ℝ) / a := by
    intro k hk
    apply (le_div_iff₀ ha).mpr
    exact (lt_of_not_ge (fun h => hk (Nat.le_floor h))).le
  have hy (σ : A.map.Side) : 2 * η ≤ sideCountCoord A a n m σ :=
    hbig _ (fun h => hb (Or.inl ⟨σ, h⟩))
  have hq (r : Fin s) :
      2 * η ≤ cornerLength A x (sideCountCoord A a n m) r := by
    change 2 * η ≤ cornerLength A (fun i => (n i : ℝ) / a) (sideCountCoord A a n m) r
    rw [cornerLength_sideCountCoord]
    exact hbig _ (fun h => hb (Or.inr ⟨r, h⟩))
  have : g m = 1 := cutoffGate_eq_one A hη hy hq
  simp [this]

/-- The uniform Riemann limit with a fixed cutoff. -/
theorem normalizedCutoffSum_limit {η : ℝ} (hη : 0 < η) (ε M : ℝ) (hM : 0 ≤ M) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ a : ℝ in atTop, ∀ n : Fin s → ℕ,
      (∀ r, ε ≤ (n r : ℝ) / a ∧ (n r : ℝ) / a ≤ M) →
      |normalizedCutoffSum A η a n -
        cutoffIntegral A η (2 * M + 1) (fun r => (n r : ℝ) / a)| < δ := by
  intro δ hδ
  have hQ := Metric.tendstoUniformly_iff.mp
    (physicalCutoffQuadrature_limit A hη ε M (2 * M + 1)) δ hδ
  filter_upwards [hQ, eventually_ge_atTop (2 : ℝ)] with a hQa ha
  intro n hn
  let x : PerimeterWindow (Fin s) ε M := ⟨fun r => (n r : ℝ) / a,
    ⟨fun r => (hn r).1, fun r => (hn r).2⟩⟩
  have hid : normalizedCutoffSum A η a n = physicalCutoffQuadrature A η ε M (2 * M + 1) a x := by
    have h := normalized_sum_eq_integerLatticeQuadrature A n ha hM
      (fun r => (hn r).2) (gatedKernel A η (1 / a) x)
      (fun _ hy => gatedKernel_faceLength_le A hη hy)
    have hreg : naturalMeshRegularizer a = 1 / a := by
      simp [naturalMeshRegularizer, one_div]
    simp only [normalizedCutoffSum, physicalCutoffQuadrature, integerLatticeQuadrature, hreg]
    exact h
  rw [hid]
  simpa only [Real.dist_eq, abs_sub_comm] using hQa x

private theorem eventually_quarter_cutoff {C η₀ δ : ℝ} (hη₀ : 0 < η₀) (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η ≤ η₀ ∧ C * η ^ (1 / 4 : ℝ) < δ := by
  have hlim : Tendsto (fun η : ℝ => C * η ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).rpow_const_nhds_zero
        (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
  have hpos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have hcap : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ η₀ :=
    nhdsWithin_le_nhds (Iic_mem_nhds hη₀)
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), C * η ^ (1 / 4 : ℝ) < δ :=
    (hlim.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hδ)
  exact hpos.and (hcap.and hsmall)

/-- The cutoff limit and the two boundary estimates imply the
untruncated, moving-perimeter limit. The right side is the integral before its
constant normalization. -/
theorem normalizedMarkedGraphSum_limit_of_boundary (ε M C η₀ : ℝ)
    (hM : 0 ≤ M) (_hC : 0 ≤ C) (hη₀ : 0 < η₀)
    (hDiscrete : ∀ (a η : ℝ) (n : Fin s → ℕ), 2 ≤ a → 0 < η → η ≤ η₀ →
      (∀ r, ε ≤ (n r : ℝ) / a ∧ (n r : ℝ) / a ≤ M) →
      normalizedBoundarySum A a n ⌊(2 * η * a)⌋₊ ≤ C * (η + 1 / a) ^ (1 / 4 : ℝ))
    (hContinuous : ∀ δ : ℝ, 0 < δ → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x : Fin s → ℝ,
      (∀ r, ε ≤ x r ∧ x r ≤ M) →
      |(∫ y, integrand A x y) - cutoffIntegral A η (2 * M + 1) x| < δ) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ a : ℝ in atTop, ∀ n : Fin s → ℕ,
      (∀ r, ε ≤ (n r : ℝ) / a ∧ (n r : ℝ) / a ≤ M) →
      |normalizedMarkedGraphSum A a n -
        ∫ y, integrand A (fun r => (n r : ℝ) / a) y| < δ := by
  intro δ hδ
  have hthird : 0 < δ / 3 := by positivity
  obtain ⟨η, ⟨hη, hcap, hηerr⟩, hCont⟩ :=
    ((eventually_quarter_cutoff (C := C) hη₀ hthird).and (hContinuous _ hthird)).exists
  have hinv : Tendsto (fun a : ℝ => 1 / a) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0))
  have hlim : Tendsto (fun a : ℝ => C * (η + 1 / a) ^ (1 / 4 : ℝ))
      atTop (𝓝 (C * η ^ (1 / 4 : ℝ))) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds.add hinv).rpow_const
        (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))).const_mul C
  have htail := hlim.eventually (Iio_mem_nhds hηerr)
  have hcut := normalizedCutoffSum_limit A hη ε M hM (δ / 3) hthird
  filter_upwards [htail, hcut, eventually_ge_atTop (2 : ℝ)] with a ht hc ha
  intro n hn
  let x : Fin s → ℝ := fun r => (n r : ℝ) / a
  let F := normalizedMarkedGraphSum A a n
  let G := normalizedCutoffSum A η a n
  let H := cutoffIntegral A η (2 * M + 1) x
  let I := ∫ y, integrand A x y
  have hFG : |F - G| < δ / 3 :=
    lt_of_le_of_lt ((abs_normalizedMarkedGraphSum_sub_cutoff_le_boundary A hη
      (by linarith : 0 < a) n).trans (hDiscrete a η n ha hη hcap hn)) ht
  have hGH : |G - H| < δ / 3 := hc n hn
  have hHI : |H - I| < δ / 3 :=
    by simpa only [abs_sub_comm] using hCont x hn
  change |F - I| < δ
  calc
    _ = |(F - G) + (G - H) + (H - I)| := by
      congr 1
      ring
    _ ≤ |F - G| + |G - H| + |H - I| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < _ := by linarith

/-- Uniform cutoff approximation yields continuity on every positive window. -/
theorem continuousOn_integral_window_of_boundary (ε M : ℝ)
    (hContinuous : ∀ δ : ℝ, 0 < δ → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x : Fin s → ℝ,
      (∀ r, ε ≤ x r ∧ x r ≤ M) →
      |(∫ y, integrand A x y) - cutoffIntegral A η (2 * M + 1) x| < δ) :
    ContinuousOn (integral A) (Set.Icc (fun _ : Fin s => ε) (fun _ => M)) := by
  unfold integral
  apply ContinuousOn.const_mul
  apply continuousOn_of_uniform_approx_of_continuousOn
  intro u hu
  obtain ⟨δ, hδ, hδu⟩ := Metric.mem_uniformity_dist.mp hu
  have hpos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  obtain ⟨η, hη, hsmall⟩ := (hpos.and (hContinuous δ hδ)).exists
  refine ⟨cutoffIntegral A η (2 * M + 1),
    (continuous_cutoffIntegral A hη _).continuousOn, ?_⟩
  intro x hx
  apply hδu
  rw [Real.dist_eq, abs_sub_comm]
  simpa only [abs_sub_comm] using hsmall x (fun r => ⟨hx.1 r, hx.2 r⟩)

end
end GinibreProducts.Limits.RetainedGraphIntegral
