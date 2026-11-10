import GinibreProducts.Limits.RetainedGraphIntegral
import GinibreProducts.Estimates.NaturalMesh
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Continuous quadrature for graphs with retained marks

Every strip side remains a coordinate. The mark supplies the residual
face length with exponent −1/2, while each edge has exponent −3/2.
-/

set_option autoImplicit false
open scoped BigOperators Topology
open MeasureTheory Filter

namespace GinibreProducts.Estimates
noncomputable section

/-- A continuous ramp which is zero through `η` and one from `2 * η`. -/
def sideCutoff (η t : ℝ) : ℝ := max 0 (min 1 (t / η - 1))

theorem continuous_sideCutoff (η : ℝ) : Continuous (sideCutoff η) :=
  continuous_const.max
    (continuous_const.min ((continuous_id.div_const η).sub continuous_const))

theorem sideCutoff_nonneg (η t : ℝ) : 0 ≤ sideCutoff η t := le_max_left _ _

theorem sideCutoff_le_one (η t : ℝ) : sideCutoff η t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem sideCutoff_eq_zero {η t : ℝ} (hη : 0 < η) (ht : t ≤ η) :
    sideCutoff η t = 0 := by
  have hd : t / η ≤ 1 := (div_le_one hη).mpr ht
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem sideCutoff_eq_one {η t : ℝ} (hη : 0 < η) (ht : 2 * η ≤ t) :
    sideCutoff η t = 1 := by
  have hd : (2 : ℝ) ≤ t / η := (le_div_iff₀ hη).mpr ht
  have ha : 1 ≤ t / η - 1 := by linarith
  unfold sideCutoff
  rw [min_eq_left ha, max_eq_right zero_le_one]

theorem lt_of_sideCutoff_ne_zero {η t : ℝ} (hη : 0 < η)
    (ht : sideCutoff η t ≠ 0) : η < t := by
  by_contra h
  exact ht (sideCutoff_eq_zero hη (le_of_not_gt h))

/-- A compact window of all face perimeters. -/
abbrev PerimeterWindow (Face : Type*) [Fintype Face] (ε M : ℝ) :=
  ↥(Set.Icc (fun _ : Face => ε) (fun _ => M))

end
end GinibreProducts.Estimates

namespace GinibreProducts.Limits.RetainedGraphIntegral

noncomputable section

open Ribbon Ribbon.ActualMapClass Estimates

variable {E s V : ℕ} (A : RetainedMarkedMap E s V)

local instance cutoffSideFintype : Fintype A.map.Side := Fintype.ofFinite _
local instance cutoffEdgeFintype : Fintype A.map.Edge := Fintype.ofFinite _
local instance cutoffSideDecidableEq : DecidableEq A.map.Side := Classical.decEq _
local instance cutoffEdgeDecidableEq : DecidableEq A.map.Edge := Classical.decEq _

/-- A product of ramps at all side lengths and all marked residual lengths. -/
def cutoffGate (η : ℝ) (x : Fin s → ℝ) (y : A.map.Side → ℝ) : ℝ :=
  (∏ σ, sideCutoff η (y σ)) * ∏ r, sideCutoff η (cornerLength A x y r)

theorem cutoffGate_nonneg (η : ℝ) (x : Fin s → ℝ) (y : A.map.Side → ℝ) :
    0 ≤ cutoffGate A η x y :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => sideCutoff_nonneg _ _)
    (Finset.prod_nonneg fun _ _ => sideCutoff_nonneg _ _)

theorem cutoffGate_le_one (η : ℝ) (x : Fin s → ℝ) (y : A.map.Side → ℝ) :
    cutoffGate A η x y ≤ 1 := by
  unfold cutoffGate
  exact mul_le_one₀ (Finset.prod_le_one (fun _ _ => sideCutoff_nonneg _ _)
      (fun _ _ => sideCutoff_le_one _ _))
    (Finset.prod_nonneg (fun _ _ => sideCutoff_nonneg _ _))
    (Finset.prod_le_one (fun _ _ => sideCutoff_nonneg _ _)
      (fun _ _ => sideCutoff_le_one _ _))

theorem cutoffGate_eq_one {η : ℝ} (hη : 0 < η) {x : Fin s → ℝ}
    {y : A.map.Side → ℝ} (hy : ∀ σ, 2 * η ≤ y σ)
    (hq : ∀ r, 2 * η ≤ cornerLength A x y r) :
    cutoffGate A η x y = 1 := by
  simp only [cutoffGate, sideCutoff_eq_one hη (hy _), sideCutoff_eq_one hη (hq _),
    Finset.prod_const_one, one_mul]

theorem cutoffGate_lengths {η : ℝ} (hη : 0 < η) {x : Fin s → ℝ}
    {y : A.map.Side → ℝ} (h : cutoffGate A η x y ≠ 0) :
    (∀ σ, η < y σ) ∧ ∀ r, η < cornerLength A x y r := by
  obtain ⟨hy, hq⟩ := mul_ne_zero_iff.mp h
  exact ⟨fun σ => lt_of_sideCutoff_ne_zero hη
      ((Finset.prod_ne_zero_iff.mp hy) σ (Finset.mem_univ _)),
    fun r => lt_of_sideCutoff_ne_zero hη
      ((Finset.prod_ne_zero_iff.mp hq) r (Finset.mem_univ _))⟩

/-- The graph density after adding the same regularizer to the marks and edges. -/
def shiftedDensity (τ : ℝ) (x : Fin s → ℝ) (y : A.map.Side → ℝ) : ℝ :=
  (∏ r, (cornerLength A x y r + τ) ^ (-1 / 2 : ℝ)) *
    ∏ e, (edgeLength A y e + τ) ^ (-3 / 2 : ℝ)

/-- Globally continuous extension of the gated shifted density. -/
def gatedKernel (η τ : ℝ) (x : Fin s → ℝ) (y : A.map.Side → ℝ) : ℝ :=
  cutoffGate A η x y *
    ((∏ r, (max η (cornerLength A x y r) + max 0 τ) ^ (-1 / 2 : ℝ)) *
      ∏ e, (max η (edgeLength A y e) + max 0 τ) ^ (-3 / 2 : ℝ))

private theorem sideEdge_surjective : Function.Surjective A.map.sideEdge := by
  intro e
  refine Quotient.inductionOn e ?_
  intro f
  exact ⟨Quotient.mk A.map.sideSetoid f, rfl⟩

theorem gatedKernel_eq_cutoffGate_mul_shiftedDensity {η τ : ℝ}
    (hη : 0 < η) (hτ : 0 ≤ τ) (x : Fin s → ℝ) (y : A.map.Side → ℝ) :
    gatedKernel A η τ x y = cutoffGate A η x y * shiftedDensity A τ x y := by
  by_cases h : cutoffGate A η x y = 0
  · simp [gatedKernel, h]
  obtain ⟨hy, hq⟩ := cutoffGate_lengths A hη h
  have he (e : A.map.Edge) : η ≤ edgeLength A y e := by
    obtain ⟨σ, hσ⟩ := sideEdge_surjective A e
    have hmem : σ ∈ Finset.univ.filter (fun a => A.map.sideEdge a = e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩
    have hle : y σ ≤ edgeLength A y e :=
      Finset.single_le_sum (f := y) (fun a _ => (hη.trans (hy a)).le) hmem
    exact (hy σ).le.trans hle
  simp only [gatedKernel, shiftedDensity, max_eq_right hτ,
    max_eq_right (hq _).le, max_eq_right (he _)]

theorem gatedKernel_faceLength_le {η τ : ℝ} (hη : 0 < η) {x : Fin s → ℝ}
    {y : A.map.Side → ℝ} (h : gatedKernel A η τ x y ≠ 0) :
    ∀ r, faceLength A y r ≤ x r := by
  have hgate := (mul_ne_zero_iff.mp h).1
  intro r
  have hr := (cutoffGate_lengths A hη hgate).2 r
  exact (sub_pos.mp (hη.trans hr)).le

theorem gatedKernel_zero_eq_cutoffGate_mul_integrand {η : ℝ} (hη : 0 < η)
    (x : Fin s → ℝ) (y : A.map.Side → ℝ) :
    gatedKernel A η 0 x y = cutoffGate A η x y * integrand A x y := by
  rw [gatedKernel_eq_cutoffGate_mul_shiftedDensity A hη le_rfl]
  by_cases h : cutoffGate A η x y = 0
  · simp [h]
  obtain ⟨hy, hq⟩ := cutoffGate_lengths A hη h
  have hdom : y ∈ domain A x := ⟨fun σ => (hη.trans (hy σ)).le,
    fun r => sub_pos.mp (hη.trans (hq r))⟩
  simp [shiftedDensity, integrand, hdom, density]

theorem gatedKernel_support_box {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    {x : Fin s → ℝ} (hx : ∀ r, x r ≤ M) (τ : ℝ) :
    Function.support (gatedKernel A η τ x) ⊆
      Set.Icc (0 : A.map.Side → ℝ) (fun _ => 2 * M + 1) := by
  intro y h
  have hne : gatedKernel A η τ x y ≠ 0 := h
  have hg := (mul_ne_zero_iff.mp hne).1
  have hy := (cutoffGate_lengths A hη hg).1
  refine ⟨fun σ => (hη.trans (hy σ)).le, fun σ => ?_⟩
  have hmem : σ ∈ Finset.univ.filter (fun a => sideFace A a = sideFace A σ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hl : y σ ≤ faceLength A y (sideFace A σ) :=
    Finset.single_le_sum (f := y) (fun a _ => (hη.trans (hy a)).le) hmem
  exact hl.trans ((gatedKernel_faceLength_le A hη hne _).trans
    ((hx _).trans (by dsimp; linarith)))

private theorem continuous_cornerLength_joint (r : Fin s) :
    Continuous (fun p : (Fin s → ℝ) × (A.map.Side → ℝ) => cornerLength A p.1 p.2 r) :=
  ((continuous_apply r).comp continuous_fst).sub
    ((continuous_faceLength A r).comp continuous_snd)

private theorem continuous_edgeLength (e : A.map.Edge) :
    Continuous (fun y : A.map.Side → ℝ => edgeLength A y e) := by
  unfold edgeLength
  fun_prop

theorem continuous_gatedKernel {η : ℝ} (hη : 0 < η) :
    Continuous (fun p : ℝ × ((Fin s → ℝ) × (A.map.Side → ℝ)) =>
      gatedKernel A η p.1 p.2.1 p.2.2) := by
  have hq (r : Fin s) : Continuous
      (fun p : ℝ × ((Fin s → ℝ) × (A.map.Side → ℝ)) =>
        cornerLength A p.2.1 p.2.2 r) :=
    (continuous_cornerLength_joint A r).comp continuous_snd
  have he (e : A.map.Edge) : Continuous
      (fun p : ℝ × ((Fin s → ℝ) × (A.map.Side → ℝ)) =>
        edgeLength A p.2.2 e) :=
    (continuous_edgeLength A e).comp (continuous_snd.comp continuous_snd)
  have hτ : Continuous
      (fun p : ℝ × ((Fin s → ℝ) × (A.map.Side → ℝ)) => max 0 p.1) :=
    continuous_const.max continuous_fst
  unfold gatedKernel cutoffGate
  refine (Continuous.mul ?_ ?_)
  · exact (continuous_finsetProd _ fun σ _ => (continuous_sideCutoff η).comp
      ((continuous_apply σ).comp (continuous_snd.comp continuous_snd))).mul
      (continuous_finsetProd _ fun r _ => (continuous_sideCutoff η).comp (hq r))
  · apply Continuous.mul <;> apply continuous_finsetProd
    · intro r _
      exact ((continuous_const.max (hq r)).add hτ).rpow_const fun p =>
        Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg
          (hη.trans_le (le_max_left _ _)) (le_max_left _ _)))
    · intro e _
      exact ((continuous_const.max (he e)).add hτ).rpow_const fun p =>
        Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg
          (hη.trans_le (le_max_left _ _)) (le_max_left _ _)))

/-- The cutoff integral before multiplication by the manuscript's constant. -/
def cutoffIntegral (η L : ℝ) (x : Fin s → ℝ) : ℝ :=
  ∫ y in Set.Icc (0 : A.map.Side → ℝ) (fun _ => L), gatedKernel A η 0 x y

theorem continuous_cutoffIntegral {η : ℝ} (hη : 0 < η) (L : ℝ) :
    Continuous (cutoffIntegral A η L) := by
  have h : Continuous (Function.uncurry
      (fun (x : Fin s → ℝ) (y : A.map.Side → ℝ) => gatedKernel A η 0 x y)) :=
    (continuous_gatedKernel A hη).comp
    ((continuous_const (y := (0 : ℝ))).prodMk
      (continuous_id : Continuous (fun p : (Fin s → ℝ) × (A.map.Side → ℝ) => p)))
  exact continuous_parametric_integral_of_continuous h isCompact_Icc

/-- The fixed-box quadrature in the actual side coordinates. -/
def physicalCutoffQuadrature (η ε M L a : ℝ)
    (x : PerimeterWindow (Fin s) ε M) : ℝ :=
  (naturalMeshRatio a) ^ Fintype.card A.map.Side *
    integerLatticeQuadrature (Set.Icc (0 : A.map.Side → ℝ) (fun _ => L))
      (fun (q : PerimeterWindow (Fin s) ε M) y =>
        gatedKernel A η (naturalMeshRegularizer a) q (naturalMeshRatio a • y))
      (naturalMeshIndex a) x

theorem physicalCutoffQuadrature_limit {η : ℝ} (hη : 0 < η) (ε M L : ℝ) :
    TendstoUniformly (physicalCutoffQuadrature A η ε M L)
      (fun x : PerimeterWindow (Fin s) ε M => cutoffIntegral A η L x) atTop := by
  let F : (PerimeterWindow (Fin s) ε M × (ℝ × ℝ)) → (A.map.Side → ℝ) → ℝ :=
    fun q y => q.2.1 ^ Fintype.card A.map.Side * gatedKernel A η q.2.2 q.1 (q.2.1 • y)
  have hmap : Continuous
      (fun p : (PerimeterWindow (Fin s) ε M × (ℝ × ℝ)) × (A.map.Side → ℝ) =>
        (p.1.2.2, ((p.1.1 : Fin s → ℝ), p.1.2.1 • p.2))) := by
    fun_prop
  have hscale : Continuous
      (fun p : (PerimeterWindow (Fin s) ε M × (ℝ × ℝ)) × (A.map.Side → ℝ) =>
        p.1.2.1 ^ Fintype.card A.map.Side) := by
    fun_prop
  have hF : Continuous (Function.uncurry F) :=
    hscale.mul ((continuous_gatedKernel A hη).comp hmap)
  have hBox : IsCompact (Set.Icc (0 : A.map.Side → ℝ) (fun _ => L)) := isCompact_Icc
  have hFrontier : volume (frontier (Set.Icc (0 : A.map.Side → ℝ) (fun _ => L))) = 0 :=
    (convex_Icc (𝕜 := ℝ) (0 : A.map.Side → ℝ) (fun _ => L)).addHaar_frontier volume
  have hQ := tendstoUniformly_naturalMeshQuadrature_physical hBox hFrontier F hF
    atTop (fun a : ℝ => a) tendsto_id
  convert hQ using 1
  · funext a x
    simp only [physicalCutoffQuadrature, integerLatticeQuadrature, F, tsum_mul_left, mul_div_assoc]
  · funext x
    simp only [F, one_pow, one_mul, one_smul, cutoffIntegral]

end
end GinibreProducts.Limits.RetainedGraphIntegral
