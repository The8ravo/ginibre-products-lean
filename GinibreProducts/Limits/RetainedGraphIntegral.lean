import GinibreProducts.Ribbon.ActualMarkedVertexMap
import GinibreProducts.Ribbon.MarkedFaceOrientation
import GinibreProducts.Estimates.GraphIntegral
import GinibreProducts.Estimates.SimplexScaling
import GinibreProducts.Ribbon.Euler

/-!+# The integral on a map with its marked vertices retained

Every actual strip side is an independent Lebesgue coordinate.  The face
containing that side is read from the actual flag map, and the remaining
perimeter is assigned to the restoration at the face's specified corner.
No side or marked vertex is removed from this coordinate system.

This module defines the integral and proves its elementary positivity and
scaling identities.  Integrability and a coefficient limit are not assumed
or asserted here.
-/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace GinibreProducts.Limits.RetainedGraphIntegral
noncomputable section

open Ribbon Ribbon.ActualMapClass

variable {E s V : ℕ} (A : RetainedMarkedMap E s V)

local instance sideFintype : Fintype A.map.Side := Fintype.ofFinite _
local instance edgeFintype : Fintype A.map.Edge := Fintype.ofFinite _
local instance sideDecidableEq : DecidableEq A.map.Side := Classical.decEq _
local instance edgeDecidableEq : DecidableEq A.map.Edge := Classical.decEq _

/-- The face label of a genuine long strip side. -/
def sideFace (σ : A.map.Side) : Fin s :=
  A.map.markedFaceEquiv A.marks A.distinctMarks A.everyFaceMarked (A.map.sideFace σ)

/-- All side lengths on a face, including both sides of an edge when needed. -/
def faceLength (y : A.map.Side → ℝ) (r : Fin s) : ℝ :=
  ∑ σ with sideFace A σ = r, y σ

/-- The sum of the two actual side lengths of one strip. -/
def edgeLength (y : A.map.Side → ℝ) (e : A.map.Edge) : ℝ :=
  ∑ σ with A.map.sideEdge σ = e, y σ

/-- Length restored at the specified corner of face `r`. -/
def cornerLength (x : Fin s → ℝ) (y : A.map.Side → ℝ) (r : Fin s) : ℝ :=
  x r - faceLength A y r

/-- The domain has one nonnegative coordinate for every actual strip side. -/
def domain (x : Fin s → ℝ) : Set (A.map.Side → ℝ) :=
  {y | (∀ σ, 0 ≤ y σ) ∧ ∀ r, faceLength A y r < x r}

/-- The direct marked-corner kernel, without its fixed normalization. -/
def density (x : Fin s → ℝ) (y : A.map.Side → ℝ) : ℝ :=
  (∏ r, (cornerLength A x y r) ^ (-1 / 2 : ℝ)) *
    ∏ e, (edgeLength A y e) ^ (-3 / 2 : ℝ)

/-- The indicator supplies the chosen value zero off the integration domain. -/
def integrand (x : Fin s → ℝ) (y : A.map.Side → ℝ) : ℝ := by
  classical
  exact if y ∈ domain A x then density A x y else 0

/-- The direct graph integral in all `2 E` side coordinates, normalized by
`(4 π)⁻ˢ`.  This definition makes no integrability assertion. -/
def integral (x : Fin s → ℝ) : ℝ :=
  (4 * Real.pi) ^ (-(s : ℝ)) * ∫ y, integrand A x y

/-- There is no omitted side coordinate: the Lebesgue dimension is `2 E`. -/
theorem side_card : Fintype.card A.map.Side = 2 * E := by
  have h := Euler.card_involutionQuotient A.map.r0 A.map.involutive0 A.map.free0
  change Fintype.card (StandardFlags E) = 2 * Nat.card A.map.Side at h
  rw [card_standardFlags, Nat.card_eq_fintype_card] at h
  omega

theorem edge_card : Fintype.card A.map.Edge = E := by
  rw [← Nat.card_eq_fintype_card, A.map.natCard_edge_eq_edgeCount, A.edgeCount_eq]

theorem continuous_faceLength (r : Fin s) :
    Continuous (fun y : A.map.Side → ℝ => faceLength A y r) := by
  unfold faceLength
  fun_prop

theorem measurable_domain (x : Fin s → ℝ) : MeasurableSet (domain A x) := by
  simp only [domain, Set.setOf_and, Set.setOf_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun σ =>
      measurableSet_le measurable_const (measurable_pi_apply σ)
  · exact MeasurableSet.iInter fun r =>
      measurableSet_lt (continuous_faceLength A r).measurable measurable_const

/-- The all-space indicator definition is the displayed set integral. -/
theorem integral_eq_setIntegral (x : Fin s → ℝ) :
    integral A x = (4 * Real.pi) ^ (-(s : ℝ)) *
      ∫ y in domain A x, density A x y := by
  change (4 * Real.pi) ^ (-(s : ℝ)) *
    (∫ y, (domain A x).indicator (density A x) y) = _
  rw [MeasureTheory.integral_indicator (measurable_domain A x)]

theorem faceLength_nonneg {y : A.map.Side → ℝ} (hy : ∀ σ, 0 ≤ y σ)
    (r : Fin s) : 0 ≤ faceLength A y r :=
  Finset.sum_nonneg (fun σ _ => hy σ)

theorem edgeLength_nonneg {y : A.map.Side → ℝ} (hy : ∀ σ, 0 ≤ y σ)
    (e : A.map.Edge) : 0 ≤ edgeLength A y e :=
  Finset.sum_nonneg (fun σ _ => hy σ)

theorem cornerLength_pos {x : Fin s → ℝ} {y : A.map.Side → ℝ}
    (hy : y ∈ domain A x) (r : Fin s) : 0 < cornerLength A x y r :=
  sub_pos.mpr (hy.2 r)

theorem positive_face_totals {x : Fin s → ℝ} {y : A.map.Side → ℝ}
    (hy : y ∈ domain A x) (r : Fin s) : 0 < x r :=
  lt_of_le_of_lt (faceLength_nonneg A hy.1 r) (hy.2 r)

theorem density_nonneg {x : Fin s → ℝ} {y : A.map.Side → ℝ}
    (hy : y ∈ domain A x) : 0 ≤ density A x y := by
  exact mul_nonneg
    (Finset.prod_nonneg fun r _ => Real.rpow_nonneg (cornerLength_pos A hy r).le _)
    (Finset.prod_nonneg fun e _ => Real.rpow_nonneg (edgeLength_nonneg A hy.1 e) _)

theorem integrand_nonneg (x : Fin s → ℝ) (y : A.map.Side → ℝ) :
    0 ≤ integrand A x y := by
  unfold integrand
  split_ifs with hy
  · exact density_nonneg A hy
  · exact le_rfl

theorem integral_nonneg (x : Fin s → ℝ) : 0 ≤ integral A x := by
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (MeasureTheory.integral_nonneg (integrand_nonneg A x))

theorem integral_eq_zero_of_nonpositive_face {x : Fin s → ℝ}
    (r : Fin s) (hr : x r ≤ 0) : integral A x = 0 := by
  have hdom : domain A x = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact (not_lt_of_ge hr) (positive_face_totals A hy r)
  simp [integral, integrand, hdom]

theorem faceLength_scale (c : ℝ) (y : A.map.Side → ℝ) (r : Fin s) :
    faceLength A (fun σ => c * y σ) r = c * faceLength A y r := by
  simp only [faceLength, Finset.mul_sum]

theorem edgeLength_scale (c : ℝ) (y : A.map.Side → ℝ) (e : A.map.Edge) :
    edgeLength A (fun σ => c * y σ) e = c * edgeLength A y e := by
  simp only [edgeLength, Finset.mul_sum]

theorem cornerLength_scale (c : ℝ) (x : Fin s → ℝ) (y : A.map.Side → ℝ)
    (r : Fin s) :
    cornerLength A (fun r => c * x r) (fun σ => c * y σ) r =
      c * cornerLength A x y r := by
  simp only [cornerLength, faceLength_scale, mul_sub]

theorem scale_mem_domain_iff {c : ℝ} (hc : 0 < c) (x : Fin s → ℝ)
    (y : A.map.Side → ℝ) :
    (fun σ => c * y σ) ∈ domain A (fun r => c * x r) ↔ y ∈ domain A x := by
  simp only [domain, Set.mem_setOf_eq, faceLength_scale,
    mul_nonneg_iff_of_pos_left hc, mul_lt_mul_iff_of_pos_left hc]

theorem density_scale {c : ℝ} (hc : 0 < c) (x : Fin s → ℝ)
    {y : A.map.Side → ℝ} (hy : y ∈ domain A x) :
    density A (fun r => c * x r) (fun σ => c * y σ) =
      c ^ (-(s : ℝ) / 2 - 3 * (E : ℝ) / 2) * density A x y := by
  have hcorner (r : Fin s) :
      (cornerLength A (fun r => c * x r) (fun σ => c * y σ) r) ^ (-1 / 2 : ℝ) =
        c ^ (-1 / 2 : ℝ) * (cornerLength A x y r) ^ (-1 / 2 : ℝ) := by
    rw [cornerLength_scale, Real.mul_rpow hc.le (cornerLength_pos A hy r).le]
  have hedge (e : A.map.Edge) :
      (edgeLength A (fun σ => c * y σ) e) ^ (-3 / 2 : ℝ) =
        c ^ (-3 / 2 : ℝ) * (edgeLength A y e) ^ (-3 / 2 : ℝ) := by
    rw [edgeLength_scale, Real.mul_rpow hc.le (edgeLength_nonneg A hy.1 e)]
  simp only [density, hcorner, hedge, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, edge_card]
  have hp : (c ^ (-1 / 2 : ℝ)) ^ s * (c ^ (-3 / 2 : ℝ)) ^ E =
      c ^ (-(s : ℝ) / 2 - 3 * (E : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hc.le, ← Real.rpow_mul hc.le, ← Real.rpow_add hc]
    congr 1
    ring
  calc
    _ = ((c ^ (-1 / 2 : ℝ)) ^ s * (c ^ (-3 / 2 : ℝ)) ^ E) *
        ((∏ r : Fin s, cornerLength A x y r ^ (-1 / 2 : ℝ)) *
          ∏ e : A.map.Edge, edgeLength A y e ^ (-3 / 2 : ℝ)) := by ring
    _ = _ := by rw [hp]

theorem integrand_scale {c : ℝ} (hc : 0 < c) (x : Fin s → ℝ)
    (y : A.map.Side → ℝ) :
    integrand A (fun r => c * x r) (fun σ => c * y σ) =
      c ^ (-(s : ℝ) / 2 - 3 * (E : ℝ) / 2) * integrand A x y := by
  by_cases hy : y ∈ domain A x
  · have hcy := (scale_mem_domain_iff A hc x y).mpr hy
    simp only [integrand, if_pos hy, if_pos hcy]
    exact density_scale A hc x hy
  · have hcy : ¬ (fun σ => c * y σ) ∈ domain A (fun r => c * x r) :=
      fun h => hy ((scale_mem_domain_iff A hc x y).mp h)
    simp only [integrand, if_neg hy, if_neg hcy, mul_zero]

/-- Homogeneity includes the Jacobian of all `2 E` free side coordinates. -/
theorem integral_scale {c : ℝ} (hc : 0 < c) (x : Fin s → ℝ) :
    integral A (fun r => c * x r) =
      c ^ (((E : ℝ) - s) / 2) * integral A x := by
  have hpull (y : A.map.Side → ℝ) :
      integrand A (fun r => c * x r) y =
        c ^ (-(s : ℝ) / 2 - 3 * (E : ℝ) / 2) *
          integrand A x (c⁻¹ • y) := by
    have h := integrand_scale A hc x (c⁻¹ • y)
    simpa only [Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hc.ne', one_mul] using h
  unfold integral
  simp_rw [hpull]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume _ hc.le,
    smul_eq_mul, Module.finrank_pi, side_card]
  have hexp : -(s : ℝ) / 2 - 3 * (E : ℝ) / 2 + (2 * E : ℕ) =
      ((E : ℝ) - s) / 2 := by
    push_cast
    ring
  have hp : c ^ (-(s : ℝ) / 2 - 3 * (E : ℝ) / 2) * c ^ (2 * E) =
      c ^ (((E : ℝ) - s) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hc, hexp]
  calc
    _ = (c ^ (-(s : ℝ) / 2 - 3 * (E : ℝ) / 2) * c ^ (2 * E)) *
        ((4 * Real.pi) ^ (-(s : ℝ)) * ∫ y, integrand A x y) := by ring
    _ = _ := by rw [hp]

end
end GinibreProducts.Limits.RetainedGraphIntegral
