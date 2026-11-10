import GinibreProducts.Series.BivariateEuler
import GinibreProducts.Series.ResolventLog
import GinibreProducts.Series.ChainCriticalMass
import GinibreProducts.Series.EdgePath
import GinibreProducts.Series.RetainedCornerAbsorption
import GinibreProducts.Ribbon.EndpointCorner

/-! Euler insertions and coefficient sums for the cycle transfer matrix. -/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

open PowerSeries Ribbon.CornerFactors
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R]

theorem edgeTransitionCorner_reverse_left {K : ℕ} (s t : EdgeState K) :
    edgeTransitionCorner (reverseEdgeState s) t =
      fromOutward s.sourceColor.val (!s.2) (!t.2) := by
  unfold edgeTransitionCorner
  rw [EdgeState.targetColor_reverse]
  rcases s with ⟨i, a⟩
  rcases t with ⟨j, b⟩
  cases a <;> cases b <;> rfl

private theorem derivative_bivariateUMap (f : PowerSeries R) :
    derivative (PowerSeries R) (bivariateUMap f) = bivariateUMap (derivative R f) := by
  ext n j
  simp [bivariateUMap, coeff_derivative, coeff_map]

private theorem eulerU_sideFactors (f g : PowerSeries R) :
    X * derivative (PowerSeries R) (bivariateUMap f * bivariateVMap g) =
      bivariateUMap (X * derivative R f) * bivariateVMap g := by
  have hmul (a b : BivariateSeries R) : derivative (PowerSeries R) (a * b) =
      a * derivative (PowerSeries R) b + b * derivative (PowerSeries R) a :=
    derivativeFun_mul a b
  rw [hmul, show derivative (PowerSeries R) (bivariateVMap g) = 0 from derivative_C _,
    derivative_bivariateUMap]
  simp only [mul_zero, zero_add, bivariateUMap_mul]
  rw [show bivariateUMap (X : PowerSeries R) = X by simp [bivariateUMap]]
  ring

local notation "cornerSeries" =>
  fun {K : ℕ} (s t : EdgeState K) =>
    sideFactor K X (fussCatalanSeriesOver R K) (edgeTransitionCorner s t)

theorem edgeTransfer_eulerU_eq (K : ℕ) (s t : EdgeState K) :
    ((X : BivariateSeries R) • matrixCoeffDerivative (edgeTransfer K)) s t =
      if s.targetColor = t.sourceColor then
        bivariateUMap (X * derivative R (cornerSeries s t)) * bivariateVMap (cornerSeries s t)
      else 0 := by
  rw [Matrix.smul_apply, matrixCoeffDerivative_apply, smul_eq_mul]
  by_cases h : s.targetColor = t.sourceColor
  · rw [if_pos h, edgeTransfer_apply_eq_sideFactors K h, eulerU_sideFactors]
  · simp [edgeTransfer_apply, h]

theorem edgeTransfer_eulerV_eq (K : ℕ) (s t : EdgeState K) :
    matrixEulerV (edgeTransfer (R := R) K) s t =
      if s.targetColor = t.sourceColor then
        bivariateUMap (cornerSeries s t) * bivariateVMap (X * derivative R (cornerSeries s t))
      else 0 := by
  rw [matrixEulerV_apply]
  by_cases h : s.targetColor = t.sourceColor
  · rw [if_pos h, edgeTransfer_apply_eq_sideFactors K h]
    simp [bivariateEulerV_mul]
  · simp [edgeTransfer_apply, h]

theorem edgeTransfer_eulerUV_eq (K : ℕ) (s t : EdgeState K) :
    matrixEulerV ((X : BivariateSeries R) • matrixCoeffDerivative (edgeTransfer K)) s t =
      if s.targetColor = t.sourceColor then
        bivariateUMap (X * derivative R (cornerSeries s t)) *
          bivariateVMap (X * derivative R (cornerSeries s t))
      else 0 := by
  rw [matrixEulerV_apply, edgeTransfer_eulerU_eq]
  split_ifs <;> simp only [bivariateEulerV_mul, bivariateEulerV_uMap,
    bivariateEulerV_vMap, zero_mul, zero_add, map_zero]

/-- The directed steps on the two sides of a vertex have the same color there. -/
abbrev CycleStateJoin (K : ℕ) :=
  {p : EdgeState K × EdgeState K // p.1.targetColor = p.2.sourceColor}

private theorem sum_cycleStateJoin_eq (K : ℕ) (F : EdgeState K × EdgeState K → R)
    (hF : ∀ p, p.1.targetColor ≠ p.2.sourceColor → F p = 0) :
    (∑ p : CycleStateJoin K, F p.val) = ∑ p, F p := by
  classical
  let ok (p : EdgeState K × EdgeState K) := p.1.targetColor = p.2.sourceColor
  have hbad : (∑ p : {p // ¬ ok p}, F p.val) = 0 :=
    Finset.sum_eq_zero fun p _ => hF p.val p.property
  rw [← Fintype.sum_subtype_add_sum_subtype ok F, hbad, add_zero]

/-- One retained vertex on a cycle gives a single transfer insertion. -/
theorem trace_mul_cycleStateJoin {K : ℕ} (M U : Matrix (EdgeState K) (EdgeState K) R)
    (hU : ∀ s t, s.targetColor ≠ t.sourceColor → U s t = 0) :
    (M * U).trace = ∑ p : CycleStateJoin K, M p.val.2 p.val.1 * U p.val.1 p.val.2 := by
  rw [sum_cycleStateJoin_eq K (fun p => M p.2 p.1 * U p.1 p.2)
    (fun p hp => by simp [hU p.1 p.2 hp])]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_comm (f := fun t s : EdgeState K => M t s * U s t)

/-- Two retained vertices split the cycle into two resolvent entries. -/
theorem trace_mul_cycleStateJoin_pair {K : ℕ}
    (M U V : Matrix (EdgeState K) (EdgeState K) R)
    (hU : ∀ s t, s.targetColor ≠ t.sourceColor → U s t = 0)
    (hV : ∀ s t, s.targetColor ≠ t.sourceColor → V s t = 0) :
    (M * V * M * U).trace =
      ∑ p : CycleStateJoin K, ∑ q : CycleStateJoin K,
        M p.val.2 q.val.1 * V q.val.1 q.val.2 * M q.val.2 p.val.1 * U p.val.1 p.val.2 := by
  let F (p q : EdgeState K × EdgeState K) :=
    M p.2 q.1 * V q.1 q.2 * M q.2 p.1 * U p.1 p.2
  change _ = ∑ p : CycleStateJoin K, ∑ q : CycleStateJoin K, F p.val q.val
  have hq (p : EdgeState K × EdgeState K) :
      (∑ q : CycleStateJoin K, F p q.val) = ∑ q, F p q :=
    sum_cycleStateJoin_eq K _ fun q h => by simp [F, hV q.1 q.2 h]
  simp_rw [hq]
  rw [sum_cycleStateJoin_eq K (fun p => ∑ q, F p q)
    (fun p hp => by simp [F, hU p.1 p.2 hp])]
  rw [Fintype.sum_prod_type (fun p : EdgeState K × EdgeState K =>
    ∑ q : EdgeState K × EdgeState K, F p q)]
  have hexpand (s t : EdgeState K) :
      (∑ q : EdgeState K × EdgeState K, F (s,t) q) =
        ∑ s' : EdgeState K, ∑ t' : EdgeState K, F (s,t) (s',t') :=
    Fintype.sum_prod_type _
  simp_rw [hexpand]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, F]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (rfl : (Finset.univ : Finset (EdgeState K)) = Finset.univ) fun s _ => ?_
  refine Finset.sum_congr (rfl : (Finset.univ : Finset (EdgeState K)) = Finset.univ) fun t _ => ?_
  exact Finset.sum_comm (f := fun t' s' : EdgeState K =>
    M t s' * V s' t' * M t' s * U s t)

end
end GinibreProducts

open scoped BigOperators

namespace GinibreProducts.Series.GradedFiniteProducts
noncomputable section

open PowerSeries

variable {Edge Face R : Type*} [Fintype Edge] [DecidableEq Face] [CommSemiring R]

/-- Absorb all corner series into the side variables. Pointing is already
encoded in the input corner series. -/
theorem sum_absorb_allCorners (face : Edge × Bool → Face) (n : Face → ℕ)
    (c : Edge × Bool → PowerSeries R) (kernel : Edge → BivariateSeries R) :
    (∑ g : FiberAllocation (Sum.elim face face) n,
      (∏ p, coeff (g.val (.inl p)) (c p)) *
        ∏ e, bivariateCoeff (g.val (.inr (e, false))) (g.val (.inr (e, true))) (kernel e)) =
      ∑ g : FiberAllocation face n,
        ∏ e, bivariateCoeff (g.val (e, false)) (g.val (e, true))
          ((bivariateUMap (c (e, false)) * bivariateVMap (c (e, true))) * kernel e) := by
  classical
  let marks : Fin 0 → Edge × Bool := Fin.elim0
  have hmark : Function.Injective marks := fun i => Fin.elim0 i
  have hnot (p : Edge × Bool) : p ∉ Set.range marks := fun ⟨i, _⟩ => Fin.elim0 i
  rw [sum_absorb_retainedCorners marks hmark face n c kernel]
  let e := Equiv.emptySum (Fin 0) (Edge × Bool)
  let m := fiberAllocationCongr e (retainedAllocationLabel marks face) face
    (fun p => by cases p with | inl i => exact Fin.elim0 i | inr _ => rfl) n
  apply Fintype.sum_equiv m
  intro g
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, m, e,
    fiberAllocationCongr_apply, Equiv.emptySum_symm_apply, absorbedEdgeKernel, absorbedCorner,
    hnot, if_false]

end
end GinibreProducts.Series.GradedFiniteProducts

open scoped BigOperators

namespace GinibreProducts.Series.GradedFiniteProducts
noncomputable section

open PowerSeries

variable {Edge Face R : Type*} [Fintype Edge] [DecidableEq Face] [CommSemiring R]

private def sideFiber (f : Bool ≃ Face) (b : Bool) :
    Edge ≃ {p : Edge × Bool // f p.2 = f b} where
  toFun e := ⟨(e, b), rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl ((f.injective p.property).symm))

private def sideAllocations (f : Bool ≃ Face) (n : Face → ℕ) :
    FiberAllocation (fun p : Edge × Bool => f p.2) n ≃
      TotalAllocation Edge (n (f false)) × TotalAllocation Edge (n (f true)) where
  toFun g :=
    ⟨⟨fun e => g.val (e, false),
        ((sideFiber f false).sum_comp (fun p => g.val p.val)).trans (g.property (f false))⟩,
      ⟨fun e => g.val (e, true),
        ((sideFiber f true).sum_comp (fun p => g.val p.val)).trans (g.property (f true))⟩⟩
  invFun g := ⟨fun p => if p.2 then g.2.val p.1 else g.1.val p.1, fun j => by
    obtain ⟨b, rfl⟩ := f.surjective j
    rw [← (sideFiber f b).sum_comp (fun p => if p.val.2 then g.2.val p.val.1 else g.1.val p.val.1)]
    cases b
    · exact g.1.property
    · exact g.2.property⟩
  left_inv g := by
    apply Subtype.ext
    funext p
    rcases p with ⟨e, b⟩
    cases b <;> rfl
  right_inv g := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl

set_option maxHeartbeats 800000 in
/-- When each edge borders both faces, the allocations are the coefficient
of the product in the two face variables. -/
theorem bivariateCoeff_prod_eq_sum_faceAllocations (f : Bool ≃ Face) (n : Face → ℕ)
    (kernel : Edge → BivariateSeries R) :
    bivariateCoeff (n (f false)) (n (f true)) (∏ e, kernel e) =
      ∑ g : FiberAllocation (fun p : Edge × Bool => f p.2) n,
        ∏ e, bivariateCoeff (g.val (e, false)) (g.val (e, true)) (kernel e) := by
  classical
  calc
    _ = ∑ a : TotalAllocation Edge (n (f false)),
        ∑ b : TotalAllocation Edge (n (f true)),
          ∏ e, bivariateCoeff (a.val e) (b.val e) (kernel e) := by
      simp only [bivariateCoeff, coeff_prod_eq_sum_allocations, map_sum]
    _ = ∑ ab : TotalAllocation Edge (n (f false)) × TotalAllocation Edge (n (f true)),
          ∏ e, bivariateCoeff (ab.1.val e) (ab.2.val e) (kernel e) :=
      (Fintype.sum_prod_type (fun ab : TotalAllocation Edge (n (f false)) ×
        TotalAllocation Edge (n (f true)) =>
          ∏ e, bivariateCoeff (ab.1.val e) (ab.2.val e) (kernel e))).symm
    _ = _ := Fintype.sum_equiv (sideAllocations f n).symm _ _ fun _ => rfl

end
end GinibreProducts.Series.GradedFiniteProducts

open scoped BigOperators

namespace GinibreProducts.Series.GradedFiniteProducts
noncomputable section

open PowerSeries

private theorem bool_equiv_true (e : Bool ≃ Bool) : e true = !(e false) := by
  have h : e true ≠ e false := fun h => Bool.false_ne_true (e.injective h).symm
  cases h₀ : e false <;> cases h₁ : e true <;> simp_all

variable {Edge Face R : Type*} [Fintype Edge] [DecidableEq Face] [CommSemiring R]

/-- Each edge has one side in each face. Kernel symmetry allows its two
side grades to be put in face-label order, independently for each edge. -/
theorem sum_twoFaceCoefficients (face : Edge × Bool → Face) (f : Bool ≃ Face)
    (orient : Edge → Bool ≃ Bool) (hface : ∀ p, f (orient p.1 p.2) = face p)
    (n : Face → ℕ) (c : Edge × Bool → PowerSeries R) (kernel : Edge → BivariateSeries R)
    (hswap : ∀ e x y, bivariateCoeff x y (kernel e) = bivariateCoeff y x (kernel e)) :
    (∑ g : FiberAllocation (Sum.elim face face) n,
      (∏ p, coeff (g.val (.inl p)) (c p)) *
        ∏ e, bivariateCoeff (g.val (.inr (e, false))) (g.val (.inr (e, true))) (kernel e)) =
      bivariateCoeff (n (f false)) (n (f true)) (∏ e,
        (bivariateUMap (c (e, (orient e).symm false)) *
          bivariateVMap (c (e, (orient e).symm true))) * kernel e) := by
  classical
  let e := Equiv.prodCongrRight orient
  let label := fun p : Edge × Bool => f p.2
  let c' := c ∘ e.symm
  have h (p : (Edge × Bool) ⊕ (Edge × Bool)) :
      Sum.elim label label ((e.sumCongr e) p) = Sum.elim face face p := by
    cases p with
    | inl p => exact hface p
    | inr p => exact hface p
  let reindex := fiberAllocationCongr (e.sumCongr e) (Sum.elim face face)
    (Sum.elim label label) h n
  calc
    _ = ∑ g : FiberAllocation (Sum.elim label label) n,
        (∏ p, coeff (g.val (.inl p)) (c' p)) *
          ∏ i, bivariateCoeff (g.val (.inr (i, false))) (g.val (.inr (i, true))) (kernel i) := by
      apply Fintype.sum_equiv reindex
      intro g
      congr 1
      · apply Fintype.prod_equiv e
        intro p
        change coeff (g.val (.inl p)) (c p) =
          coeff (g.val (.inl (e.symm (e p)))) (c (e.symm (e p)))
        rw [e.symm_apply_apply]
      · apply Finset.prod_congr rfl
        intro i _
        change bivariateCoeff (g.val (.inr (i, false))) (g.val (.inr (i, true))) (kernel i) =
          bivariateCoeff (g.val (.inr (i, (orient i).symm false)))
            (g.val (.inr (i, (orient i).symm true))) (kernel i)
        rw [bool_equiv_true (orient i).symm]
        cases hi : (orient i).symm false
        · rfl
        · exact hswap i _ _
    _ = _ := by
      rw [sum_absorb_allCorners label n c' kernel, ← bivariateCoeff_prod_eq_sum_faceAllocations f n]
      rfl

end
end GinibreProducts.Series.GradedFiniteProducts

namespace GinibreProducts

/-- Each internal path has the same univariate corner series on its two sides. -/
theorem bivariateCoeff_edgeKernel_swap {R : Type*} [CommRing R]
    (K x y : ℕ) (s t : EdgeState K) :
    bivariateCoeff x y (edgeKernel (R := R) K s t) =
      bivariateCoeff y x (edgeKernel (R := R) K s t) := by
  let B := max ((K + K) * (x + 1)) ((K + K) * (y + 1))
  rw [bivariateCoeff_edgeKernel_eq_sum_paths_of_le K x y B s t (le_max_left _ _),
    bivariateCoeff_edgeKernel_eq_sum_paths_of_le K y x B s t (le_max_right _ _)]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun p _ => ?_))
  rw [edgePathWeight_eq_sideFactors, bivariateCoeff_uMap_mul_vMap,
    bivariateCoeff_uMap_mul_vMap]
  exact mul_comm _ _

end GinibreProducts
