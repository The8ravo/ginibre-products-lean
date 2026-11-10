import GinibreProducts.Series.EdgeTransfer
import GinibreProducts.Ribbon.CornerFactors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma

/-!
# Weighted color paths of the edge transfer

A path of length `m + 1` has `m` transitions. Each transition weights the
two corner occurrences at the common vertex. The endpoint corners are
separate from this product.
-/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

open scoped BigOperators Matrix

namespace EdgeState

def sourceColor {K : ℕ} (s : EdgeState K) : Fin (K + 1) :=
  if s.2 then s.1.castSucc else s.1.succ

def targetColor {K : ℕ} (s : EdgeState K) : Fin (K + 1) :=
  if s.2 then s.1.succ else s.1.castSucc

@[simp] theorem sourceColor_reverse {K : ℕ} (s : EdgeState K) :
    (reverseEdgeState s).sourceColor = s.targetColor := by
  rcases s with ⟨i, b⟩
  cases b <;> rfl

@[simp] theorem targetColor_reverse {K : ℕ} (s : EdgeState K) :
    (reverseEdgeState s).targetColor = s.sourceColor := by
  rcases s with ⟨i, b⟩
  cases b <;> rfl

end EdgeState

/-- A nonempty chain of directed steps, with both directed endpoints fixed. -/
def EdgePath (K m : ℕ) (s t : EdgeState K) :=
  {f : Fin (m + 1) → EdgeState K //
    f 0 = s ∧ f (Fin.last m) = t ∧
      ∀ i : Fin m, (f i.castSucc).targetColor = (f i.succ).sourceColor}

instance {K m : ℕ} {s t : EdgeState K} : Fintype (EdgePath K m s t) := by
  classical
  unfold EdgePath
  infer_instance

open Ribbon.CornerFactors

/-- The corner in an ordered pair of incident directed steps. -/
def edgeTransitionCorner {K : ℕ} (s t : EdgeState K) : Corner :=
  ⟨s.targetColor.val, match s.2, t.2 with
    | false, true => .lower
    | true, false => .upper
    | _, _ => .monotone⟩

variable {R : Type*} [CommRing R]

theorem edgeTransfer_apply (K : ℕ) (s t : EdgeState K) :
    edgeTransfer (R := R) K s t =
      if s.targetColor = t.sourceColor then
        pairFactor K bivariateU bivariateV (bivariateFussLeft K) (bivariateFussRight K)
          (edgeTransitionCorner s t)
      else 0 := by
  rcases s with ⟨i, a⟩
  rcases t with ⟨j, b⟩
  have hi := i.isLt
  have he : K - (i.val + 1) + 1 = K - i.val := by omega
  cases a <;> cases b <;>
    simp [edgeTransfer, EdgeState.sourceColor, EdgeState.targetColor, edgeTransitionCorner,
      pairFactor, upperIndicator, exposed, Fin.ext_iff, he, eq_comm]

theorem edgeTransitionCorner_admissible {K : ℕ} {s t : EdgeState K}
    (h : s.targetColor = t.sourceColor) : Admissible K (edgeTransitionCorner s t) := by
  rcases s with ⟨i, a⟩
  rcases t with ⟨j, b⟩
  have hi := i.isLt
  have hj := j.isLt
  have hv := congrArg Fin.val h
  cases a <;> cases b <;>
    simp [edgeTransitionCorner, EdgeState.sourceColor, EdgeState.targetColor, Admissible] at hv ⊢ <;>
    omega

theorem edgeTransitionCorner_reverse {K : ℕ} {s t : EdgeState K}
    (h : s.targetColor = t.sourceColor) :
    edgeTransitionCorner (reverseEdgeState t) (reverseEdgeState s) = edgeTransitionCorner s t := by
  unfold edgeTransitionCorner
  rw [EdgeState.targetColor_reverse, ← h]
  rcases s with ⟨i, a⟩
  rcases t with ⟨j, b⟩
  cases a <;> cases b <;> rfl

/-- At each interior vertex the two slots restore trees independently. -/
theorem edgeTransfer_apply_eq_sideFactors (K : ℕ) {s t : EdgeState K}
    (h : s.targetColor = t.sourceColor) :
    edgeTransfer (R := R) K s t =
      bivariateUMap (sideFactor K PowerSeries.X (fussCatalanSeriesOver R K)
        (edgeTransitionCorner s t)) *
      bivariateVMap (sideFactor K PowerSeries.X (fussCatalanSeriesOver R K)
        (edgeTransitionCorner s t)) := by
  rw [edgeTransfer_apply, if_pos h, pairFactor_eq_two_sides]
  simp [sideFactor, bivariateFussLeft, bivariateFussRight]

/-- The product of the actual interior corner weights of the path. -/
def edgePathWeight {K m : ℕ} {s t : EdgeState K} (p : EdgePath K m s t) :
    BivariateSeries R :=
  ∏ i : Fin m, edgeTransfer K (p.val i.castSucc) (p.val i.succ)

theorem edgePathWeight_eq_sideFactors {K m : ℕ} {s t : EdgeState K}
    (p : EdgePath K m s t) :
    edgePathWeight (R := R) p =
      bivariateUMap (∏ i : Fin m,
        sideFactor K PowerSeries.X (fussCatalanSeriesOver R K)
          (edgeTransitionCorner (p.val i.castSucc) (p.val i.succ))) *
      bivariateVMap (∏ i : Fin m,
        sideFactor K PowerSeries.X (fussCatalanSeriesOver R K)
          (edgeTransitionCorner (p.val i.castSucc) (p.val i.succ))) := by
  unfold edgePathWeight
  rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact edgeTransfer_apply_eq_sideFactors K (p.property.2.2 i)

private def edgePathConsEquiv (K m : ℕ) (s t : EdgeState K) :
    EdgePath K (m + 1) s t ≃
      (Σ k : {k : EdgeState K // s.targetColor = k.sourceColor}, EdgePath K m k.val t) where
  toFun p :=
    ⟨⟨p.val (Fin.succ 0), by simpa [p.property.1] using p.property.2.2 0⟩,
      ⟨Fin.tail p.val, rfl,
        by simpa only [Fin.tail, Fin.succ_last] using p.property.2.1,
        fun i => by
          simpa only [Fin.tail, Fin.succ_castSucc] using p.property.2.2 i.succ⟩⟩
  invFun p := ⟨Fin.cons s p.2.val, Fin.cons_zero _ _,
    by simpa only [← Fin.succ_last, Fin.cons_succ] using p.2.property.2.1,
    fun i => Fin.cases
      (by simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, p.2.property.1] using
        p.1.property)
      (fun j => by
        have hj : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
        simpa only [hj, Fin.cons_succ] using p.2.property.2.2 j) i⟩
  left_inv p := Subtype.ext (by simp [← p.property.1, Fin.cons_self_tail])
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, p⟩
    apply Sigma.subtype_ext
    · apply Subtype.ext
      simpa only [Fin.cons_succ] using p.property.1
    · funext i
      change (Fin.cons s p.val : Fin (m + 2) → EdgeState K) i.succ = p.val i
      rfl

private theorem edgePathWeight_cons {K m : ℕ} {s t : EdgeState K}
    (k : {k : EdgeState K // s.targetColor = k.sourceColor}) (p : EdgePath K m k.val t) :
    edgePathWeight (R := R) ((edgePathConsEquiv K m s t).symm ⟨k, p⟩) =
      edgeTransfer K s k.val * edgePathWeight p := by
  change (∏ i : Fin (m + 1),
    edgeTransfer (R := R) K ((Fin.cons s p.val : Fin (m + 2) → EdgeState K) i.castSucc)
      ((Fin.cons s p.val : Fin (m + 2) → EdgeState K) i.succ)) = _
  rw [Fin.prod_univ_succ]
  have h (i : Fin m) : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h, p.property.1, edgePathWeight]

private theorem edgePathWeight_sum_zero (K : ℕ) (s t : EdgeState K) :
    (∑ p : EdgePath K 0 s t, edgePathWeight (R := R) p) = if s = t then 1 else 0 := by
  classical
  split
  · rename_i h
    subst t
    let p₀ : EdgePath K 0 s s := ⟨fun _ => s, rfl, rfl, fun i => Fin.elim0 i⟩
    rw [Finset.sum_eq_single p₀]
    · simp [edgePathWeight]
    · intro p _ hp
      exact (hp (Subtype.ext (funext fun i => by
        have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
        simpa only [hi] using p.property.1))).elim
    · simp
  · rename_i h
    apply Finset.sum_eq_zero
    intro p _
    exact (h (p.property.1.symm.trans p.property.2.1)).elim

/-- A matrix power sums the genuine color paths, with no incompatible transitions. -/
theorem edgeTransfer_pow_apply_eq_sum_paths (K m : ℕ) (s t : EdgeState K) :
    (edgeTransfer (R := R) K ^ m) s t = ∑ p : EdgePath K m s t, edgePathWeight p := by
  classical
  induction m generalizing s with
  | zero => rw [pow_zero, Matrix.one_apply, edgePathWeight_sum_zero]
  | succ m ih =>
      rw [pow_succ', Matrix.mul_apply]
      simp_rw [ih]
      rw [← (edgePathConsEquiv K m s t).symm.sum_comp]
      rw [Fintype.sum_sigma]
      simp_rw [edgePathWeight_cons, ← Finset.mul_sum]
      let weight (k : EdgeState K) :=
        edgeTransfer (R := R) K s k * ∑ p : EdgePath K m k t, edgePathWeight p
      change (∑ k : EdgeState K, weight k) =
        ∑ k : {k : EdgeState K // s.targetColor = k.sourceColor}, weight k.val
      calc
        _ = ∑ k : EdgeState K, if s.targetColor = k.sourceColor then weight k else 0 := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases h : s.targetColor = k.sourceColor
          · rw [if_pos h]
          · simp [h, weight, edgeTransfer_apply]
        _ = ∑ k ∈ Finset.univ.filter (fun k : EdgeState K => s.targetColor = k.sourceColor),
              weight k := (Finset.sum_filter _ _).symm
        _ = _ := Finset.sum_subtype _ (fun _ => by simp) weight

/-- Every coefficient of the kernel is the finite sum of genuine chains,
with the second outward endpoint reversed for reading the path. -/
theorem bivariateCoeff_edgeKernel_eq_sum_paths (K x y : ℕ) (s t : EdgeState K) :
    bivariateCoeff x y (edgeKernel (R := R) K s t) =
      ∑ m ∈ Finset.range ((K + K) * (x + 1)),
        ∑ p : EdgePath K m s (reverseEdgeState t), bivariateCoeff x y (edgePathWeight p) := by
  rw [bivariateCoeff_edgeKernel_eq_sum]
  simp only [Matrix.sum_apply, edgeTransfer_pow_apply_eq_sum_paths, bivariateCoeff, map_sum]

private theorem coeff_edgeTransfer_pow_eq_zero (K m x : ℕ) (s t : EdgeState K)
    (h : (K + K) * (x + 1) ≤ m) :
    PowerSeries.coeff x (((edgeTransfer (R := R) K) ^ m) s t) = 0 := by
  let T := edgeTransfer (R := R) K
  let N := (K + K) * (x + 1)
  have hm : m = N + (m - N) := by dsimp [N] at *; omega
  change PowerSeries.coeff x ((T ^ m) s t) = 0
  rw [hm, pow_add, Matrix.mul_apply, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hsum := Finset.mem_antidiagonal.mp hij
  have hz : PowerSeries.coeff ij.1 ((T ^ N) s k) = 0 := by
    dsimp [N]
    rw [pow_mul]
    exact coeff_matrix_pow_eq_zero_of_lt (T ^ (K + K))
      (edgeTransfer_constantCoeff_pow K) (x + 1) ij.1 (by omega) s k
  rw [hz, zero_mul]

/-- Any larger length cutoff gives the same coefficient. -/
theorem bivariateCoeff_edgeKernel_eq_sum_paths_of_le (K x y M : ℕ) (s t : EdgeState K)
    (hM : (K + K) * (x + 1) ≤ M) :
    bivariateCoeff x y (edgeKernel (R := R) K s t) =
      ∑ m ∈ Finset.range M,
        ∑ p : EdgePath K m s (reverseEdgeState t), bivariateCoeff x y (edgePathWeight p) := by
  rw [bivariateCoeff_edgeKernel_eq_sum_paths]
  apply Finset.sum_subset (Finset.range_mono hM)
  intro m _ hm
  have h : (K + K) * (x + 1) ≤ m := by simpa using hm
  simpa only [bivariateCoeff, map_sum, coeff_edgeTransfer_pow_eq_zero K m x s
      (reverseEdgeState t) h, map_zero] using
    congrArg (bivariateCoeff x y) (edgeTransfer_pow_apply_eq_sum_paths (R := R) K m s
      (reverseEdgeState t)).symm

variable [PartialOrder R] [IsOrderedRing R]

theorem edgePathWeight_nonnegative {K m : ℕ} {s t : EdgeState K} (p : EdgePath K m s t) :
    BivariateCoeffNonnegative (edgePathWeight (R := R) p) := by
  have corner (c : Corner) :
      SeriesCoeffNonnegative (sideFactor K PowerSeries.X (fussCatalanSeriesOver R K) c) :=
    (SeriesCoeffNonnegative.X.pow _).mul ((SeriesCoeffNonnegative.fuss K).pow _)
  unfold edgePathWeight
  classical
  have h (u : Finset (Fin m)) :
      BivariateCoeffNonnegative (∏ i ∈ u, edgeTransfer (R := R) K (p.val i.castSucc)
        (p.val i.succ)) := by
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using BivariateCoeffNonnegative.one (R := R)
    | insert i u hi ih =>
        rw [Finset.prod_insert hi, edgeTransfer_apply_eq_sideFactors K (p.property.2.2 i)]
        exact ((corner _).uMap.mul (corner _).vMap).mul ih
  exact h _

/-- Longer compatible paths have no contribution to the chosen coefficient. -/
theorem bivariateCoeff_edgePathWeight_eq_zero_of_length {K m : ℕ} {s t : EdgeState K}
    (p : EdgePath K m s t) (x y : ℕ) (h : (K + K) * (x + 1) ≤ m) :
    bivariateCoeff x y (edgePathWeight (R := R) p) = 0 := by
  classical
  have hsum :
      (∑ q : EdgePath K m s t, bivariateCoeff x y (edgePathWeight (R := R) q)) = 0 := by
    simpa only [bivariateCoeff, map_sum, coeff_edgeTransfer_pow_eq_zero K m x s t h, map_zero]
      using congrArg (bivariateCoeff x y) (edgeTransfer_pow_apply_eq_sum_paths (R := R) K m s t).symm
  exact le_antisymm
    (hsum ▸ Finset.single_le_sum
      (fun q _ => edgePathWeight_nonnegative (R := R) q x y) (Finset.mem_univ p))
    (edgePathWeight_nonnegative (R := R) p x y)

end
end GinibreProducts
