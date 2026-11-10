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
  by_cases h : s = t
  · subst t
    letI : Unique (EdgePath K 0 s s) :=
      ⟨⟨fun _ => s, rfl, rfl, Fin.elim0⟩, fun p =>
        Subtype.ext (funext fun i => by simpa only [Fin.eq_zero i] using p.property.1)⟩
    simp [edgePathWeight]
  · letI : IsEmpty (EdgePath K 0 s t) :=
      ⟨fun p => h (p.property.1.symm.trans p.property.2.1)⟩
    simp [h]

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
      rw [← Finset.sum_subtype (Finset.univ.filter (fun k => s.targetColor = k.sourceColor))
        (fun _ => by simp) weight, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : s.targetColor = k.sourceColor <;> simp [h, weight, edgeTransfer_apply]

/-- Every coefficient of the kernel is the finite sum of genuine chains,
with the second outward endpoint reversed for reading the path. -/
theorem bivariateCoeff_edgeKernel_eq_sum_paths (K x y : ℕ) (s t : EdgeState K) :
    bivariateCoeff x y (edgeKernel (R := R) K s t) =
      ∑ m ∈ Finset.range ((K + K) * (x + 1)),
        ∑ p : EdgePath K m s (reverseEdgeState t), bivariateCoeff x y (edgePathWeight p) := by
  rw [bivariateCoeff_edgeKernel_eq_sum]
  simp only [Matrix.sum_apply, edgeTransfer_pow_apply_eq_sum_paths, bivariateCoeff, map_sum]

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
  simpa only [bivariateCoeff, map_sum, coeff_edgeTransfer_pow_eq_zero_of_le K m x s
      (reverseEdgeState t) h, map_zero] using
    congrArg (bivariateCoeff x y) (edgeTransfer_pow_apply_eq_sum_paths (R := R) K m s
      (reverseEdgeState t)).symm

variable [PartialOrder R] [IsOrderedRing R]

end
end GinibreProducts
