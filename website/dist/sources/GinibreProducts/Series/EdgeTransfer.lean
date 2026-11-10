import GinibreProducts.Series.BivariateChain
import GinibreProducts.Series.CycleLog
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Edge transfer on outward color states

The two indices of an edge kernel point away from their respective endpoints.
The second index is reversed when it is used as the last directed step.
-/

namespace GinibreProducts

noncomputable section

open scoped Matrix

variable {R : Type*} [CommRing R]

/-- The index `i` denotes the two colors `i,i+1`. The direction is increasing
when the Boolean is true. -/
abbrev EdgeState (K : ℕ) := Fin K × Bool

def reverseEdgeState {K : ℕ} (s : EdgeState K) : EdgeState K :=
  (s.1, !s.2)

def edgeTransfer (K : ℕ) : Matrix (EdgeState K) (EdgeState K) (BivariateSeries R) :=
  let w := bivariateFussLeft K * bivariateFussRight K
  fun s t =>
    match s.2, t.2 with
    | false, false => if t.1.val + 1 = s.1.val then w else 0
    | false, true => if t.1 = s.1 then w ^ (s.1.val + 1) else 0
    | true, true => if s.1.val + 1 = t.1.val then w else 0
    | true, false =>
      if t.1 = s.1 then (bivariateU * bivariateV) * w ^ (K - s.1.val) else 0

/-- Order decreasing steps from high to low and increasing steps from low to
high. At `u=0`, every permitted transition increases this rank. -/
private def edgeStateRank {K : ℕ} (s : EdgeState K) : ℕ :=
  if s.2 then K + s.1.val else K - (s.1.val + 1)

private theorem edgeTransfer_constantCoeff_eq_zero_of_rank (K : ℕ)
    (s t : EdgeState K) (h : edgeStateRank t ≤ edgeStateRank s) :
    PowerSeries.constantCoeff (edgeTransfer (R := R) K s t) = 0 := by
  rcases s with ⟨i, a⟩
  rcases t with ⟨j, b⟩
  have hi := i.isLt
  have hj := j.isLt
  cases a <;> cases b <;>
    simp only [edgeStateRank, Bool.false_eq_true, if_false, if_true] at h <;>
    simp only [edgeTransfer]
  · rw [if_neg (by omega), map_zero]
  · omega
  · split <;> simp [map_mul]
  · rw [if_neg (by omega), map_zero]

private theorem edgeTransfer_const_pow_apply (K n : ℕ) (s t : EdgeState K)
    (h : edgeStateRank t < edgeStateRank s + n) :
    (((PowerSeries.constantCoeff : BivariateSeries R →+* PowerSeries R).mapMatrix
      (edgeTransfer K)) ^ n) s t = 0 := by
  induction n generalizing s t with
  | zero => simp [show s ≠ t by rintro rfl; omega]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : edgeStateRank t ≤ edgeStateRank k
    · rw [RingHom.mapMatrix_apply, Matrix.map_apply,
        edgeTransfer_constantCoeff_eq_zero_of_rank K k t hk, mul_zero]
    · have hkt : edgeStateRank k < edgeStateRank t := lt_of_not_ge hk
      rw [ih s k (by omega), zero_mul]

/-- With the first variable set to zero, the transfer is nilpotent. -/
theorem edgeTransfer_constantCoeff_pow (K : ℕ) (s t : EdgeState K) :
    PowerSeries.constantCoeff (((edgeTransfer (R := R) K) ^ (K + K)) s t) = 0 := by
  let C : BivariateSeries R →+* PowerSeries R := PowerSeries.constantCoeff
  change (C.mapMatrix ((edgeTransfer K) ^ (K + K))) s t = 0
  rw [map_pow]
  have ht : edgeStateRank t < K + K := by
    rcases t with ⟨i, b⟩
    have hi := i.isLt
    cases b <;> simp [edgeStateRank]
    omega
  apply edgeTransfer_const_pow_apply
  omega

theorem edgeTransfer_det_isUnit (K : ℕ) :
    IsUnit (1 - edgeTransfer (R := R) K).det := by
  let C : BivariateSeries R →+* PowerSeries R := PowerSeries.constantCoeff
  have hnil : IsNilpotent (C.mapMatrix (edgeTransfer K)) := ⟨K + K, by
    rw [← map_pow]
    apply Matrix.ext
    intro s t
    exact edgeTransfer_constantCoeff_pow K s t⟩
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [C.map_det, map_sub, map_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hnil.isUnit_one_sub

/-- The entry of the transfer resolvent, indexed by outward endpoint states. -/
def edgeKernel (K : ℕ) (s t : EdgeState K) : BivariateSeries R :=
  ((1 - edgeTransfer (R := R) K)⁻¹ : Matrix _ _ _) s (reverseEdgeState t)

theorem edgeKernel_symm (K : ℕ) (s t : EdgeState K) :
    edgeKernel (R := R) K s t = edgeKernel K t s := by
  let A : Matrix (EdgeState K) (EdgeState K) (BivariateSeries R) := 1 - edgeTransfer K
  have hrev : Function.Involutive (reverseEdgeState (K := K)) := by
    rintro ⟨i, b⟩
    simp [reverseEdgeState]
  let e := hrev.toPerm reverseEdgeState
  have ht (x y : EdgeState K) : edgeTransfer (R := R) K (e y) (e x) = edgeTransfer K x y := by
    rcases x with ⟨i, a⟩
    rcases y with ⟨j, b⟩
    cases a <;> cases b <;> simp [e, reverseEdgeState, edgeTransfer, eq_comm] <;>
      split <;> simp_all
  have he : (Aᵀ).submatrix e e = A := by
    apply Matrix.ext
    intro x y
    change (1 : Matrix (EdgeState K) (EdgeState K) (BivariateSeries R)) (e y) (e x) -
        edgeTransfer K (e y) (e x) =
      (1 : Matrix (EdgeState K) (EdgeState K) (BivariateSeries R)) x y - edgeTransfer K x y
    have heq : e y = e x ↔ x = y := by rw [e.injective.eq_iff, eq_comm]
    simp only [ht, Matrix.one_apply, heq]
  have hInv : A⁻¹ = (A⁻¹)ᵀ.submatrix e e := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.inv_submatrix_equiv, he]
  have h := congrFun (congrFun hInv s) (e t)
  change edgeKernel K s t = A⁻¹ (e (e t)) (e s) at h
  change edgeKernel K s t = A⁻¹ t (e s)
  simpa only [show e (e t) = t from hrev t] using h

private theorem edgeKernel_first_step (K : ℕ) (s t : EdgeState K) :
    edgeKernel (R := R) K s t =
      (1 : Matrix (EdgeState K) (EdgeState K) (BivariateSeries R)) s (reverseEdgeState t) +
      ∑ k, edgeTransfer K s k * edgeKernel K k t := by
  let T := edgeTransfer (R := R) K
  let M := (1 - T)⁻¹
  have h : (1 - T) * M = 1 := Matrix.mul_nonsing_inv _ (edgeTransfer_det_isUnit K)
  have h' : M = 1 + T * M := by
    simpa only [sub_mul, one_mul, sub_add_cancel] using
      congrArg (fun N => N + T * M) h
  simpa only [M, T, edgeKernel, Matrix.add_apply, Matrix.mul_apply] using
    congrFun (congrFun h' s) (reverseEdgeState t)

private theorem sum_edge_step_pred {K : ℕ} (i : Fin K) (F : Fin K → BivariateSeries R) :
    (∑ k : Fin K, if k.val + 1 = i.val then F k else 0) =
      if i.val = 0 then 0 else F ⟨i.val - 1, by omega⟩ := by
  classical
  by_cases h : i.val = 0
  · rw [if_pos h]
    exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
  · rw [if_neg h]
    simp_rw [show ∀ k : Fin K, k.val + 1 = i.val ↔ k = ⟨i.val - 1, by omega⟩ from
      fun k => by
        rw [Fin.ext_iff]
        change k.val + 1 = i.val ↔ k.val = i.val - 1
        omega]
    simp

private theorem sum_edge_step_succ {K : ℕ} (i : Fin K) (F : Fin K → BivariateSeries R) :
    (∑ k : Fin K, if i.val + 1 = k.val then F k else 0) =
      if h : i.val + 1 < K then F ⟨i.val + 1, h⟩ else 0 := by
  classical
  by_cases h : i.val + 1 < K
  · rw [dif_pos h]
    simp_rw [show ∀ k : Fin K, i.val + 1 = k.val ↔ k = ⟨i.val + 1, h⟩ from
      fun k => by rw [Fin.ext_iff]; exact eq_comm]
    simp
  · rw [dif_neg h]
    exact Finset.sum_eq_zero fun k _ => if_neg (by have := k.isLt; omega)

theorem edgeKernel_decreasing_step (K : ℕ) (i j : Fin K) :
    let w := bivariateFussLeft (R := R) K * bivariateFussRight K
    edgeKernel K (i, false) (j, false) =
      (if i.val = 0 then 0
       else w * edgeKernel K (⟨i.val - 1, by omega⟩, false) (j, false)) +
      w ^ (i.val + 1) * edgeKernel K (i, true) (j, false) := by
  dsimp only
  conv_lhs => rw [edgeKernel_first_step]
  simp only [reverseEdgeState, Matrix.one_apply, Prod.mk.injEq, Bool.not_false,
    Bool.false_eq_true, and_false, if_false, zero_add, Fintype.sum_prod_type, Fintype.sum_bool,
    edgeTransfer, ite_mul, zero_mul, Finset.sum_add_distrib]
  rw [sum_edge_step_pred]
  simp [eq_comm, add_comm]

theorem edgeKernel_increasing_step_general (K : ℕ) (i : Fin K) (t : EdgeState K) :
    let w := bivariateFussLeft (R := R) K * bivariateFussRight K
    edgeKernel K (i, true) t =
      (if (i, true) = reverseEdgeState t then 1 else 0) +
      (if h : i.val + 1 < K then w * edgeKernel K (⟨i.val + 1, h⟩, true) t
       else 0) +
      (bivariateU * bivariateV) * w ^ (K - i.val) * edgeKernel K (i, false) t := by
  dsimp only
  conv_lhs => rw [edgeKernel_first_step]
  simp only [Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool, edgeTransfer, ite_mul, zero_mul,
    Finset.sum_add_distrib]
  rw [sum_edge_step_succ]
  simp [eq_comm, add_comm, add_left_comm]

theorem edgeKernel_increasing_step (K : ℕ) (i j : Fin K) :
    let w := bivariateFussLeft (R := R) K * bivariateFussRight K
    edgeKernel K (i, true) (j, false) =
      (if i = j then 1 else 0) +
      (if h : i.val + 1 < K then w * edgeKernel K (⟨i.val + 1, h⟩, true) (j, false)
       else 0) +
      (bivariateU * bivariateV) * w ^ (K - i.val) * edgeKernel K (i, false) (j, false) := by
  simpa only [reverseEdgeState, Prod.mk.injEq, Bool.not_false, and_true] using
    edgeKernel_increasing_step_general (R := R) K i (j, false)

private theorem coeff_edgeTransfer_pow_mul_eq_zero (K p : ℕ) (s t : EdgeState K)
    (A : Matrix (EdgeState K) (EdgeState K) (BivariateSeries R)) :
    PowerSeries.coeff p (((edgeTransfer (R := R) K) ^ ((K + K) * (p + 1)) * A) s t) = 0 := by
  simp only [Matrix.mul_apply, map_sum, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun ij hij => ?_
  have hp := Finset.mem_antidiagonal.mp hij
  rw [pow_mul, coeff_matrix_pow_eq_zero_of_lt _
    (edgeTransfer_constantCoeff_pow K) _ _ (by omega), zero_mul]

theorem coeff_edgeTransfer_pow_eq_zero_of_le (K m p : ℕ) (s t : EdgeState K)
    (hm : (K + K) * (p + 1) ≤ m) :
    PowerSeries.coeff p (((edgeTransfer (R := R) K) ^ m) s t) = 0 := by
  let N := (K + K) * (p + 1)
  rw [show m = N + (m - N) by dsimp [N]; omega, pow_add]
  exact coeff_edgeTransfer_pow_mul_eq_zero (R := R) K p s t _

/-- Each bidegree of the resolvent is a finite sum over chain lengths. -/
theorem bivariateCoeff_edgeKernel_eq_sum (K p q : ℕ) (s t : EdgeState K) :
    bivariateCoeff p q (edgeKernel (R := R) K s t) =
      bivariateCoeff p q
        ((∑ m ∈ Finset.range ((K + K) * (p + 1)), edgeTransfer K ^ m)
          s (reverseEdgeState t)) := by
  let T := edgeTransfer (R := R) K
  let M := (1 - T)⁻¹
  let N := (K + K) * (p + 1)
  let G := ∑ m ∈ Finset.range N, T ^ m
  have hM : (1 - T) * M = 1 := Matrix.mul_nonsing_inv _ (edgeTransfer_det_isUnit K)
  have hgeom := congrArg (fun X => X * M) (geom_sum_mul_neg T N)
  change (G * (1 - T)) * M = (1 - T ^ N) * M at hgeom
  rw [mul_assoc, hM, mul_one, sub_mul, one_mul] at hgeom
  have hEq : M = G + T ^ N * M := sub_eq_iff_eq_add.mp hgeom.symm
  have hz : PowerSeries.coeff p ((T ^ N * M) s (reverseEdgeState t)) = 0 :=
    coeff_edgeTransfer_pow_mul_eq_zero (R := R) K p s (reverseEdgeState t) M
  change bivariateCoeff p q (M s (reverseEdgeState t)) =
    bivariateCoeff p q (G s (reverseEdgeState t))
  rw [hEq]
  simp only [bivariateCoeff, Matrix.add_apply, map_add, hz, add_zero]

end

end GinibreProducts
