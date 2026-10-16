import GinibreProducts.Limits.LiteralFixedGraphBound

/-!
# One-graph bounds uniform in the moderate complexity range

When `h ≤ 6p` and `E ≤ 3h`, the perimeter numerator is at most `19p`.
Consequently its compact-window constant is independent of the graph size.
The denominator in the number of singular edges remains explicit for the
actual map count and the moderate arithmetic estimate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

open Estimates Decorations

variable {Face Edge : Type} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

/-- A common total-perimeter bound gives the exact normalized one-graph
estimate without inserting an edge-dependent numerator constant. -/
theorem normalized_markedGraphCoefficientSum_le_of_total (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge) (n : Face → ℕ)
    (hE : 0 < Fintype.card Edge) {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (h : ℕ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hTotal : ((∑ f, n f : ℕ) : ℝ) + (Fintype.card Edge : ℝ) ≤ D * edgeScale N K)
    (A : LiteralSideCounts d n → ℝ)
    (hA : ∀ m, A m ≤ C ^ Fintype.card Edge * ((K : ℝ) + 1) ^ h *
      ∏ e, mixedGraphEdgeWeight S J m.val e) :
    (N : ℝ) ^ (-(h : ℝ)) * markedGraphCoefficientSum d n A ≤
      ((C * graphConvolutionConstant Face) * max 1 D) ^ Fintype.card Edge * (4 : ℝ) ^ h *
        edgeScale N K ^ (-((3 : ℝ) * (h : ℝ) - (Fintype.card Edge : ℝ) + (J.card : ℝ)) / 2) *
        (((Fintype.card Edge - J.card : ℕ) : ℝ) + 1) ^
          (-((Fintype.card Edge - J.card : ℕ) : ℝ) / 2 + (Fintype.card Face : ℝ) / 2) := by
  let k : ℕ := Fintype.card Edge - J.card
  let T : ℝ := (k : ℝ) / 2
  let Q : ℝ := ((k : ℝ) + 1) ^ (-(k : ℝ) / 2 + (Fintype.card Face : ℝ) / 2)
  let R : ℝ := C * graphConvolutionConstant Face
  have hs : 0 < edgeScale N K := edgeScale_pos hN hK
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hR : 0 ≤ R := mul_nonneg hC graphConvolutionConstant_pos.le
  have hJ : J.card ≤ Fintype.card Edge := Finset.card_le_univ J
  have hCast : (k : ℝ) = (Fintype.card Edge : ℝ) - (J.card : ℝ) := Nat.cast_sub hJ
  have hTE : T ≤ (Fintype.card Edge : ℝ) := by
    have hk : (k : ℝ) ≤ (Fintype.card Edge : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le (Fintype.card Edge) J.card)
    dsimp [T]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hDPow : D ^ T ≤ (max 1 D) ^ Fintype.card Edge := by
    calc
      _ ≤ (max 1 D) ^ T := Real.rpow_le_rpow hD (le_max_right _ _) hT
      _ ≤ (max 1 D) ^ (Fintype.card Edge : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hTE
      _ = _ := Real.rpow_natCast _ _
  have hNumerator : (((∑ f, n f : ℕ) : ℝ) + (Fintype.card Edge : ℝ)) ^ T ≤
      (max 1 D) ^ Fintype.card Edge * edgeScale N K ^ T := by
    calc
      _ ≤ (D * edgeScale N K) ^ T := Real.rpow_le_rpow (by positivity) hTotal hT
      _ = D ^ T * edgeScale N K ^ T := Real.mul_rpow hD hs.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hDPow (Real.rpow_nonneg hs.le _)
  have hGraph : markedGraphCoefficientSum d n A ≤
      (R ^ Fintype.card Edge * ((K : ℝ) + 1) ^ h) *
        ((max 1 D) ^ Fintype.card Edge * edgeScale N K ^ T) * Q := by
    apply (markedGraphCoefficientSum_le_oneGraph d S J n hE K h hC A hA).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNumerator (mul_nonneg (pow_nonneg hR _) (by positivity))) hQ
  have hScale := defect_scaling_le hN hK h (Fintype.card Edge) J.card
  have hDim : (N : ℝ) ^ (-(h : ℝ)) * ((K : ℝ) + 1) ^ h * edgeScale N K ^ T ≤
      (4 : ℝ) ^ h * edgeScale N K ^
        (-((3 : ℝ) * (h : ℝ) - (Fintype.card Edge : ℝ) + (J.card : ℝ)) / 2) := by
    simpa only [T, hCast] using hScale
  calc
    _ ≤ (N : ℝ) ^ (-(h : ℝ)) *
        ((R ^ Fintype.card Edge * ((K : ℝ) + 1) ^ h) *
          ((max 1 D) ^ Fintype.card Edge * edgeScale N K ^ T) * Q) :=
      mul_le_mul_of_nonneg_left hGraph (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    _ = (R ^ Fintype.card Edge * (max 1 D) ^ Fintype.card Edge) *
        ((N : ℝ) ^ (-(h : ℝ)) * ((K : ℝ) + 1) ^ h * edgeScale N K ^ T) * Q := by ring
    _ ≤ (R ^ Fintype.card Edge * (max 1 D) ^ Fintype.card Edge) *
        ((4 : ℝ) ^ h * edgeScale N K ^
          (-((3 : ℝ) * (h : ℝ) - (Fintype.card Edge : ℝ) + (J.card : ℝ)) / 2)) * Q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDim (by positivity)) hQ
    _ = _ := by
      rw [← mul_pow]
      dsimp [R, Q, k]
      ring

omit [DecidableEq Face] [DecidableEq Edge] in
/-- In the moderate range the total numerator is bounded by a constant
depending only on the upper power window and the number of labelled faces. -/
theorem moderate_graph_total_le {N K h : ℕ} (_d : Face → ℕ)
    (n : Face → ℕ) (hEdges : Fintype.card Edge ≤ 3 * h)
    (hModerate : h ≤ 6 * ∑ f, n f) {M : ℝ}
    (hn : ∀ f, (n f : ℝ) ≤ M * edgeScale N K) :
    ((∑ f, n f : ℕ) : ℝ) + (Fintype.card Edge : ℝ) ≤
      (19 * (Fintype.card Face : ℝ) * M) * edgeScale N K := by
  have hE : Fintype.card Edge ≤ 18 * ∑ f, n f := by omega
  have hER : (Fintype.card Edge : ℝ) ≤ 18 * ((∑ f, n f : ℕ) : ℝ) := by exact_mod_cast hE
  have hSum : ((∑ f, n f : ℕ) : ℝ) ≤ (Fintype.card Face : ℝ) * (M * edgeScale N K) := by
    rw [Nat.cast_sum]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset Face)) => hn f)
  nlinarith

section Literal

variable {Dart : Type} [Fintype Dart]
  (P : Ribbon.VertexPresentation.Data Dart)
  [Fintype P.RotationOrbit] [Fintype P.Pair] [DecidableEq P.Pair]
  [Fintype (P.flagMap).Corner] (cornerOwner : P.Pair × Bool ≃ Dart)

local instance moderateLiteralDartsFintype (v : P.RotationOrbit) : Fintype (P.DartsAt v) := by
  classical
  exact Subtype.fintype _

/-- The concrete finite colored graph sector has the uniform-in-size
majorant required before summing actual map classes in the moderate range. -/
theorem literalMarkedGraphSector_moderate_le {N K h : ℕ}
    (hN : 0 < N) (hK : 0 < K) (d n : Face → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) (J : Finset P.Pair)
    (hE : 0 < Fintype.card P.Pair)
    (hh : Nat.card P.Pair - Fintype.card P.RotationOrbit = h)
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v))
    (hEdges : Fintype.card P.Pair ≤ 3 * h) (hModerate : h ≤ 6 * ∑ f, n f)
    {M : ℝ} (hM : 0 ≤ M) (hn : ∀ f, (n f : ℝ) ≤ M * edgeScale N K) :
    (N : ℝ) ^ (-(h : ℝ)) * literalMarkedGraphSector P cornerOwner K d n S J ≤
      (((2 * literalGraphCoefficientConstant) * graphConvolutionConstant Face) *
        max 1 (19 * (Fintype.card Face : ℝ) * M)) ^ Fintype.card P.Pair * (4 : ℝ) ^ h *
        edgeScale N K ^ (-((3 : ℝ) * (h : ℝ) - (Fintype.card P.Pair : ℝ) + (J.card : ℝ)) / 2) *
        (((Fintype.card P.Pair - J.card : ℕ) : ℝ) + 1) ^
          (-((Fintype.card P.Pair - J.card : ℕ) : ℝ) / 2 + (Fintype.card Face : ℝ) / 2) := by
  apply normalized_markedGraphCoefficientSum_le_of_total d S J n hE hN hK h
    (mul_nonneg (by norm_num) literalGraphCoefficientConstant_pos.le) (by positivity)
    (moderate_graph_total_le (Edge := P.Pair) d n hEdges hModerate hn)
    (literalFaceCoefficient P cornerOwner K d n S J)
  intro m
  simpa only [hh] using literalFaceCoefficient_bound P cornerOwner hK d n S J hdeg m

end Literal
end
end GinibreProducts.Limits
