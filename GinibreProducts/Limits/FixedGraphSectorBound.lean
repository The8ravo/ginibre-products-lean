import GinibreProducts.Limits.GraphGrowthCollapse
import GinibreProducts.Limits.RegularEdgeVanishing

/-!
# Compact-window scaling for the actual marked lattice functional

This proves the precise fixed-graph regular-edge suppression from a local
coefficient envelope.  The envelope is kept as an explicit WP10 input; the
face convolution and all powers of the matrix dimension are proved here.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter

namespace GinibreProducts.Limits
noncomputable section

open Estimates UniformAssembly

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

/-- A fixed constant for one graph, one regular-edge set, and an upper
perimeter window.  It is independent of `K`, `N`, and the face totals. -/
def fixedGraphSectorConstant (J : Finset Edge) (C M : ℝ) : ℝ :=
  (C * graphConvolutionConstant Face) ^ Fintype.card Edge *
    ((Fintype.card Face : ℝ) * M + (Fintype.card Edge : ℝ)) ^
      (((Fintype.card Edge - J.card : ℕ) : ℝ) / 2) *
    (((Fintype.card Edge - J.card : ℕ) : ℝ) + 1) ^
      (-((Fintype.card Edge - J.card : ℕ) : ℝ) / 2 + (Fintype.card Face : ℝ) / 2)
omit [DecidableEq Face] [DecidableEq Edge] in

theorem fixedGraphSectorConstant_nonneg (J : Finset Edge) {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) :
    0 ≤ fixedGraphSectorConstant (Face := Face) J C M := by
  unfold fixedGraphSectorConstant graphConvolutionConstant
  positivity

/-- The exact moving-window power is `(E-|J|)/2`, before the dimension
normalization.  No decoration-dependent constant is introduced. -/
theorem markedGraphCoefficientSum_le_compact (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge)
    (n : Face → ℕ) (hE : 0 < Fintype.card Edge) (K h : ℕ)
    {C M a : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (ha : 1 ≤ a)
    (hn : ∀ f, (n f : ℝ) ≤ M * a)
    (A : LiteralSideCounts d n → ℝ)
    (hA : ∀ m, A m ≤ C ^ Fintype.card Edge * ((K : ℝ) + 1) ^ h *
      ∏ e, mixedGraphEdgeWeight S J m.val e) :
    markedGraphCoefficientSum d n A ≤
      fixedGraphSectorConstant (Face := Face) J C M * ((K : ℝ) + 1) ^ h *
        a ^ (((Fintype.card Edge : ℝ) - (J.card : ℝ)) / 2) := by
  let k : ℕ := Fintype.card Edge - J.card
  let T : ℝ := (k : ℝ) / 2
  let D : ℝ := (Fintype.card Face : ℝ) * M + (Fintype.card Edge : ℝ)
  have hJ : J.card ≤ Fintype.card Edge := Finset.card_le_univ J
  have hCast : (k : ℝ) = (Fintype.card Edge : ℝ) - (J.card : ℝ) :=
    Nat.cast_sub hJ
  have ha0 : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1).trans ha
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hnSum : ((∑ f, n f : ℕ) : ℝ) ≤ (Fintype.card Face : ℝ) * (M * a) := by
    rw [Nat.cast_sum]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset Face)) => hn f)
  have hNumerator : ((∑ f, n f : ℕ) : ℝ) + (Fintype.card Edge : ℝ) ≤ D * a := by
    have hEdge := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) (Fintype.card Edge))
    dsimp [D]
    nlinarith
  have hPower : (((∑ f, n f : ℕ) : ℝ) + (Fintype.card Edge : ℝ)) ^ T ≤ D ^ T * a ^ T := by
    calc
      _ ≤ (D * a) ^ T := Real.rpow_le_rpow (by positivity) hNumerator hT
      _ = _ := Real.mul_rpow hD ha0
  have hGraph := markedGraphCoefficientSum_le_oneGraph d S J n hE K h hC A hA
  calc
    _ ≤ (C * graphConvolutionConstant Face) ^ Fintype.card Edge * ((K : ℝ) + 1) ^ h *
        (D ^ T * a ^ T) *
        ((k : ℝ) + 1) ^ (-(k : ℝ) / 2 + (Fintype.card Face : ℝ) / 2) := by
      apply hGraph.trans
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
      exact mul_le_mul_of_nonneg_left hPower (by
        apply mul_nonneg
        · exact pow_nonneg (mul_nonneg hC graphConvolutionConstant_pos.le) _
        · positivity)
    _ = _ := by
      dsimp [fixedGraphSectorConstant, D, T, k]
      rw [Nat.cast_sub hJ]
      ring

/-- The manuscript's fixed-graph sector bound, with the exact real defect
exponent and a constant independent of all color data. -/
theorem normalized_markedGraphCoefficientSum_le (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (J : Finset Edge)
    (n : Face → ℕ) (hE : 0 < Fintype.card Edge) {N K : ℕ}
    (hN : 0 < N) (hK : 0 < K) (h : ℕ) {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (ha : 1 ≤ edgeScale N K)
    (hn : ∀ f, (n f : ℝ) ≤ M * edgeScale N K)
    (A : LiteralSideCounts d n → ℝ)
    (hA : ∀ m, A m ≤ C ^ Fintype.card Edge * ((K : ℝ) + 1) ^ h *
      ∏ e, mixedGraphEdgeWeight S J m.val e) :
    (N : ℝ) ^ (-(h : ℝ)) * markedGraphCoefficientSum d n A ≤
      (fixedGraphSectorConstant (Face := Face) J C M * (4 : ℝ) ^ h) *
        edgeScale N K ^
          (-((3 : ℝ) * (h : ℝ) - (Fintype.card Edge : ℝ) + (J.card : ℝ)) / 2) := by
  have hBound := mul_le_mul_of_nonneg_left
    (markedGraphCoefficientSum_le_compact d S J n hE K h hC hM ha hn A hA)
    (Real.rpow_nonneg (Nat.cast_nonneg N) (-(h : ℝ)))
  calc
    _ ≤ (N : ℝ) ^ (-(h : ℝ)) *
        (fixedGraphSectorConstant (Face := Face) J C M * ((K : ℝ) + 1) ^ h *
          edgeScale N K ^ (((Fintype.card Edge : ℝ) - (J.card : ℝ)) / 2)) := hBound
    _ = fixedGraphSectorConstant (Face := Face) J C M *
        ((N : ℝ) ^ (-(h : ℝ)) * ((K : ℝ) + 1) ^ h *
          edgeScale N K ^ (((Fintype.card Edge : ℝ) - (J.card : ℝ)) / 2)) := by ring
    _ ≤ fixedGraphSectorConstant (Face := Face) J C M *
        ((4 : ℝ) ^ h * edgeScale N K ^
          (-((3 : ℝ) * (h : ℝ) - (Fintype.card Edge : ℝ) + (J.card : ℝ)) / 2)) :=
      mul_le_mul_of_nonneg_left
        (defect_scaling_le hN hK h (Fintype.card Edge) J.card)
        (fixedGraphSectorConstant_nonneg J hC hM)
    _ = _ := by ring

end
end GinibreProducts.Limits
