import GinibreProducts.Limits.FixedGraphSectorBound
import GinibreProducts.Decorations.GraphFaceCoefficientEnvelope

/-!
# Bounds for the concrete finite colored graph coefficient array

The coefficient envelope is supplied by its proved literal finite expansion,
not by a graph-bound assumption.  Reconstruction must still identify this
array with the coefficient of the original reduced graph fibre.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter

namespace GinibreProducts.Limits
noncomputable section

open Estimates Decorations

variable {Dart Face : Type} [Fintype Dart] [Fintype Face] [DecidableEq Face]
  (P : Ribbon.VertexPresentation.Data Dart)
  [Fintype P.RotationOrbit] [Fintype P.Pair] [DecidableEq P.Pair]
  [Fintype (P.flagMap).Corner] (cornerOwner : P.Pair × Bool ≃ Dart)

local instance literalFixedGraphDartsFintype (v : P.RotationOrbit) :
    Fintype (P.DartsAt v) := by classical exact Subtype.fintype _

def literalMarkedGraphSector (K : ℕ) (d n : Face → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) (J : Finset P.Pair) : ℝ :=
  markedGraphCoefficientSum d n (literalFaceCoefficient P cornerOwner K d n S J)

omit [Fintype P.flagMap.Corner] in

theorem literalMarkedGraphSector_nonneg {K : ℕ} (hK : 0 < K)
    (d n : Face → ℕ) (S : SideIncidence (Edge := P.Pair) d) (J : Finset P.Pair) :
    0 ≤ literalMarkedGraphSector P cornerOwner K d n S J :=
  markedGraphCoefficientSum_nonneg d n
    (literalFaceCoefficient P cornerOwner K d n S J)
    (literalFaceCoefficient_nonneg P cornerOwner hK d n S J)

/-- The growing-size one-graph bound applies to the actual finite color,
sign, direct-word, and raw-end coefficient sum. -/
theorem literalMarkedGraphSector_le_oneGraph {K : ℕ} (hK : 0 < K)
    (d n : Face → ℕ) (S : SideIncidence (Edge := P.Pair) d) (J : Finset P.Pair)
    (hE : 0 < Fintype.card P.Pair)
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v)) :
    literalMarkedGraphSector P cornerOwner K d n S J ≤
      ((2 * literalGraphCoefficientConstant) * graphConvolutionConstant Face) ^ Fintype.card P.Pair *
        ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit) *
        (((∑ f, n f : ℕ) : ℝ) + (Fintype.card P.Pair : ℝ)) ^
          (((Fintype.card P.Pair - J.card : ℕ) : ℝ) / 2) *
        (((Fintype.card P.Pair - J.card : ℕ) : ℝ) + 1) ^
          (-((Fintype.card P.Pair - J.card : ℕ) : ℝ) / 2 + (Fintype.card Face : ℝ) / 2) := by
  exact markedGraphCoefficientSum_le_oneGraph d S J n hE K
    (Nat.card P.Pair - Fintype.card P.RotationOrbit)
    (mul_nonneg (by norm_num) literalGraphCoefficientConstant_pos.le)
    (literalFaceCoefficient P cornerOwner K d n S J)
    (literalFaceCoefficient_bound P cornerOwner hK d n S J hdeg)

/-- The actual fixed regular-edge coefficient sector has the precise
normalized defect power, uniformly on each fixed upper perimeter window. -/
theorem literalMarkedGraphSector_normalized_le {N K : ℕ}
    (hN : 0 < N) (hK : 0 < K) (d n : Face → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) (J : Finset P.Pair)
    (hE : 0 < Fintype.card P.Pair)
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v))
    {M : ℝ} (hM : 0 ≤ M) (ha : 1 ≤ edgeScale N K)
    (hn : ∀ f, (n f : ℝ) ≤ M * edgeScale N K) :
    (N : ℝ) ^ (-((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℝ)) *
      literalMarkedGraphSector P cornerOwner K d n S J ≤
      (fixedGraphSectorConstant (Face := Face) J (2 * literalGraphCoefficientConstant) M *
          (4 : ℝ) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit)) *
        edgeScale N K ^
          (-((3 : ℝ) * ((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℝ) -
              (Fintype.card P.Pair : ℝ) + (J.card : ℝ)) / 2) := by
  exact normalized_markedGraphCoefficientSum_le d S J n hE hN hK
    (Nat.card P.Pair - Fintype.card P.RotationOrbit)
    (mul_nonneg (by norm_num) literalGraphCoefficientConstant_pos.le) hM ha hn
    (literalFaceCoefficient P cornerOwner K d n S J)
    (literalFaceCoefficient_bound P cornerOwner hK d n S J hdeg)

/-- Every concrete literal sector with positive scaling defect vanishes
uniformly in the entire upper power window along any sublinear factor
sequence.  In particular this applies to regular sectors of trivalent graphs
and every sector of a graph with strict edge deficit. -/
theorem literalMarkedGraphSector_uniformly_zero {K : ℕ → ℕ}
    (hK : sublinearFactors K) (d : Face → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) (J : Finset P.Pair)
    (hE : 0 < Fintype.card P.Pair)
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v))
    (hDef : Fintype.card P.Pair <
      3 * (Nat.card P.Pair - Fintype.card P.RotationOrbit) + J.card)
    {M : ℝ} (hM : 0 ≤ M) :
    UniformAssembly.UniformlyCloseOn atTop
      (fun N => {n : Face → ℕ | ∀ f, (n f : ℝ) / edgeScale N (K N) ≤ M})
      (fun N n => (N : ℝ) ^ (-((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℝ)) *
        literalMarkedGraphSector P cornerOwner (K N) d n S J)
      (fun _ _ => 0) := by
  apply uniformly_zero_of_defect_bound hK
    (Nat.card P.Pair - Fintype.card P.RotationOrbit) (Fintype.card P.Pair) J.card hDef
    _ _ (fixedGraphSectorConstant (Face := Face) J (2 * literalGraphCoefficientConstant) M)
  filter_upwards [eventually_gt_atTop 0, (edgeScale_tendsto_atTop hK).eventually_ge_atTop 1]
    with N hN ha
  intro n hn
  have hKN : 0 < K N := hK.1 N hN
  have hs : 0 < edgeScale N (K N) := edgeScale_pos hN hKN
  have hA := literalFaceCoefficient_bound P cornerOwner hKN d n S J hdeg
  have hBound := markedGraphCoefficientSum_le_compact d S J n hE (K N)
    (Nat.card P.Pair - Fintype.card P.RotationOrbit)
    (mul_nonneg (by norm_num) literalGraphCoefficientConstant_pos.le) hM ha
    (fun f => (div_le_iff₀ hs).mp (hn f))
    (literalFaceCoefficient P cornerOwner (K N) d n S J) hA
  have h := mul_le_mul_of_nonneg_left hBound
    (Real.rpow_nonneg (Nat.cast_nonneg N) (-((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℝ)))
  rw [abs_of_nonneg (mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (literalMarkedGraphSector_nonneg P cornerOwner hKN d n S J))]
  simpa only [literalMarkedGraphSector, mul_assoc, mul_left_comm, mul_comm] using h

end
end GinibreProducts.Limits
