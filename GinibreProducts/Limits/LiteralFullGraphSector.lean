import GinibreProducts.Limits.LiteralFixedGraphBound

/-! The full finite regular-edge expansion and one common regular-sector
bound, independently of the graph's Riemann limit. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

open Estimates Decorations

variable {Dart Face : Type} [Fintype Dart] [Fintype Face] [DecidableEq Face]
  (P : Ribbon.VertexPresentation.Data Dart)
  [Fintype P.RotationOrbit] [Fintype P.Pair] [DecidableEq P.Pair]
  [Fintype (P.flagMap).Corner] (cornerOwner : P.Pair × Bool ≃ Dart)

local instance literalFullSectorDartsFintype (v : P.RotationOrbit) :
    Fintype (P.DartsAt v) := by classical exact Subtype.fintype _

/-- The complete explicit finite regular-edge expansion. -/
def literalFullGraphSector (K : ℕ) (d n : Face → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) : ℝ :=
  ∑ J : Finset P.Pair, literalMarkedGraphSector P cornerOwner K d n S J

/-- One constant controls all regular-edge sets of the fixed graph.  It
precedes every factor count, dimension, perimeter, and choice of `J`. -/
theorem exists_uniform_literal_regular_sector_bound (d : Face → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) (hE : 0 < Fintype.card P.Pair)
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v))
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N K : ℕ) (n : Face → ℕ) (J : Finset P.Pair),
      0 < N → 0 < K → 1 ≤ edgeScale N K →
      (∀ f, (n f : ℝ) ≤ M * edgeScale N K) →
      |(N : ℝ) ^ (-((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℝ)) *
        literalMarkedGraphSector P cornerOwner K d n S J| ≤
      C * edgeScale N K ^
        (-((3 : ℝ) * ((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℝ) -
            (Fintype.card P.Pair : ℝ) + (J.card : ℝ)) / 2) := by
  classical
  let B : Finset P.Pair → ℝ := fun J =>
    fixedGraphSectorConstant (Face := Face) J (2 * literalGraphCoefficientConstant) M *
      (4 : ℝ) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit)
  have hB (J : Finset P.Pair) : 0 ≤ B J :=
    mul_nonneg
      (fixedGraphSectorConstant_nonneg (Face := Face) J
        (mul_nonneg (by norm_num) literalGraphCoefficientConstant_pos.le) hM)
      (pow_nonneg (by norm_num) _)
  let C : ℝ := 1 + ∑ J : Finset P.Pair, B J
  have hSum : 0 ≤ ∑ J : Finset P.Pair, B J :=
    Finset.sum_nonneg (fun J _ => hB J)
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro N K n J hN hK ha hn
  have hJC : B J ≤ C := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := B)
      (fun j _ => hB j) (Finset.mem_univ J)
    dsimp [C]
    linarith
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (literalMarkedGraphSector_nonneg P cornerOwner hK d n S J))]
  exact (literalMarkedGraphSector_normalized_le P cornerOwner hN hK d n S J hE hdeg
    hM ha hn).trans
      (mul_le_mul_of_nonneg_right hJC (Real.rpow_nonneg (edgeScale_pos hN hK).le _))

end
end GinibreProducts.Limits
