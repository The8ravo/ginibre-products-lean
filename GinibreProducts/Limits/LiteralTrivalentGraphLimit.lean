import GinibreProducts.Limits.LiteralTrivalentGraph
import GinibreProducts.Limits.LiteralErrorModulus
import GinibreProducts.Limits.GraphSideSumBound
import GinibreProducts.Estimates.MovingRiemannLimit
import GinibreProducts.Main.UniformAssembly
import GinibreProducts.Model.ScaleAsymptotics

/-!
# The full-window literal trivalent graph limit

The coefficient is the explicit finite color and chain sum.  Every analytic
threshold is chosen before the growing decoration set.  Identifying this
literal sum with the original Wick reconstruction remains a combinatorial
identity, rather than an input graph-limit assertion.
-/

set_option autoImplicit false
open scoped BigOperators Topology
open Filter

namespace GinibreProducts.Limits
noncomputable section

open Estimates Decorations UniformAssembly

variable {Dart Face : Type} [Fintype Dart] [Fintype Face] [DecidableEq Face]
  (P : Ribbon.VertexPresentation.Data Dart)
  [Fintype P.RotationOrbit] [Fintype P.Pair] [DecidableEq P.Pair]
  [Fintype (P.flagMap).Corner] (cornerOwner : P.Pair × Bool ≃ Dart)

local instance literalTrivalentLimitDartsFintype (v : P.RotationOrbit) :
    Fintype (P.DartsAt v) := by classical exact Subtype.fintype _

/-- The actual finite all-block graph sum has the universal trivalent
profile on every positive compact moving window for every sublinear factor
sequence.  The theorem assumes no coefficient or fixed-graph asymptotic. -/
theorem literalAllSingularGraphSector_trivalent_limit {K : ℕ → ℕ} (hK : sublinearFactors K)
    {h : ℕ} (hE : Fintype.card P.Pair = 3 * h) (hV : Fintype.card P.RotationOrbit = 2 * h)
    (hcard : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 3)
    (hrot : ∀ z : Dart, P.rotation z ≠ z ∧ P.rotation (P.rotation z) ≠ z)
    (d : Face → ℕ) (S : SideIncidence (Edge := P.Pair) d)
    (ε M : ℝ) (hε : 0 < ε) (hεM : ε ≤ M) :
    UniformlyCloseOn atTop
      (fun N => {n : Face → ℕ | ∀ f, ε ≤ (n f : ℝ) / edgeScale N (K N) ∧
        (n f : ℝ) / edgeScale N (K N) ≤ M})
      (fun N n => (N : ℝ) ^ (-(h : ℝ)) * literalAllSingularGraphSector P cornerOwner (K N) d n S)
      (fun N n => (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)) *
        graphIntegral d S (fun f => (n f : ℝ) / edgeScale N (K N))) := by
  let κ : ℝ := (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ))
  let Q : ℝ := literalSingularCoefficientConstant ^ Fintype.card P.Pair + 1
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hQ : 0 ≤ Q := by
    have h := literalSingularCoefficientConstant_nonneg
    dsimp [Q]
    positivity
  have ha := edgeScale_tendsto_atTop hK
  obtain ⟨B, hB, hBound⟩ := normalizedGraphSideSum_fixed_compact_bound d S (hε.trans_le hεM)
  obtain ⟨C, hC, hBoundary⟩ :=
    normalizedGraphBoundarySideSum_compact_bound d S ε M hε (hε.trans_le hεM)
  intro δ hδ
  have hMod := literalProductErrorModulus_tendsto_zero (Fintype.card P.Pair) B κ
  obtain ⟨m, hm⟩ := (hMod.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 3))).exists
  let L : ℕ := 2 * (m + 1) ^ 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hML : 2 * m ≤ L := by dsimp [L]; nlinarith [Nat.zero_le m, Nat.zero_le (m ^ 2)]
  let D : ℝ := ((44 + 6 * (m : ℝ)) / (L : ℝ) +
    25932 * sideFiniteCoefficientConstant ^ 2 * ((m : ℝ) + 1) ^ (-1 / 2 : ℝ))
  let R : ℝ := (1 + D) ^ Fintype.card P.Pair - 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hR : 0 ≤ R := by
    have h : 1 ≤ (1 + D) ^ Fintype.card P.Pair := one_le_pow₀ (show 1 ≤ 1 + D by linarith)
    dsimp [R]
    linarith
  have hDle : D ≤ literalEdgeModulus m := by
    dsimp [D, L, literalEdgeModulus]
    exact add_le_add (literal_cutoff_ratio_le m) (le_refl _)
  have hRle : R ≤ (1 + literalEdgeModulus m) ^ Fintype.card P.Pair - 1 := by
    apply sub_le_sub_right
    exact pow_le_pow_left₀ (by linarith : 0 ≤ 1 + D) (add_le_add (le_refl 1) hDle) _
  have hmSmall : κ * (R * B) < δ / 3 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRle hB.le) hκ.le) hm
  obtain ⟨η, hη, hηε, _, hTail⟩ :=
    boundary_quarter_tolerance (a := fun N => edgeScale N (K N)) (C := κ * Q * C)
      (ε := ε) (δ := δ / 3) ha (mul_nonneg (mul_nonneg hκ.le hQ) hC.le) hε (by positivity)
  have hCut : ∀ᶠ N in atTop, ((L + m : ℕ) : ℝ) ≤ 2 * η * edgeScale N (K N) := by
    filter_upwards [ha.eventually_ge_atTop (((L + m : ℕ) : ℝ) / (2 * η))] with N hN
    have h := (div_le_iff₀ (show 0 < 2 * η by positivity)).mp hN
    simpa only [mul_comm (edgeScale N (K N))] using h
  filter_upwards [eventually_gt_atTop 0, ha.eventually_ge_atTop 1, hCut, hTail,
    side_sum_limit_comp d S ε M hε hεM ha (δ / (3 * κ)) (by positivity)]
    with N hN ha1 hcut htail hRiemann
  intro n hn
  have hKN : 0 < K N := hK.1 N hN
  have hMain : |(N : ℝ) ^ (-(h : ℝ)) * literalAllSingularGraphSector P cornerOwner (K N) d n S -
      κ * normalizedGraphSideSum d S (edgeScale N (K N)) n| < δ / 3 + δ / 3 := by
    calc
      _ ≤ κ * (R * normalizedGraphSideSum d S (edgeScale N (K N)) n +
          Q * normalizedGraphBoundarySideSum d S (edgeScale N (K N)) η n) :=
        literalAllSingularGraphSector_trivalent_error P cornerOwner hN hKN hL hML hE hV hcard hrot d n S hcut
      _ ≤ κ * (R * B) + (κ * Q * C) * (η + 1 / edgeScale N (K N)) ^ (1 / 4 : ℝ) := by
        have h₁ := mul_le_mul_of_nonneg_left
          (hBound _ n ha1 (fun f => (hn f).2)) hR
        have h₂ := mul_le_mul_of_nonneg_left
          (hBoundary _ η n ha1 hη.le (by linarith) hn) hQ
        have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hκ.le
        exact h.trans_eq (by ring)
      _ < _ := add_lt_add hmSmall htail.2
  have hApprox : |κ * normalizedGraphSideSum d S (edgeScale N (K N)) n -
      κ * graphIntegral d S (fun f => (n f : ℝ) / edgeScale N (K N))| < δ / 3 := by
    rw [← mul_sub, abs_mul, abs_of_pos hκ]
    have h := mul_lt_mul_of_pos_left (hRiemann n hn) hκ
    have hEq : κ * (δ / (3 * κ)) = δ / 3 := by field_simp [hκ.ne'] <;> ring
    simpa only [hEq] using h
  rw [Real.norm_eq_abs]
  have hTriangle := abs_add_le
    ((N : ℝ) ^ (-(h : ℝ)) * literalAllSingularGraphSector P cornerOwner (K N) d n S -
      κ * normalizedGraphSideSum d S (edgeScale N (K N)) n)
    (κ * normalizedGraphSideSum d S (edgeScale N (K N)) n -
      κ * graphIntegral d S (fun f => (n f : ℝ) / edgeScale N (K N)))
  simp only [sub_add_sub_cancel] at hTriangle
  exact hTriangle.trans_lt (by linarith)

end
end GinibreProducts.Limits
