import GinibreProducts.Limits.LiteralFullGraphSector
import GinibreProducts.Limits.LiteralTrivalentGraphLimit

/-!
# Fixed-graph limits of the complete literal finite coefficient array

The regular-edge expansion is summed only after the singular color sum has
one common weighted error.  Strict edge deficit kills every sector; in the
trivalent case only the empty regular-edge set remains.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter

namespace GinibreProducts.Limits
noncomputable section

open Estimates Decorations UniformAssembly

variable {Dart Face : Type} [Fintype Dart] [Fintype Face] [DecidableEq Face]
  (P : Ribbon.VertexPresentation.Data Dart)
  [Fintype P.RotationOrbit] [Fintype P.Pair] [DecidableEq P.Pair]
  [Fintype (P.flagMap).Corner] (cornerOwner : P.Pair × Bool ≃ Dart)

local instance literalFixedLimitDartsFintype (v : P.RotationOrbit) :
    Fintype (P.DartsAt v) := by classical exact Subtype.fintype _

omit [Fintype P.flagMap.Corner] in

/-- The empty regular-edge set is exactly the actual all-block singular
coefficient sum, including every finite end and retained-corner factor. -/
theorem literalMarkedGraphSector_zero_regular (K : ℕ) (d n : Face → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) :
    literalMarkedGraphSector P cornerOwner K d n S ∅ =
      literalAllSingularGraphSector P cornerOwner K d n S := by
  classical
  unfold literalMarkedGraphSector markedGraphCoefficientSum
  simp_rw [literalFaceCoefficient_empty_regular, Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

/-- The genuine complete literal graph array vanishes when its edge count
has strict reduced-graph deficit. -/
theorem literalFullGraphSector_strict_deficit_limit {K : ℕ → ℕ}
    (hK : sublinearFactors K) (d : Face → ℕ) (S : SideIncidence (Edge := P.Pair) d)
    (hE : 0 < Fintype.card P.Pair)
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v))
    (hDef : Fintype.card P.Pair < 3 * (Nat.card P.Pair - Fintype.card P.RotationOrbit))
    {M : ℝ} (hM : 0 ≤ M) :
    UniformlyCloseOn atTop
      (fun N => {n : Face → ℕ | ∀ f, (n f : ℝ) / edgeScale N (K N) ≤ M})
      (fun N n => (N : ℝ) ^ (-((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℝ)) *
        literalFullGraphSector P cornerOwner (K N) d n S)
      (fun _ _ => 0) := by
  have hEach (J : Finset P.Pair) :
      UniformlyCloseOn atTop
        (fun N => {n : Face → ℕ | ∀ f, (n f : ℝ) / edgeScale N (K N) ≤ M})
        (fun N n => (N : ℝ) ^ (-((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℝ)) *
          literalMarkedGraphSector P cornerOwner (K N) d n S J)
        (fun _ _ => 0) :=
    literalMarkedGraphSector_uniformly_zero P cornerOwner hK d S J hE hdeg (by omega) hM
  have h := uniformlyCloseOn_finset_sum (Finset.univ : Finset (Finset P.Pair))
    (fun J (N : ℕ) n => (N : ℝ) ^ (-((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℝ)) *
      literalMarkedGraphSector P cornerOwner (K N) d n S J)
    (fun _ _ _ => (0 : ℝ)) (fun J _ => hEach J)
  simpa only [literalFullGraphSector, Finset.mul_sum, Finset.sum_const_zero] using h

/-- For a trivalent actual presentation the complete finite regular-edge
expansion has the universal graph-integral profile, uniformly in all positive
compact windows for the full sublinear-factor regime. -/
theorem literalFullGraphSector_trivalent_limit {K : ℕ → ℕ} (hK : sublinearFactors K)
    {h : ℕ} (hh : 0 < h) (hE : Fintype.card P.Pair = 3 * h)
    (hV : Fintype.card P.RotationOrbit = 2 * h)
    (hcard : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 3)
    (hrot : ∀ z : Dart, P.rotation z ≠ z ∧ P.rotation (P.rotation z) ≠ z)
    (d : Face → ℕ) (S : SideIncidence (Edge := P.Pair) d)
    (ε M : ℝ) (hε : 0 < ε) (hεM : ε ≤ M) :
    UniformlyCloseOn atTop
      (fun N => {n : Face → ℕ | ∀ f, ε ≤ (n f : ℝ) / edgeScale N (K N) ∧
        (n f : ℝ) / edgeScale N (K N) ≤ M})
      (fun N n => (N : ℝ) ^ (-(h : ℝ)) * literalFullGraphSector P cornerOwner (K N) d n S)
      (fun N n => (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)) *
        graphIntegral d S (fun f => (n f : ℝ) / edgeScale N (K N))) := by
  classical
  let window : ℕ → Set (Face → ℕ) := fun N =>
    {n | ∀ f, ε ≤ (n f : ℝ) / edgeScale N (K N) ∧ (n f : ℝ) / edgeScale N (K N) ≤ M}
  let profile : ℕ → (Face → ℕ) → ℝ := fun N n =>
    (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)) *
      graphIntegral d S (fun f => (n f : ℝ) / edgeScale N (K N))
  have hDefect : Nat.card P.Pair - Fintype.card P.RotationOrbit = h := by
    rw [Nat.card_eq_fintype_card, hE, hV]
    omega
  have hEdges : 0 < Fintype.card P.Pair := by omega
  have hDegree (v : P.RotationOrbit) : 3 ≤ Fintype.card (P.DartsAt v) := by rw [hcard v]
  have hEach (J : Finset P.Pair) : UniformlyCloseOn atTop window
      (fun N n => (N : ℝ) ^ (-(h : ℝ)) * literalMarkedGraphSector P cornerOwner (K N) d n S J)
      (fun N n => if J = ∅ then profile N n else 0) := by
    by_cases hJ : J = ∅
    · subst J
      have h := literalAllSingularGraphSector_trivalent_limit P cornerOwner hK hE hV hcard hrot d S ε M hε hεM
      simpa only [if_pos rfl, if_true, literalMarkedGraphSector_zero_regular] using h
    · have hJpos : 0 < J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ)
      have hZero := literalMarkedGraphSector_uniformly_zero P cornerOwner hK d S J hEdges hDegree
        (by omega) (hε.trans_le hεM).le
      rw [hDefect] at hZero
      intro δ hδ
      filter_upwards [hZero δ hδ] with N hN
      intro n hn
      simpa only [if_neg hJ] using hN n (fun f => (hn f).2)
  have hSum := uniformlyCloseOn_finset_sum (Finset.univ : Finset (Finset P.Pair))
    (fun J (N : ℕ) n => (N : ℝ) ^ (-(h : ℝ)) * literalMarkedGraphSector P cornerOwner (K N) d n S J)
    (fun J (N : ℕ) n => if J = ∅ then profile N n else 0) (fun J _ => hEach J)
  simpa only [literalFullGraphSector, Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true, window, profile]
    using hSum

end
end GinibreProducts.Limits
