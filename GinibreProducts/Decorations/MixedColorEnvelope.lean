import GinibreProducts.Decorations.GraphCounts
import GinibreProducts.Decorations.ColorBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A numerical sign and color envelope on the actual retained graph

The exponent bound uses the true rotation-orbit incidence fibers and the
handshaking identity proved for the actual edge orbits. The colors are summed
independently. These are numerical envelope bounds; no identification with
literal direct-chain or block-chain weights is asserted here.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section
attribute [local instance] Classical.propDecidable

variable {Dart : Type} [Fintype Dart]
    (P : Ribbon.VertexPresentation.Data Dart) [Fintype P.RotationOrbit]

local instance mixedVertexDartsFintype (v : P.RotationOrbit) :
    Fintype (P.DartsAt v) := Subtype.fintype _

/-- Each original minus dart contributes one color power and each actual
minus--minus retained corner removes one. Every edge contributes the common
inverse color power. -/
def graphSignEnvelope (K : ℕ) (sign : Dart → Bool) : ℝ :=
  ((K : ℝ) + 1) ^ (-(Nat.card P.Pair : ℤ)) *
    (∏ d : Dart, if sign d then (K : ℝ) + 1 else 1) *
    ∏ d : Dart, if sign d = true ∧ sign (P.rotation d) = true
      then ((K : ℝ) + 1)⁻¹ else 1

/-- The numerical envelope summed over all actual vertex colors and signs. -/
def graphColorSignEnvelopeMass (K : ℕ) : ℝ :=
  ∑ _colors : P.RotationOrbit → Fin (K + 1),
    ∑ sign : Dart → Bool, graphSignEnvelope P K sign

/-- Minus darts are partitioned by their actual retained vertices. -/
theorem sum_minusCount_dartsAt (sign : Dart → Bool) :
    (∑ v : P.RotationOrbit,
      minusCount (fun d : P.DartsAt v => sign d.val)) = minusCount sign := by
  classical
  unfold minusCount
  simpa only [Finset.sum_boole, Nat.cast_id] using
    (Fintype.sum_fiberwise P.dartVertex
      (fun d : Dart => if sign d = true then (1 : ℕ) else 0))

/-- Minus--minus corners are likewise partitioned by the actual incidence
fibers, with their inherited rotation. -/
theorem sum_adjacentMinusCount_dartsAt (sign : Dart → Bool) :
    (∑ v : P.RotationOrbit,
      adjacentMinusCount (fun d : P.DartsAt v => sign d.val)
        (P.vertexRotation v)) = adjacentMinusCount sign P.rotation := by
  classical
  unfold adjacentMinusCount
  simp only [Finset.filter_filter,
    Ribbon.VertexPresentation.Data.vertexRotation_val]
  simpa only [Finset.sum_boole, Nat.cast_id] using
    (Fintype.sum_fiberwise P.dartVertex
      (fun d : Dart => if sign d = true ∧ sign (P.rotation d) = true
        then (1 : ℕ) else 0))

/-- The sum of the true local sign inequalities gives the global exponent
loss of two color powers per retained vertex. -/
theorem global_minus_adjacent_bound
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v))
    (sign : Dart → Bool) :
    (minusCount sign : ℤ) - (adjacentMinusCount sign P.rotation : ℤ) ≤
      (Fintype.card Dart : ℤ) - 2 * (Fintype.card P.RotationOrbit : ℤ) := by
  classical
  have hm :
      (∑ v : P.RotationOrbit,
        (minusCount (fun d : P.DartsAt v => sign d.val) : ℤ)) =
        (minusCount sign : ℤ) := by
    rw [← Nat.cast_sum, sum_minusCount_dartsAt P sign]
  have ha :
      (∑ v : P.RotationOrbit,
        (adjacentMinusCount (fun d : P.DartsAt v => sign d.val)
          (P.vertexRotation v) : ℤ)) =
        (adjacentMinusCount sign P.rotation : ℤ) := by
    rw [← Nat.cast_sum, sum_adjacentMinusCount_dartsAt P sign]
  have hd :
      (∑ v : P.RotationOrbit, (Fintype.card (P.DartsAt v) : ℤ)) =
        (Fintype.card Dart : ℤ) := by
    rw [← Nat.cast_sum, sum_card_dartsAt P]
  calc
    _ = ∑ v : P.RotationOrbit,
        ((minusCount (fun d : P.DartsAt v => sign d.val) : ℤ) -
          (adjacentMinusCount (fun d : P.DartsAt v => sign d.val)
            (P.vertexRotation v) : ℤ)) := by
      rw [Finset.sum_sub_distrib, hm, ha]
    _ ≤ ∑ v : P.RotationOrbit,
        ((Fintype.card (P.DartsAt v) : ℤ) - 2) := by
      apply Finset.sum_le_sum
      intro v _
      exact minusCount_sub_adjacentMinusCount_le_card_sub_two_int
        (fun d : P.DartsAt v => sign d.val) (P.vertexRotation v)
        (P.vertexRotation v).injective (hdeg v)
    _ = _ := by
      rw [Finset.sum_sub_distrib, hd]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

omit [Fintype P.RotationOrbit] in
/-- The numerical products are exactly a single integer color power. -/
theorem graphSignEnvelope_eq_zpow (K : ℕ) (sign : Dart → Bool) :
    graphSignEnvelope P K sign =
      ((K : ℝ) + 1) ^
        (-(Nat.card P.Pair : ℤ) + (minusCount sign : ℤ) -
          (adjacentMinusCount sign P.rotation : ℤ)) := by
  classical
  have hbase : (K : ℝ) + 1 ≠ 0 := (show 0 < (K : ℝ) + 1 by positivity).ne'
  have hm :
      (∏ d : Dart, if sign d then (K : ℝ) + 1 else 1) =
        ((K : ℝ) + 1) ^ minusCount sign := by
    rw [Finset.prod_ite]
    simp [minusCount]
  have ha :
      (∏ d : Dart, if sign d = true ∧ sign (P.rotation d) = true
        then ((K : ℝ) + 1)⁻¹ else 1) =
        (((K : ℝ) + 1)⁻¹) ^ adjacentMinusCount sign P.rotation := by
    rw [Finset.prod_ite]
    simp [adjacentMinusCount, Finset.filter_filter]
  unfold graphSignEnvelope
  rw [hm, ha]
  calc
    _ = ((K : ℝ) + 1) ^ (-(Nat.card P.Pair : ℤ)) *
        ((K : ℝ) + 1) ^ (minusCount sign : ℤ) *
        ((K : ℝ) + 1) ^ (-(adjacentMinusCount sign P.rotation : ℤ)) := by
      simp only [zpow_natCast, zpow_neg, inv_pow]
    _ = _ := by
      rw [← zpow_add₀ hbase, ← zpow_add₀ hbase] ; congr 1

omit [Fintype P.RotationOrbit] in

theorem graphSignEnvelope_nonneg (K : ℕ) (sign : Dart → Bool) :
    0 ≤ graphSignEnvelope P K sign := by
  rw [graphSignEnvelope_eq_zpow]
  exact zpow_nonneg (by positivity) _

/-- Pointwise sign-envelope bound. The integer exponent may be negative;
the loss is two powers per vertex before the vertex colors are summed. -/
theorem graphSignEnvelope_le_zpow (K : ℕ)
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v))
    (sign : Dart → Bool) :
    graphSignEnvelope P K sign ≤
      ((K : ℝ) + 1) ^
        ((Nat.card P.Pair : ℤ) - 2 * (Fintype.card P.RotationOrbit : ℤ)) := by
  have hcount := global_minus_adjacent_bound P hdeg sign
  have hhand : (Fintype.card Dart : ℤ) = 2 * (Nat.card P.Pair : ℤ) := by
    exact_mod_cast card_dart_eq_two_mul_pair_card P
  rw [graphSignEnvelope_eq_zpow]
  apply zpow_le_zpow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg K))
  omega

omit [Fintype P.RotationOrbit] in

/-- There are exactly four independent half-edge sign pairs per edge. -/
theorem graph_sign_choice_card :
    Fintype.card (Dart → Bool) = 4 ^ Nat.card P.Pair := by
  rw [Fintype.card_fun, Fintype.card_bool, card_dart_eq_two_mul_pair_card P,
    pow_mul]
  norm_num

/-- Summing all actual vertex colors and signs costs at most
`4^E (K+1)^(E-V)`. The proof derives both finite choice counts. -/
theorem summed_graphSignEnvelope_le (K : ℕ)
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v)) :
    graphColorSignEnvelopeMass P K ≤
      (4 : ℝ) ^ Nat.card P.Pair * ((K : ℝ) + 1) ^
        ((Nat.card P.Pair : ℤ) - (Fintype.card P.RotationOrbit : ℤ)) := by
  classical
  have hbase : (K : ℝ) + 1 ≠ 0 := (show 0 < (K : ℝ) + 1 by positivity).ne'
  have hcolors : Fintype.card (P.RotationOrbit → Fin (K + 1)) =
      (K + 1) ^ Fintype.card P.RotationOrbit := by
    rw [Fintype.card_fun, Fintype.card_fin]
  unfold graphColorSignEnvelopeMass
  calc
    _ ≤ ∑ _colors : P.RotationOrbit → Fin (K + 1),
        ∑ _sign : Dart → Bool, ((K : ℝ) + 1) ^
          ((Nat.card P.Pair : ℤ) - 2 * (Fintype.card P.RotationOrbit : ℤ)) := by
      apply Finset.sum_le_sum
      intro colors _
      apply Finset.sum_le_sum
      intro sign _
      exact graphSignEnvelope_le_zpow P K hdeg sign
    _ = ((K : ℝ) + 1) ^ Fintype.card P.RotationOrbit *
        ((4 : ℝ) ^ Nat.card P.Pair * ((K : ℝ) + 1) ^
          ((Nat.card P.Pair : ℤ) - 2 * (Fintype.card P.RotationOrbit : ℤ))) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hcolors, graph_sign_choice_card P]
      simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    _ = (4 : ℝ) ^ Nat.card P.Pair *
        (((K : ℝ) + 1) ^ (Fintype.card P.RotationOrbit : ℤ) *
          ((K : ℝ) + 1) ^
            ((Nat.card P.Pair : ℤ) - 2 * (Fintype.card P.RotationOrbit : ℤ))) := by
      rw [zpow_natCast]
      ring
    _ = _ := by
      rw [← zpow_add₀ hbase]
      congr 1 ; congr 1 ; ring

/-- The natural-exponent form uses the actual degree-three handshaking
bound to prove `V ≤ E` before removing integer powers. -/
theorem summed_graphSignEnvelope_le_pow (K : ℕ)
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v)) :
    graphColorSignEnvelopeMass P K ≤
      (4 : ℝ) ^ Nat.card P.Pair *
        ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit) := by
  have h := summed_graphSignEnvelope_le P K hdeg
  have hv := rotationOrbit_card_le_pair_card P hdeg
  rwa [← Nat.cast_sub hv, zpow_natCast] at h

end
end GinibreProducts.Decorations
