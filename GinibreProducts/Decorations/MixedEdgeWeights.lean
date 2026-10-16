import GinibreProducts.Decorations.RawEndBounds
import GinibreProducts.Decorations.DirectChainBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Literal mixed-edge choices and their color bound

A direct edge is an actual direct word. A block edge is a pair of actual
end-chain records with the common inverse color amplitude. The endpoint
colors and the two directions are fixed in each finite sum.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The actual end-chain records with a prescribed outward first step. -/
abbrev DirectionalEndData (K c : ℕ) (a : Bool) :=
  {e : EndChainData K c // endChainIsDecreasing e = a}

/-- A block edge has one literal end chain at each endpoint. -/
abbrev BlockData (K : ℕ) (x y : Fin (K + 1)) (a b : Bool) :=
  DirectionalEndData K x.val a × DirectionalEndData K y.val b

/-- `true` chooses an actual direct word; `false` chooses two block ends. -/
abbrev MixedEdgeData (K : ℕ) (x y : Fin (K + 1)) (a b direct : Bool) :=
  if direct then DirectChainData K x y a b else BlockData K x y a b

instance mixedEdgeDataFintype (K : ℕ) (x y : Fin (K + 1)) (a b direct : Bool) :
    Fintype (MixedEdgeData K x y a b direct) := by
  cases direct <;> dsimp [MixedEdgeData] <;> infer_instance

/-- Literal critical weight, with the proved common chain-entry amplitude
on the block branch and the actual corner product on the direct branch. -/
def mixedEdgeWeight (K : ℕ) (x y : Fin (K + 1)) (a b : Bool) :
    (direct : Bool) → MixedEdgeData K x y a b direct → ℝ
  | false, q => rawEndWeight K x.val q.1.val * rawEndWeight K y.val q.2.val /
      ((K : ℝ) + 1)
  | true, q => directWordCriticalMass q.val

/-- Sum over actual finite edge decorations, with endpoint data fixed. -/
def mixedEdgeMass (K : ℕ) (x y : Fin (K + 1)) (a b direct : Bool) : ℝ :=
  ∑ q : MixedEdgeData K x y a b direct, mixedEdgeWeight K x y a b direct q

@[simp] theorem mixedEdgeMass_true (K : ℕ) (x y : Fin (K + 1)) (a b : Bool) :
    mixedEdgeMass K x y a b true = directChainCriticalMass K x y a b := rfl

/-- Exact block mass: two genuine finite directional sums, multiplied by
the common inverse color amplitude. -/
theorem mixedEdgeMass_false (K : ℕ) (x y : Fin (K + 1)) (a b : Bool) :
    mixedEdgeMass K x y a b false =
      rawEndDirectionMass K x.val a * rawEndDirectionMass K y.val b /
        ((K : ℝ) + 1) := by
  unfold mixedEdgeMass
  change (∑ q : DirectionalEndData K x.val a × DirectionalEndData K y.val b,
    rawEndWeight K x.val q.1.val * rawEndWeight K y.val q.2.val /
      ((K : ℝ) + 1)) = _
  rw [Fintype.sum_prod_type]
  simp only [div_eq_mul_inv]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← rawEndDirectionMass_eq_sum_subtype, ← rawEndDirectionMass_eq_sum_subtype]

theorem mixedEdgeWeight_nonneg {K : ℕ} (hK : 0 < K)
    (x y : Fin (K + 1)) (a b direct : Bool)
    (q : MixedEdgeData K x y a b direct) :
    0 ≤ mixedEdgeWeight K x y a b direct q := by
  cases direct
  · exact div_nonneg
      (mul_nonneg (rawEndWeight_nonneg hK q.1.val) (rawEndWeight_nonneg hK q.2.val))
      (by positivity)
  · exact directWordCriticalMass_nonneg hK q.val

theorem mixedEdgeMass_nonneg {K : ℕ} (hK : 0 < K)
    (x y : Fin (K + 1)) (a b direct : Bool) :
    0 ≤ mixedEdgeMass K x y a b direct :=
  Finset.sum_nonneg fun q _ => mixedEdgeWeight_nonneg hK x y a b direct q

/-- One absolute constant works for both literal edge modes. -/
def mixedEdgeColorConstant : ℝ := 2 * Real.exp 32

theorem mixedEdgeColorConstant_pos : 0 < mixedEdgeColorConstant := by
  unfold mixedEdgeColorConstant
  positivity

theorem mixedEdgeColorConstant_nonneg : 0 ≤ mixedEdgeColorConstant :=
  mixedEdgeColorConstant_pos.le

private theorem edgeColorFactor_nonneg (K : ℕ) (a b : Bool) :
    0 ≤ ((K : ℝ) + 1)⁻¹ * (if a then (K : ℝ) + 1 else 1) *
      (if b then (K : ℝ) + 1 else 1) := by
  cases a <;> cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    positivity

/-- The four enumerated direct-code bounds are exactly the common edge
color envelope, with a factor two independent of every parameter. -/
theorem directCodeBound_eq_edgeColorFactor (K : ℕ) (a b : Bool) :
    directCodeBound K a b =
      2 * (((K : ℝ) + 1)⁻¹ * (if a then (K : ℝ) + 1 else 1) *
        (if b then (K : ℝ) + 1 else 1)) := by
  have hM : (K : ℝ) + 1 ≠ 0 := by positivity
  cases a <;> cases b <;> simp only [directCodeBound, Bool.false_eq_true,
    if_false, if_true]
  all_goals field_simp [hM] <;> ring

/-- The exact two-end block sum satisfies the same powers of the endpoint
directions as the direct-chain table. -/
theorem mixedEdgeMass_false_bound {K : ℕ} (hK : 0 < K)
    (x y : Fin (K + 1)) (a b : Bool) :
    mixedEdgeMass K x y a b false ≤
      Real.exp 16 * (((K : ℝ) + 1)⁻¹ * (if a then (K : ℝ) + 1 else 1) *
        (if b then (K : ℝ) + 1 else 1)) := by
  have hM : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hx : x.val ≤ K := Nat.le_of_lt_succ x.isLt
  have hy : y.val ≤ K := Nat.le_of_lt_succ y.isLt
  have hleft : 0 ≤ Real.exp 8 * (if a then (K : ℝ) + 1 else 1) := by
    cases a <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      positivity
  have hprod := mul_le_mul (rawEndDirectionMass_bound hK hx a)
    (rawEndDirectionMass_bound hK hy b) (rawEndDirectionMass_nonneg hK b) hleft
  rw [mixedEdgeMass_false]
  calc
    _ ≤ (Real.exp 8 * (if a then (K : ℝ) + 1 else 1)) *
        (Real.exp 8 * (if b then (K : ℝ) + 1 else 1)) / ((K : ℝ) + 1) :=
      div_le_div_of_nonneg_right hprod hM.le
    _ = _ := by
      rw [show (16 : ℝ) = 8 + 8 by norm_num, Real.exp_add]
      rw [div_eq_mul_inv]
      ring

/-- Uniform color bound for the actual finite direct-word or block-end
sum. Both endpoint signs are read outwards and `true` means decreasing. -/
theorem mixedEdgeMass_bound {K : ℕ} (hK : 0 < K)
    (x y : Fin (K + 1)) (a b direct : Bool) :
    mixedEdgeMass K x y a b direct ≤
      mixedEdgeColorConstant * (((K : ℝ) + 1)⁻¹ *
        (if a then (K : ℝ) + 1 else 1) * (if b then (K : ℝ) + 1 else 1)) := by
  cases direct
  · have he : Real.exp 16 ≤ mixedEdgeColorConstant := by
      calc
        _ ≤ Real.exp 32 := Real.exp_le_exp.mpr (by norm_num)
        _ ≤ _ := by unfold mixedEdgeColorConstant; linarith [Real.exp_pos (32 : ℝ)]
    exact (mixedEdgeMass_false_bound hK x y a b).trans
      (mul_le_mul_of_nonneg_right he (edgeColorFactor_nonneg K a b))
  · rw [mixedEdgeMass_true]
    calc
      _ ≤ Real.exp 32 * directCodeBound K a b :=
        directChainCriticalMass_bound hK x y a b
      _ = _ := by
        rw [directCodeBound_eq_edgeColorFactor]
        unfold mixedEdgeColorConstant
        ring

end
end GinibreProducts.Decorations
