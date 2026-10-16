import GinibreProducts.Decorations.SideFiniteFactors
import GinibreProducts.Series.ChainMatrix

/-!
# Actual lower colors and the reversed chain indices

The lower color `i` is indexed by `K - i - 1` in the chain matrix.
The block kernel below sums the literal interior corner products over
all admissible upper colors.  Its matrix identity is polynomial, before
specializing either side variable or either tree factor.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations

noncomputable section
attribute [local instance] Classical.propDecidable
open Ribbon.CornerFactors

/-- Reversal of the actual lower colors `0, ..., K-1`. -/
def lowerColorChainEquiv (K : ℕ) : Fin K ≃ Fin K where
  toFun i := ⟨K - i.val - 1, by have hi := i.isLt; omega⟩
  invFun i := ⟨K - i.val - 1, by have hi := i.isLt; omega⟩
  left_inv i := by apply Fin.ext; have hi := i.isLt; simp only; omega
  right_inv i := by apply Fin.ext; have hi := i.isLt; simp only; omega

@[simp] theorem lowerColorChainEquiv_val {K : ℕ} (i : Fin K) :
    (lowerColorChainEquiv K i).val = K - i.val - 1 := rfl

theorem lowerColorChainEquiv_one_based {K : ℕ} (i : Fin K) :
    (lowerColorChainEquiv K i).val + 1 = K - i.val := by
  have hi := i.isLt
  simp only [lowerColorChainEquiv_val]
  omega

theorem lowerColorChainEquiv_turning_exponent {K : ℕ} (i : Fin K) :
    K - (lowerColorChainEquiv K i).val = i.val + 1 := by
  have hi := i.isLt
  simp only [lowerColorChainEquiv_val]
  omega

/-- The upper turn of a genuine block is above both lower endpoints. -/
abbrev LiteralBlockUpper (K : ℕ) (i k : Fin K) :=
  {j : Fin (K + 1) // i.val < j.val ∧ k.val < j.val}

/-- Enumerate each actual upper color once, in decreasing order. -/
def literalBlockUpperEquiv {K : ℕ} (i k : Fin K) :
    LiteralBlockUpper K i k ≃ Fin (K - max i.val k.val) where
  toFun j := ⟨K - j.val.val, by
    have hj := j.val.isLt
    have hij := j.property.1
    have hkj := j.property.2
    omega⟩
  invFun t := ⟨⟨K - t.val, by omega⟩, by
    have ht := t.isLt
    change i.val < K - t.val ∧ k.val < K - t.val
    constructor <;> omega⟩
  left_inv j := by
    apply Subtype.ext
    apply Fin.ext
    have hj := j.val.isLt
    simp only
    omega
  right_inv t := by
    apply Fin.ext
    have ht := t.isLt
    simp only
    omega

@[simp] theorem literalBlockUpperEquiv_symm_val {K : ℕ} (i k : Fin K)
    (t : Fin (K - max i.val k.val)) :
    ((literalBlockUpperEquiv i k).symm t).val.val = K - t.val := rfl

section Polynomial

variable {R : Type*} [CommRing R]

private theorem sum_literalBlockUpper {K : ℕ} (i k : Fin K) (F : ℕ → R) :
    (∑ j : LiteralBlockUpper K i k, F j.val.val) =
      ∑ t : Fin (K - max i.val k.val), F (K - t.val) := by
  apply Fintype.sum_equiv (literalBlockUpperEquiv i k)
  intro j
  change F j.val.val = F (K - (K - j.val.val))
  have hj := j.val.isLt
  have he : K - (K - j.val.val) = j.val.val := by omega
  rw [he]

/-- Sum of the actual two-side interior products, with no endpoint corner. -/
def literalBlockKernel {K : ℕ} (i k : Fin K) (u v f g : R) : R :=
  ∑ j : LiteralBlockUpper K i k,
    pieceFactor K u v f g (blockCorners i.val j.val.val k.val)

/-- The literal block sum is the reversed entry used in the formal
geometric chain construction.  Both independent side factors are kept. -/
theorem literalBlockKernel_eq_chainBlockMatrix {K : ℕ} (i k : Fin K)
    (u v f g : R) :
    literalBlockKernel i k u v f g =
      chainBlockMatrix K (u * v) (f * g)
        (lowerColorChainEquiv K i) (lowerColorChainEquiv K k) := by
  have hi := i.isLt
  have hk := k.isLt
  have hmin : min (K - i.val - 1) (K - k.val - 1) + 1 =
      K - max i.val k.val := by omega
  unfold literalBlockKernel
  calc
    _ = ∑ t : Fin (K - max i.val k.val),
        pieceFactor K u v f g (blockCorners i.val (K - t.val) k.val) :=
      sum_literalBlockUpper i k
        (fun j => pieceFactor K u v f g (blockCorners i.val j k.val))
    _ = ∑ t ∈ Finset.range (K - max i.val k.val),
        pieceFactor K u v f g (blockCorners i.val (K - t) k.val) :=
      Fin.sum_univ_eq_sum_range
        (fun t => pieceFactor K u v f g (blockCorners i.val (K - t) k.val))
        (K - max i.val k.val)
    _ = _ := by
      unfold chainBlockMatrix chainBlockEntry
      simp only [lowerColorChainEquiv_val, thetaLower, hmin,
        Finset.mul_sum, one_pow, mul_one]
      apply Finset.sum_congr rfl
      intro t ht
      have ht' := Finset.mem_range.mp ht
      have hij : i.val < K - t := by omega
      have hkj : k.val < K - t := by omega
      rw [block_factor hij hkj (Nat.sub_le K t), mul_assoc (u * v), ← pow_add]
      apply congrArg (fun n : ℕ => (u * v) * (f * g) ^ n)
      omega

/-- The lower-turn corner belongs between successive blocks.  Under the
same reversed indexing it is precisely the turning diagonal entry. -/
theorem literalLowerTurn_eq_chainTurningMatrix {K : ℕ} (i : Fin K)
    (u v f g : R) :
    pairFactor K u v f g ⟨i.val, .lower⟩ =
      chainTurningMatrix K (f * g)
        (lowerColorChainEquiv K i) (lowerColorChainEquiv K i) := by
  simp only [pairFactor, upperIndicator, exposed, pow_zero, one_mul,
    chainTurningMatrix, Matrix.diagonal_apply_eq,
    lowerColorChainEquiv_turning_exponent]

end Polynomial

/-- The terminal lower color of a literal end is an actual chain index. -/
def endChainTerminalFin {K c : ℕ} (hc : c ≤ K) (e : EndChainData K c) : Fin K :=
  ⟨endChainTerminalColor e, endChainTerminalColor_lt hc e⟩

/-- The endpoint mass used in the finite end sum is the mass at its
actual terminal lower color in the reversed chain matrix. -/
theorem terminalLowerMass_eq_reversed_endpoint {K : ℕ} (i : Fin K) :
    terminalLowerMass K i.val = endpointMass K (lowerColorChainEquiv K i) := by
  unfold terminalLowerMass endpointMass
  rw [lowerColorChainEquiv_one_based]

theorem endChainWeight_eq_reversed_endpoint {K c : ℕ} (hc : c ≤ K)
    (e : EndChainData K c) :
    endChainWeight K c e =
      pieceFactor K (rho K) (rho K) (tau K) (tau K) (endChainCorners e) *
        endpointMass K (lowerColorChainEquiv K (endChainTerminalFin hc e)) := by
  rw [endChainWeight_eq_corner_product]
  exact congrArg (fun a : ℝ =>
    pieceFactor K (rho K) (rho K) (tau K) (tau K) (endChainCorners e) * a)
    (terminalLowerMass_eq_reversed_endpoint (endChainTerminalFin hc e))

end
end GinibreProducts.Decorations
