import GinibreProducts.Decorations.TrivalentMass

/-! The actual two-end critical mass with one prescribed pointed corner. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section
open Ribbon.CornerFactors

/-- Both end chains are literal finite end records. The extra multiplier
is the number of tree factors in the prescribed marked corner. -/
def markedBivalentColorMass (K c : ℕ) : ℝ :=
  ∑ a : EndChainData K c, ∑ b : EndChainData K c,
    endChainWeight K c a * endChainWeight K c b *
      (retainedCornerFactor K c (endChainIsDecreasing a) (endChainIsDecreasing b) *
        retainedCornerFactor K c (endChainIsDecreasing b) (endChainIsDecreasing a) *
        (exposed K (retainedCorner c (endChainIsDecreasing a)
          (endChainIsDecreasing b)) : ℝ))

private theorem sum_endChain_pairs (K c : ℕ) (f : Bool → Bool → ℝ) :
    (∑ a : EndChainData K c, ∑ b : EndChainData K c,
      endChainWeight K c a * endChainWeight K c b *
        f (endChainIsDecreasing a) (endChainIsDecreasing b)) =
      decreasingEndMass K c ^ 2 * f true true +
        decreasingEndMass K c * increasingEndMass K c * f true false +
        increasingEndMass K c * decreasingEndMass K c * f false true +
        increasingEndMass K c ^ 2 * f false false := by
  calc
    _ = ∑ a : EndChainData K c, endChainWeight K c a *
        (∑ b : EndChainData K c, endChainWeight K c b *
          f (endChainIsDecreasing a) (endChainIsDecreasing b)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ a : EndChainData K c, endChainWeight K c a *
        (decreasingEndMass K c * f (endChainIsDecreasing a) true +
          increasingEndMass K c * f (endChainIsDecreasing a) false) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [endChainWeight_direction_sum]
    _ = decreasingEndMass K c *
          (decreasingEndMass K c * f true true + increasingEndMass K c * f true false) +
        increasingEndMass K c *
          (decreasingEndMass K c * f false true + increasingEndMass K c * f false false) := by
      exact endChainWeight_direction_sum K c
        (fun a => decreasingEndMass K c * f a true + increasingEndMass K c * f a false)
    _ = _ := by ring

theorem markedBivalentColorMass_four_cases (K c : ℕ) :
    markedBivalentColorMass K c =
      decreasingEndMass K c ^ 2 * retainedCornerFactor K c true true ^ 2 *
        ((K - c + 1 : ℕ) : ℝ) +
      increasingEndMass K c ^ 2 * retainedCornerFactor K c false false ^ 2 *
        ((c + 1 : ℕ) : ℝ) +
      2 * decreasingEndMass K c * increasingEndMass K c * tau K ^ 2 := by
  have h := sum_endChain_pairs K c (fun a b =>
    retainedCornerFactor K c a b * retainedCornerFactor K c b a *
      (exposed K (retainedCorner c a b) : ℝ))
  change markedBivalentColorMass K c = _ at h
  refine h.trans ?_
  simp only [retainedCornerFactor_minus_plus, retainedCornerFactor_plus_minus,
    retainedCorner, exposed]
  push_cast
  ring

/-- A marked bivalent vertex has the same color polynomial as an unmarked
trivalent vertex, after its literal end chains have been summed. -/
theorem markedBivalentColorMass_eq {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) :
    markedBivalentColorMass K c = cubicVertexColorWeight K c := by
  rw [markedBivalentColorMass_four_cases, decreasingEndMass_eq hK hc,
    increasingEndMass_eq hK hc, retainedCornerFactor_minus_minus_critical hK hc,
    retainedCornerFactor_plus_plus, pow_succ (tau K) c]
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hs : tau K ^ c ≠ 0 := pow_ne_zero _ (tau_pos hK).ne'
  have hkp : (K : ℝ) + 1 ≠ 0 := by positivity
  simp only [Nat.cast_add, Nat.cast_sub hc, Nat.cast_one]
  unfold cubicVertexColorWeight
  change ((c : ℝ) * tau K ^ c) ^ 2 *
      ((K : ℝ)⁻¹ * (tau K ^ c)⁻¹) ^ 2 * ((K : ℝ) - c + 1) +
    ((((K : ℝ) - c) / K) * (tau K ^ c * tau K)⁻¹) ^ 2 *
      (tau K ^ c * tau K) ^ 2 * ((c : ℝ) + 1) +
    2 * ((c : ℝ) * tau K ^ c) *
      ((((K : ℝ) - c) / K) * (tau K ^ c * tau K)⁻¹) * tau K ^ 2 = _
  let s : ℝ := tau K ^ c
  change ((c : ℝ) * s) ^ 2 * ((K : ℝ)⁻¹ * s⁻¹) ^ 2 * ((K : ℝ) - c + 1) +
    ((((K : ℝ) - c) / K) * (s * tau K)⁻¹) ^ 2 *
      (s * tau K) ^ 2 * ((c : ℝ) + 1) +
    2 * ((c : ℝ) * s) * ((((K : ℝ) - c) / K) * (s * tau K)⁻¹) *
      tau K ^ 2 = _
  have hs' : s ≠ 0 := hs
  change _ = 1 + 3 * (c : ℝ) * ((K : ℝ) - c) / K
  rw [show tau K = ((K : ℝ) + 1) / K from rfl]
  field_simp [hk, hs', hkp]
  ring

/-- Summing the actual marked degree-two decorations gives the same
universal local factor as a trivalent vertex. -/
theorem markedBivalentColorMass_sum {K : ℕ} (hK : 0 < K) :
    (∑ c : Fin (K + 1), markedBivalentColorMass K c.val) =
      ((K : ℝ) + 1) ^ 2 / 2 := by
  calc
    _ = ∑ c : Fin (K + 1), cubicVertexColorWeight K c.val := by
      apply Finset.sum_congr rfl
      intro c _
      exact markedBivalentColorMass_eq hK (Nat.le_of_lt_succ c.isLt)
    _ = _ := cubic_vertex_color_mass_fin K hK

end
end GinibreProducts.Decorations
