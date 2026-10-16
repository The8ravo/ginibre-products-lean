import GinibreProducts.Tails.AlternatingCycles
import GinibreProducts.Tails.MatchingPolynomial

/-!
# Exact alternating-cycle matching row

The row of the real matching polynomial associated with a fixed reference
pairing is computed by adjoining one reference edge.  A candidate pairing
either shares that edge (one new alternating cycle) or inserts the two new
slots into an old candidate edge (the same alternating-cycle count).  This
gives the factor `1 + 2p X` for a reference with `p` old pairs.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Tails
noncomputable section

open Probability
open Probability.WickMatching
open Polynomial

variable {S : Type*} [Fintype S]

private theorem rowExponent_addPair (p : ℕ) (η π : PerfectMatching S) :
    p + 1 - alternatingCycleCount (addPair η) (addPair π) =
      p - alternatingCycleCount η π := by
  rw [alternatingCycleCount_addPair]
  omega

private theorem rowExponent_insertAt (p : ℕ) (η π : PerfectMatching S)
    (x : S) (hcard : Fintype.card S = 2 * p) :
    p + 1 - alternatingCycleCount (addPair η) (insertAt π x) =
      (p - alternatingCycleCount η π) + 1 := by
  rw [alternatingCycleCount_insertAt]
  have hle := alternatingCycleCount_le_pairs η π p hcard
  omega

private theorem rowInnerSum (p : ℕ) (η π : PerfectMatching S) :
    (∑ _x : S, (X : ℝ[X]) ^
      ((p - alternatingCycleCount η π) + 1)) =
      C (Fintype.card S : ℝ) * X *
        X ^ (p - alternatingCycleCount η π) := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
  simp [map_natCast, mul_assoc, mul_comm]

/-- Exact row recurrence for any fixed reference matching on `2p` slots. -/
theorem matchingRowPolynomial_succ (p : ℕ) (η : PerfectMatching S)
    (hcard : Fintype.card S = 2 * p) :
    matchingRowPolynomial (p + 1) (addPair η) =
      (1 + C (2 * (p : ℝ)) * X) * matchingRowPolynomial p η := by
  classical
  let e := matchingInsertionEquiv S
  have hleft (π : PerfectMatching S) :
      p + 1 - alternatingCycleCount (addPair η)
          (e.symm (Sum.inl π)) =
        p - alternatingCycleCount η π := by
    change p + 1 - alternatingCycleCount (addPair η)
      ((matchingInsertionEquiv S).symm (Sum.inl π)) = _
    rw [matchingInsertionEquiv_symm_inl]
    exact rowExponent_addPair p η π
  have hright (π : PerfectMatching S) (x : S) :
      p + 1 - alternatingCycleCount (addPair η)
          (e.symm (Sum.inr (π, x))) =
        (p - alternatingCycleCount η π) + 1 := by
    change p + 1 - alternatingCycleCount (addPair η)
      ((matchingInsertionEquiv S).symm (Sum.inr (π, x))) = _
    rw [matchingInsertionEquiv_symm_inr]
    exact rowExponent_insertAt p η π x hcard
  have hreindex :
      (∑ M : PerfectMatching (Option (Option S)),
          (X : ℝ[X]) ^
            (p + 1 - alternatingCycleCount (addPair η) M)) =
        ∑ q : PerfectMatching S ⊕ (PerfectMatching S × S),
          (X : ℝ[X]) ^
            (p + 1 - alternatingCycleCount (addPair η) (e.symm q)) := by
    exact Fintype.sum_equiv e
      (fun M => (X : ℝ[X]) ^
        (p + 1 - alternatingCycleCount (addPair η) M))
      (fun q => (X : ℝ[X]) ^
        (p + 1 - alternatingCycleCount (addPair η) (e.symm q)))
      (by intro M; simp)
  calc
    matchingRowPolynomial (p + 1) (addPair η) =
        ∑ M : PerfectMatching (Option (Option S)),
          (X : ℝ[X]) ^
            (p + 1 - alternatingCycleCount (addPair η) M) := rfl
    _ = ∑ q : PerfectMatching S ⊕ (PerfectMatching S × S),
          (X : ℝ[X]) ^
            (p + 1 - alternatingCycleCount (addPair η) (e.symm q)) :=
      hreindex
    _ = (∑ π : PerfectMatching S,
          (X : ℝ[X]) ^ (p - alternatingCycleCount η π)) +
        ∑ π : PerfectMatching S, ∑ _x : S,
          (X : ℝ[X]) ^
            ((p - alternatingCycleCount η π) + 1) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      congr 1
      · apply Finset.sum_congr rfl
        intro π _
        rw [hleft]
      · apply Finset.sum_congr rfl
        intro π _
        apply Finset.sum_congr rfl
        intro x _
        rw [hright]
    _ = matchingRowPolynomial p η +
          C (Fintype.card S : ℝ) * X * matchingRowPolynomial p η := by
      unfold matchingRowPolynomial
      congr 1
      calc
        (∑ π : PerfectMatching S, ∑ _x : S,
            (X : ℝ[X]) ^
              ((p - alternatingCycleCount η π) + 1)) =
            ∑ π : PerfectMatching S,
              C (Fintype.card S : ℝ) * X *
                X ^ (p - alternatingCycleCount η π) := by
          apply Finset.sum_congr rfl
          intro π _
          exact rowInnerSum p η π
        _ = C (Fintype.card S : ℝ) * X *
            ∑ π : PerfectMatching S,
              (X : ℝ[X]) ^ (p - alternatingCycleCount η π) := by
          simp only [mul_assoc, Finset.mul_sum]
    _ = (1 + C (2 * (p : ℝ)) * X) *
          matchingRowPolynomial p η := by
      rw [hcard]
      simp only [Nat.cast_mul]
      ring

/-- There is one matching on the empty set; its row polynomial is one. -/
theorem canonicalMatchingRowPolynomial_zero :
    canonicalMatchingRowPolynomial 0 = 1 := by
  classical
  letI : Subsingleton (PerfectMatching (Fin 0)) :=
    ⟨fun M N => perfectMatching_ext (fun x => Fin.elim0 x)⟩
  change (∑ π : PerfectMatching (Fin 0),
    (X : ℝ[X]) ^ (0 - alternatingCycleCount emptyMatching π)) = 1
  rw [Fintype.sum_subsingleton _ emptyMatching]
  simp

/-- The matching row is exactly the manuscript's product
`∏_{j=0}^{p-1} (1 + 2jX)`. -/
theorem canonicalMatchingRowPolynomial_eq_matchingPolynomial (p : ℕ) :
    canonicalMatchingRowPolynomial p = matchingPolynomial p := by
  induction p with
  | zero =>
      rw [canonicalMatchingRowPolynomial_zero, matchingPolynomial_zero]
  | succ p ih =>
      calc
        canonicalMatchingRowPolynomial (p + 1) =
            (1 + C (2 * (p : ℝ)) * X) *
              canonicalMatchingRowPolynomial p := by
          change matchingRowPolynomial (p + 1)
              (addPair (canonicalReferenceMatching p)) =
            (1 + C (2 * (p : ℝ)) * X) *
              matchingRowPolynomial p (canonicalReferenceMatching p)
          exact matchingRowPolynomial_succ p
            (canonicalReferenceMatching p) (card_canonicalPairSlots p)
        _ = matchingPolynomial (p + 1) := by
          rw [ih, matchingPolynomial_succ]

end
end GinibreProducts.Tails
