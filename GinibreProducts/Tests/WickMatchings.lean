import GinibreProducts.Pairings.WickEquiv
import GinibreProducts.Tests.Matchings

/-!
# Cardinality checks for the matchings used in Wick's formula

The equivalence with the computable permutation enumeration transfers the
kernel-checked finite counts to the matching structure used by the Wick sum.
-/

set_option autoImplicit false

namespace GinibreProducts.Tests

theorem card_wickPerfectMatching (n : ℕ) :
    Fintype.card (Probability.PerfectMatching (Fin n)) =
      (allPerfectMatchings n).card :=
  (Fintype.card_congr (Pairings.perfectMatchingWickEquiv n)).symm.trans
    (card_perfectMatching n)

theorem wick_matching_count_zero :
    Fintype.card (Probability.PerfectMatching (Fin 0)) = 1 := by
  rw [card_wickPerfectMatching]
  exact matching_count_zero

theorem wick_matching_count_two :
    Fintype.card (Probability.PerfectMatching (Fin 2)) = 1 := by
  rw [card_wickPerfectMatching]
  exact matching_count_two

theorem wick_matching_count_four :
    Fintype.card (Probability.PerfectMatching (Fin 4)) = 3 := by
  rw [card_wickPerfectMatching]
  exact matching_count_four

theorem wick_matching_count_six :
    Fintype.card (Probability.PerfectMatching (Fin 6)) = 15 := by
  rw [card_wickPerfectMatching]
  exact matching_count_six

end GinibreProducts.Tests
