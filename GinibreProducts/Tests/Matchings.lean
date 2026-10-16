import GinibreProducts.Pairings.Basic

/-! Kernel-checked finite enumeration tests for labelled perfect matchings. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace GinibreProducts.Tests

theorem matching_count_zero : (allPerfectMatchings 0).card = 1 := by decide

theorem matching_count_two : (allPerfectMatchings 2).card = 1 := by decide

theorem matching_count_four : (allPerfectMatchings 4).card = 3 := by decide

theorem matching_count_six : (allPerfectMatchings 6).card = 15 := by decide

theorem card_perfectMatching_two : Fintype.card (PerfectMatching 2) = 1 := by
  rw [card_perfectMatching]
  exact matching_count_two

theorem card_perfectMatching_four : Fintype.card (PerfectMatching 4) = 3 := by
  rw [card_perfectMatching]
  exact matching_count_four

theorem card_perfectMatching_six : Fintype.card (PerfectMatching 6) = 15 := by
  rw [card_perfectMatching]
  exact matching_count_six

end GinibreProducts.Tests
