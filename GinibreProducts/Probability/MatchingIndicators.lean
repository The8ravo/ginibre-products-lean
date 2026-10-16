import GinibreProducts.Probability.RealWick

/-! Real Wick weights as equality-constraint indicators.
The ordering selects exactly one representative of every matched pair.
All pairings are permitted; the only constraint is equality of coordinates. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Probability
noncomputable section

/-- A finite product of zero-one indicators is the indicator of their conjunction. -/
theorem prod_indicator_eq_ite_forall
    {I R : Type*} [Fintype I] [CommMonoidWithZero R]
    (p : I → Prop) [DecidablePred p] :
    (∏ i : I, if p i then (1 : R) else 0) =
      if ∀ i, p i then (1 : R) else 0 := by
  classical
  by_cases h : ∀ i, p i
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i _
    exact if_pos (h i)
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The two slots of a pair are distinct, so exactly one is smaller. -/
theorem matching_pair_order
    {Slot : Type*} [LinearOrder Slot] (M : PerfectMatching Slot) (t : Slot) :
    (t < M.partner t ∨ M.partner t < t) ∧
      ¬(t < M.partner t ∧ M.partner t < t) := by
  refine ⟨lt_or_gt_of_ne (M.no_fixed t).symm, ?_⟩
  exact fun h => lt_asymm h.1 h.2

/-- Every pair has exactly one slot selected by the strict-order product. -/
theorem existsUnique_matching_lower_representative
    {Slot : Type*} [LinearOrder Slot] (M : PerfectMatching Slot) (t : Slot) :
    ∃! r : Slot, r < M.partner r ∧ (r = t ∨ r = M.partner t) := by
  by_cases h : t < M.partner t
  · refine ⟨t, ⟨h, Or.inl rfl⟩, ?_⟩
    intro r hr
    rcases hr.2 with hrt | hrp
    · exact hrt
    · subst r
      have hrev : M.partner t < t := by
        simpa only [M.involutive t] using hr.1
      exact (lt_asymm h hrev).elim
  · have hrev : M.partner t < t :=
      lt_of_le_of_ne (le_of_not_gt h) (M.no_fixed t)
    refine ⟨M.partner t, ⟨?_, Or.inr rfl⟩, ?_⟩
    · simpa only [M.involutive t] using hrev
    · intro r hr
      rcases hr.2 with hrt | hrp
      · subst r
        exact (h hr.1).elim
      · exact hrp

/-- Checking equality at the selected slot checks equality at both slots
of every pair, including pairs with either orientation in a trace word. -/
theorem matchingConstraints_iff_lower
    {Coord Slot : Type*} [LinearOrder Slot] (c : Slot → Coord)
    (M : PerfectMatching Slot) :
    (∀ t, c t = c (M.partner t)) ↔
      ∀ t, t < M.partner t → c t = c (M.partner t) := by
  constructor
  · intro h t _
    exact h t
  · intro h t
    by_cases ht : t < M.partner t
    · exact h t ht
    · have hrev : M.partner t < t :=
        lt_of_le_of_ne (le_of_not_gt ht) (M.no_fixed t)
      have hc := h (M.partner t) (by simpa only [M.involutive t] using hrev)
      rw [M.involutive t] at hc
      exact hc.symm

/-- The order-selected Wick product is precisely the indicator that every
paired coordinate label agrees. This is the equality constraint used when
summing matrix indices. -/
theorem realCoordinateMatchingWeight_eq_indicator
    {Coord Slot : Type*} [DecidableEq Coord] [Fintype Slot] [LinearOrder Slot]
    (c : Slot → Coord) (M : PerfectMatching Slot) :
    realCoordinateMatchingWeight c M =
      if ∀ t, c t = c (M.partner t) then (1 : ℝ) else 0 := by
  classical
  let p : Slot → Prop := fun t => t < M.partner t → c t = c (M.partner t)
  have hterm (t : Slot) :
      (if t < M.partner t then
        (if c t = c (M.partner t) then (1 : ℝ) else 0) else 1) =
        if p t then (1 : ℝ) else 0 := by
    by_cases ht : t < M.partner t <;> simp [p, ht]
  have hprod : realCoordinateMatchingWeight c M =
      ∏ t : Slot, if p t then (1 : ℝ) else 0 := by
    unfold realCoordinateMatchingWeight
    exact Finset.prod_congr rfl (fun t _ => hterm t)
  rw [hprod, prod_indicator_eq_ite_forall]
  have hp : (∀ t, p t) ↔ ∀ t, c t = c (M.partner t) :=
    (matchingConstraints_iff_lower c M).symm
  simp only [hp]

/-- The same constraint can be expressed without choosing an order.
Although both slots occur here, each factor is an idempotent indicator. -/
theorem realCoordinateMatchingWeight_eq_full_product
    {Coord Slot : Type*} [DecidableEq Coord] [Fintype Slot] [LinearOrder Slot]
    (c : Slot → Coord) (M : PerfectMatching Slot) :
    realCoordinateMatchingWeight c M =
      ∏ t : Slot, if c t = c (M.partner t) then (1 : ℝ) else 0 := by
  rw [realCoordinateMatchingWeight_eq_indicator, prod_indicator_eq_ite_forall]

theorem realCoordinateMatchingWeight_nonneg
    {Coord Slot : Type*} [DecidableEq Coord] [Fintype Slot] [LinearOrder Slot]
    (c : Slot → Coord) (M : PerfectMatching Slot) :
    0 ≤ realCoordinateMatchingWeight c M := by
  rw [realCoordinateMatchingWeight_eq_indicator]
  split_ifs <;> norm_num

theorem realCoordinateMatchingWeight_eq_one_iff
    {Coord Slot : Type*} [DecidableEq Coord] [Fintype Slot] [LinearOrder Slot]
    (c : Slot → Coord) (M : PerfectMatching Slot) :
    realCoordinateMatchingWeight c M = 1 ↔ ∀ t, c t = c (M.partner t) := by
  rw [realCoordinateMatchingWeight_eq_indicator]
  by_cases h : ∀ t, c t = c (M.partner t)
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    exact ⟨fun hzero => (zero_ne_one hzero).elim, fun hall => (h hall).elim⟩

theorem realCoordinateMatchingWeight_eq_zero_iff
    {Coord Slot : Type*} [DecidableEq Coord] [Fintype Slot] [LinearOrder Slot]
    (c : Slot → Coord) (M : PerfectMatching Slot) :
    realCoordinateMatchingWeight c M = 0 ↔ ¬ ∀ t, c t = c (M.partner t) := by
  rw [realCoordinateMatchingWeight_eq_indicator]
  by_cases h : ∀ t, c t = c (M.partner t)
  · rw [if_pos h]
    exact ⟨fun hone => (one_ne_zero hone).elim, fun hnot => (hnot h).elim⟩
  · rw [if_neg h]
    exact ⟨fun _ => h, fun _ => rfl⟩

/-- Changing the auxiliary slot order leaves every real matching weight
unchanged. No trace-edge orientation restriction is introduced. -/
theorem realCoordinateMatchingWeight_order_independent
    {Coord Slot : Type*} [DecidableEq Coord] [Fintype Slot]
    (o₁ o₂ : LinearOrder Slot) (c : Slot → Coord) (M : PerfectMatching Slot) :
    @realCoordinateMatchingWeight Coord Slot _ _ o₁ c M =
      @realCoordinateMatchingWeight Coord Slot _ _ o₂ c M := by
  exact (@realCoordinateMatchingWeight_eq_indicator Coord Slot _ _ o₁ c M).trans
    (@realCoordinateMatchingWeight_eq_indicator Coord Slot _ _ o₂ c M).symm

end
end GinibreProducts.Probability
