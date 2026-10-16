import GinibreProducts.Probability.RealWick

/-! Equality constraints for the layer and matrix indices in real Wick sums. -/

set_option autoImplicit false

namespace GinibreProducts.Probability
noncomputable section

/-- A pair of labels agrees exactly when both of its coordinates agree. -/
theorem pairCoordinateMatchingConstraints_iff
    {First Second Slot : Type*}
    (c : Slot → First × Second) (M : PerfectMatching Slot) :
    (∀ t, c t = c (M.partner t)) ↔
      (∀ t, (c t).1 = (c (M.partner t)).1) ∧
      (∀ t, (c t).2 = (c (M.partner t)).2) := by
  constructor
  · intro h
    exact ⟨fun t => congrArg Prod.fst (h t),
      fun t => congrArg Prod.snd (h t)⟩
  · rintro ⟨hfirst, hsecond⟩ t
    exact Prod.ext (hfirst t) (hsecond t)

/-- An entry label consists of its layer, row, and column.  Its matching
constraints split into the three corresponding families of equalities. -/
theorem tripleCoordinateMatchingConstraints_iff
    {Layer Row Column Slot : Type*}
    (c : Slot → Layer × Row × Column) (M : PerfectMatching Slot) :
    (∀ t, c t = c (M.partner t)) ↔
      (∀ t, (c t).1 = (c (M.partner t)).1) ∧
      (∀ t, (c t).2.1 = (c (M.partner t)).2.1) ∧
      (∀ t, (c t).2.2 = (c (M.partner t)).2.2) := by
  constructor
  · intro h
    refine ⟨fun t => congrArg Prod.fst (h t), ?_, ?_⟩
    · intro t
      exact congrArg (fun x : Layer × Row × Column => x.2.1) (h t)
    · intro t
      exact congrArg (fun x : Layer × Row × Column => x.2.2) (h t)
  · rintro ⟨hlayer, hrow, hcolumn⟩ t
    exact Prod.ext (hlayer t) (Prod.ext (hrow t) (hcolumn t))

/-- The indicator weight of a product label factors over its coordinates. -/
theorem realCoordinateMatchingWeight_prod
    {First Second Slot : Type*}
    [DecidableEq First] [DecidableEq Second]
    [Fintype Slot] [LinearOrder Slot]
    (first : Slot → First) (second : Slot → Second)
    (M : PerfectMatching Slot) :
    realCoordinateMatchingWeight (fun t => (first t, second t)) M =
      realCoordinateMatchingWeight first M *
        realCoordinateMatchingWeight second M := by
  unfold realCoordinateMatchingWeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  by_cases hord : t < M.partner t
  · by_cases hfirst : first t = first (M.partner t) <;>
      by_cases hsecond : second t = second (M.partner t) <;>
      simp [hord, hfirst, hsecond]
  · simp [hord]

/-- The real Wick weight factors into its layer, row, and column weights. -/
theorem realCoordinateMatchingWeight_triple
    {Layer Row Column Slot : Type*}
    [DecidableEq Layer] [DecidableEq Row] [DecidableEq Column]
    [Fintype Slot] [LinearOrder Slot]
    (c : Slot → Layer × Row × Column) (M : PerfectMatching Slot) :
    realCoordinateMatchingWeight c M =
      realCoordinateMatchingWeight (fun t => (c t).1) M *
        realCoordinateMatchingWeight (fun t => (c t).2.1) M *
          realCoordinateMatchingWeight (fun t => (c t).2.2) M := by
  change realCoordinateMatchingWeight
      (fun t => ((c t).1, ((c t).2.1, (c t).2.2))) M = _
  rw [realCoordinateMatchingWeight_prod, realCoordinateMatchingWeight_prod,
    ← mul_assoc]

end
end GinibreProducts.Probability
