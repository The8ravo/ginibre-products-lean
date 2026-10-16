import GinibreProducts.Ribbon.SuppressionFirstReturn

/-! # Every flag omitted by an actual suppression belongs to a square

The original corner and strip moves are retained at every local step.
Consequently a flag removed later still satisfies its original square
algebra. This is derived from the same strict history, without a supplied
degree or chain premise.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonSuppressionTransport

variable {F H : FiniteOrientedRibbon}

theorem IsSuppression.commute12_of_not_range
    {t : RibbonSuppressionTransport F H} (ht : t.IsSuppression)
    (f : F.Flag) (hf : f ∉ Set.range t.inclusion) :
    F.map.r1 (F.map.r2 f) = F.map.r2 (F.map.r1 f) := by
  induction ht with
  | refl F => exact (hf ⟨f, rfl⟩).elim
  | suppress F D tail _ ih =>
    by_cases hc : D.center f
    · exact D.commute12 f hc
    · let g : D.Alive := ⟨f, hc⟩
      have hg : g ∉ Set.range tail.inclusion := by
        rintro ⟨x, hx⟩
        exact hf ⟨x, congrArg Subtype.val hx⟩
      exact congrArg Subtype.val (ih g hg)

theorem IsSuppression.separated12_of_not_range
    {t : RibbonSuppressionTransport F H} (ht : t.IsSuppression)
    (f : F.Flag) (hf : f ∉ Set.range t.inclusion) : F.map.r1 f ≠ F.map.r2 f := by
  induction ht with
  | refl F => exact (hf ⟨f, rfl⟩).elim
  | suppress F D tail _ ih =>
    by_cases hc : D.center f
    · exact D.separated12 f hc
    · let g : D.Alive := ⟨f, hc⟩
      have hg : g ∉ Set.range tail.inclusion := by
        rintro ⟨x, hx⟩
        exact hf ⟨x, congrArg Subtype.val hx⟩
      intro he
      exact ih g hg (Subtype.ext he)

end GinibreProducts.Ribbon.RibbonSuppressionTransport
