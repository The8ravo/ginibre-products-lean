import GinibreProducts.Ribbon.SuppressionHighCarrier
import GinibreProducts.Ribbon.FlagSuppressionNaturality

/-!
# A common degree-two suppression history in an actual flag chart

Both the local flag splice and its degree-two incidence witnesses pull
back through the same isomorphism. The terminal isomorphism commutes with
the original surviving flag inclusions and preserves endpoint roles.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonSuppressionTransport
noncomputable section

theorem IsDegreeTwoSuppression.reduction
    {F H : FiniteOrientedRibbon} {t : RibbonSuppressionTransport F H}
    (history : t.IsDegreeTwoSuppression) : FlagSuppressionReduction F H := by
  induction history with
  | refl F => exact .refl F
  | suppress F D E hcenter tail _ ih => exact .step D E hcenter ih

/-- Transport the actual local histories, rather than only their numerical
degree and face counts. The final chart retains every original flag. -/
theorem IsDegreeTwoSuppression.transfer
    {B C : FiniteOrientedRibbon} {t : RibbonSuppressionTransport B C}
    (history : t.IsDegreeTwoSuppression) :
    ∀ (A : FiniteOrientedRibbon) (e : FlagIso A.map B.map),
      (∀ f, B.orientation.endpoint (e.equiv f) = A.orientation.endpoint f) →
      ∃ D : FiniteOrientedRibbon, ∃ u : RibbonSuppressionTransport A D,
        u.IsDegreeTwoSuppression ∧ ∃ d : FlagIso D.map C.map,
          (∀ f, C.orientation.endpoint (d.equiv f) = D.orientation.endpoint f) ∧
          ∀ f, e.equiv (u.inclusion f) = t.inclusion (d.equiv f) := by
  induction history with
  | refl B =>
    intro A e hO
    exact ⟨A, RibbonSuppressionTransport.refl A,
      IsDegreeTwoSuppression.refl A, e, hO, fun _ => rfl⟩
  | suppress B L E hcenter tail history ih =>
    intro A e hO
    let L' := e.pullSuppressionData L
    let E' := e.pullSuppressionIncidence E
    have hcenter' : ∀ f, L'.center f ↔
        (Quotient.mk A.map.vertexSetoid f : A.map.Vertex) = E'.center :=
      e.pullSuppressionIncidence_center L E hcenter
    let e' : FlagIso (A.suppress L').map (B.suppress L).map :=
      e.pullSuppressionFlagIso L
    have hO' : ∀ f,
        (B.suppress L).orientation.endpoint (e'.equiv f) =
          (A.suppress L').orientation.endpoint f := by
      intro f
      exact hO f.val
    obtain ⟨D, u, hu, d, hd, hinc⟩ := ih (A.suppress L') e' hO'
    refine ⟨D, (A.suppressionTransport L').trans u,
      IsDegreeTwoSuppression.suppress A L' E' hcenter' u hu, d, hd, ?_⟩
    intro f
    exact congrArg Subtype.val (hinc f)

end
end GinibreProducts.Ribbon.RibbonSuppressionTransport
