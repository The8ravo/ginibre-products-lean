import GinibreProducts.Decorations.PairEndpoints

/-! Each partner orbit has two sides in the actual flag quotient. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.MarkedSideIncidence
noncomputable section

variable {Dart : Type} (P : VertexPresentation.Data Dart)

/-- The two side occurrences over an actual partner orbit. -/
def sideOfPair (p : P.Pair × Bool) : P.flagMap.Side :=
  Quotient.mk P.flagMap.sideSetoid (P.pairRep p.1, p.2)

theorem sideOfPair_injective : Function.Injective (sideOfPair P) := by
  rintro ⟨e, a⟩ ⟨f, b⟩ h
  have hr := Quotient.exact h
  change (P.pairRep e, a) = (P.pairRep f, b) ∨
    P.edgeMove (P.pairRep e, a) = (P.pairRep f, b) at hr
  rcases hr with hr | hr
  · have hef : e = f := by
      simpa only [VertexPresentation.Data.pairOfDart_pairRep] using
        congrArg P.pairOfDart (congrArg Prod.fst hr)
    have hab : a = b := congrArg (fun z : Dart × Bool => z.2) hr
    exact Prod.ext hef hab
  · have hrep : P.partner (P.pairRep e) = P.pairRep f := congrArg Prod.fst hr
    have hef : e = f := by
      simpa only [VertexPresentation.Data.pairOfDart_partner,
        VertexPresentation.Data.pairOfDart_pairRep] using congrArg P.pairOfDart hrep
    subst f
    exact False.elim (P.partner_free (P.pairRep e) hrep)

theorem sideOfPair_surjective : Function.Surjective (sideOfPair P) := by
  intro q
  refine Quotient.inductionOn q ?_
  rintro ⟨d, b⟩
  obtain ⟨⟨e, a⟩, hd⟩ := P.pairEndpoint_surjective d
  cases a with
  | false =>
      refine ⟨(e, b), ?_⟩
      change P.pairRep e = d at hd
      subst d
      rfl
  | true =>
      refine ⟨(e, Bool.xor b (P.twist (P.pairRep e))), ?_⟩
      change P.partner (P.pairRep e) = d at hd
      subst d
      apply Quotient.sound
      apply Or.inr
      change (P.partner (P.pairRep e),
        Bool.xor (Bool.xor b (P.twist (P.pairRep e))) (P.twist (P.pairRep e))) =
          (P.partner (P.pairRep e), b)
      cases b <;> cases P.twist (P.pairRep e) <;> rfl

/-- A literal bijection with the actual side quotient; no side chart is
assumed. The Boolean is a side coordinate at the chosen orbit representative. -/
def sideEquiv : P.Pair × Bool ≃ P.flagMap.Side :=
  Equiv.ofBijective (sideOfPair P)
    ⟨sideOfPair_injective P, sideOfPair_surjective P⟩

@[simp] theorem sideEquiv_apply (e : P.Pair) (b : Bool) :
    sideEquiv P (e, b) =
      Quotient.mk P.flagMap.sideSetoid (P.pairRep e, b) := rfl

@[simp] theorem sideEquiv_edge (p : P.Pair × Bool) :
    P.edgeEquiv (P.flagMap.sideEdge (sideEquiv P p)) = p.1 := by
  rcases p with ⟨e, b⟩
  change P.pairOfDart (P.pairRep e) = e
  exact P.pairOfDart_pairRep e

end
end GinibreProducts.Ribbon.MarkedSideIncidence
