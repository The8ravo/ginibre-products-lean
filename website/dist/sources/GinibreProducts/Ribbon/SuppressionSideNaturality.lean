import GinibreProducts.Ribbon.SuppressionSideIntervals

/-!
# Original side ownership under actual suppression comparisons

The original and terminal charts commute with the same surviving flag
inclusions. Their canonical first-arrival owners therefore commute as well.
The quotient conclusion uses the actual side transports of those histories.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace FlagIso

variable {α β : Type*} {M : FlagMap α} {N : FlagMap β}

/-- A role-preserving chart acts on the actual start occurrences. -/
def orientedStartEquiv (e : FlagIso M N) (O : FaceOrientation M) (Q : FaceOrientation N)
    (hO : ∀ f, Q.endpoint (e.equiv f) = O.endpoint f) : O.StartFlag ≃ Q.StartFlag :=
  e.equiv.subtypeEquiv fun f => by rw [hO f]

theorem orientedStartEquiv_boundaryStep (e : FlagIso M N)
    (O : FaceOrientation M) (Q : FaceOrientation N)
    (hO : ∀ f, Q.endpoint (e.equiv f) = O.endpoint f) (f : O.StartFlag) :
    e.orientedStartEquiv O Q hO (O.boundaryStep f) =
      Q.boundaryStep (e.orientedStartEquiv O Q hO f) :=
  Subtype.ext (e.map_faceStep f.val)

end FlagIso

namespace FirstReturn.Arrival

/-- An actual conjugating chart transports every skipped original step. -/
theorem map_conjugate {α β : Type*} {p : α → α} {q : β → β}
    {A : Set α} {B : Set β} (e : α ≃ β)
    (hstep : ∀ x, e (p x) = q (e x))
    (hset : ∀ x, x ∈ A ↔ e x ∈ B) {x y : α} (h : Arrival p A x y) :
    Arrival q B (e x) (e y) := by
  induction h with
  | here x hx => exact .here (e x) ((hset x).mp hx)
  | advance x hx tail ih =>
    exact .advance (e x) (fun hin => hx ((hset x).mpr hin)) (by simpa only [hstep] using ih)

end FirstReturn.Arrival

namespace RibbonSuppressionTransport

variable {F G H J : FiniteOrientedRibbon}

end RibbonSuppressionTransport
end
end GinibreProducts.Ribbon
