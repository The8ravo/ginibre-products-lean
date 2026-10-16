import GinibreProducts.Ribbon.TraceWordReconstruction

/-!
# Literal occurrence transport of trace-word charts

A bijection of individual occurrences transports the chart without
changing its target trace positions. Actual successor, color, transpose
and partner naturality then preserve the decoded matching exactly.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceWordChart
noncomputable section

variable {α β : Type*} {s K : ℕ} {n : Fin s → ℕ}
    {Q : SignedPairing β} {q : Equiv.Perm β} {d : β → Fin K}

def reindex (C : TraceWordChart Q q K d n) (e : α ≃ β)
    (P : SignedPairing α) (p : Equiv.Perm α) (color : α → Fin K)
    (hnext : ∀ a, e (p a) = q (e a))
    (hcolor : ∀ a, color a = d (e a))
    (hsign : ∀ a, P.transpose a = Q.transpose (e a)) :
    TraceWordChart P p K color n where
  slots := e.trans C.slots
  next_image a := by
    change C.slots (e (p a)) = traceNext K n (C.slots (e a))
    rw [hnext]
    exact C.next_image (e a)
  letter_image a := by
    change (color a, P.transpose a) = TraceExpansion.slotLetter K n (C.slots (e a))
    rw [hcolor, hsign]
    exact C.letter_image (e a)

@[simp] theorem reindex_slots (C : TraceWordChart Q q K d n) (e : α ≃ β)
    (P : SignedPairing α) (p : Equiv.Perm α) (color : α → Fin K)
    (hnext : ∀ a, e (p a) = q (e a))
    (hcolor : ∀ a, color a = d (e a))
    (hsign : ∀ a, P.transpose a = Q.transpose (e a)) :
    (C.reindex e P p color hnext hcolor hsign).slots = e.trans C.slots := rfl

theorem reindex_matching (C : TraceWordChart Q q K d n) (e : α ≃ β)
    (P : SignedPairing α) (p : Equiv.Perm α) (color : α → Fin K)
    (hnext : ∀ a, e (p a) = q (e a))
    (hcolor : ∀ a, color a = d (e a))
    (hsign : ∀ a, P.transpose a = Q.transpose (e a))
    (hpartner : ∀ a, e (P.partner a) = Q.partner (e a)) :
    (C.reindex e P p color hnext hcolor hsign).matching = C.matching := by
  apply (C.reindex e P p color hnext hcolor hsign).matching_unique C.matching
  intro a
  change C.matching.partner (C.slots (e a)) = C.slots (e (P.partner a))
  exact (C.matching_partner_image (e a)).trans (congrArg C.slots (hpartner a).symm)

end
end GinibreProducts.Ribbon.TraceWordChart
