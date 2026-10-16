import GinibreProducts.Cumulants.TraceFullTransport

/-!
# A one-face trace matching is connected

There is only one face label, so even a face with no slots is connected to
itself in the matching-edge equivalence relation.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

open GinibreProducts.Probability GinibreProducts.TraceExpansion
open GinibreProducts.Cumulants GinibreProducts.Cumulants.PairingComponents

noncomputable section

/-- Every one-face trace matching is connected, including when its trace word
is empty. -/
theorem traceMatchingConnected_oneFace (K n : ℕ)
    (M : PerfectMatching (MixedTraceSlots K (fun _ : Fin 1 => n))) :
    TraceMatchingConnected K (fun _ : Fin 1 => n) M := by
  unfold TraceMatchingConnected GinibreProducts.Cumulants.PairingComponents.Connected
  intro a _ b _
  have hab : a = b := Subsingleton.elim a b
  subst b
  exact faceRelated_refl _ a

end

end GinibreProducts.Ribbon
