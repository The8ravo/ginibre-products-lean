import GinibreProducts.Ribbon.TraceWordReconstruction

/-! The word-chart isomorphism with its literal slot and endpoint
function retained independently of the proofs identifying the maps. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceWordChart
noncomputable section

open TraceExpansion

variable {α : Type*} {K s : ℕ} {n : Fin s → ℕ}
    {P : SignedPairing α} {next : Equiv.Perm α} {color : α → Fin K}
    (C : TraceWordChart P next K color n)

def literalFlagIso : FlagIso (P.flagMap next) (traceFlagMap K n C.matching) where
  equiv := Equiv.prodCongr C.slots (Equiv.refl Bool)
  map0 f := by
    have h := (P.relabelFlagIso C.slots next).map0 f
    change (C.slots ((P.flagMap next).r0 f).1, ((P.flagMap next).r0 f).2) =
      ((P.relabel C.slots).flagMap (C.slots.permCongr next)).r0 (C.slots f.1, f.2) at h
    rw [C.slots_permCongr_next, ← C.traceSignedPairing_eq_relabel] at h
    exact h
  map1 f := by
    have h := (P.relabelFlagIso C.slots next).map1 f
    change (C.slots ((P.flagMap next).r1 f).1, ((P.flagMap next).r1 f).2) =
      ((P.relabel C.slots).flagMap (C.slots.permCongr next)).r1 (C.slots f.1, f.2) at h
    rw [C.slots_permCongr_next, ← C.traceSignedPairing_eq_relabel] at h
    exact h
  map2 f := by
    have h := (P.relabelFlagIso C.slots next).map2 f
    change (C.slots ((P.flagMap next).r2 f).1, ((P.flagMap next).r2 f).2) =
      ((P.relabel C.slots).flagMap (C.slots.permCongr next)).r2 (C.slots f.1, f.2) at h
    rw [C.slots_permCongr_next, ← C.traceSignedPairing_eq_relabel] at h
    exact h

@[simp] theorem literalFlagIso_apply (f : α × Bool) :
    C.literalFlagIso.equiv f = (C.slots f.1, f.2) := rfl

@[simp] theorem literalFlagIso_endpoint (f : α × Bool) :
    (C.literalFlagIso.equiv f).2 = f.2 := rfl

@[simp] theorem literalFlagIso_symm_apply (f : MixedTraceSlots K n × Bool) :
    C.literalFlagIso.equiv.symm f = (C.slots.symm f.1, f.2) := rfl

end
end GinibreProducts.Ribbon.TraceWordChart
