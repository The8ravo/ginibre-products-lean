import GinibreProducts.Ribbon.FlagIsoIncidence

/-!
# Relabelling actual signed polygon maps

The pairing, transpose signs and face successor are transported together.
The resulting flag equivalence preserves the three involutions, so cyclic
translations and the survivor reindexing used in a leaf induction preserve
the full incidence graph and its defect.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

variable {α β : Type*} (P : SignedPairing α) (e : α ≃ β)

def relabel : SignedPairing β where
  partner := e.permCongr P.partner
  involutive b := by
    change e (P.partner (e.symm (e (P.partner (e.symm b))))) = b
    rw [e.symm_apply_apply, P.involutive (e.symm b), e.apply_symm_apply]
  free b h := by
    apply P.free (e.symm b)
    have hh := congrArg e.symm h
    simpa only [Equiv.permCongr_apply, e.symm_apply_apply] using hh
  transpose b := P.transpose (e.symm b)

@[simp] theorem relabel_partner (a : α) :
    (P.relabel e).partner (e a) = e (P.partner a) := by
  simp only [relabel, Equiv.permCongr_apply, e.symm_apply_apply]

@[simp] theorem relabel_transpose (a : α) :
    (P.relabel e).transpose (e a) = P.transpose a := by
  simp only [relabel, e.symm_apply_apply]

private theorem permCongr_symm_apply_image (next : Equiv.Perm α) (a : α) :
    (e.permCongr next).symm (e a) = e (next.symm a) := by
  apply (e.permCongr next).injective
  simp only [Equiv.apply_symm_apply, Equiv.permCongr_apply,
    e.symm_apply_apply, next.apply_symm_apply]

/-- Relabelling each side relabels the actual endpoint flags without changing
their prescribed endpoint roles. -/
def relabelFlagIso (next : Equiv.Perm α) :
    FlagIso (P.flagMap next) ((P.relabel e).flagMap (e.permCongr next)) where
  equiv := Equiv.prodCongr e (Equiv.refl Bool)
  map0 f := rfl
  map2 f := by
    rcases f with ⟨a, b⟩
    change (e (P.partner a),
      Bool.xor (Bool.xor b (P.transpose a)) (P.transpose (P.partner a))) =
      ((P.relabel e).partner (e a),
        Bool.xor (Bool.xor b ((P.relabel e).transpose (e a)))
          ((P.relabel e).transpose ((P.relabel e).partner (e a))))
    rw [P.relabel_partner e, P.relabel_transpose e, P.relabel_transpose e]
  map1 f := by
    rcases f with ⟨a, b⟩
    cases b with
    | false =>
        change (e (next.symm a), true) = ((e.permCongr next).symm (e a), true)
        rw [permCongr_symm_apply_image e next a]
    | true =>
        change (e (next a), false) = (e.permCongr next (e a), false)
        rw [Equiv.permCongr_apply, e.symm_apply_apply]

end GinibreProducts.Ribbon.SignedPairing
