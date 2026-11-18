import GinibreProducts.Ribbon.FlagIsoDegree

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
    simp only [Equiv.permCongr_apply, e.symm_apply_apply, P.involutive (e.symm b),
      e.apply_symm_apply]
  free b h := P.free (e.symm b) (e.apply_eq_iff_eq_symm_apply.mp h)
  transpose b := P.transpose (e.symm b)

@[simp] theorem relabel_partner (a : α) :
    (P.relabel e).partner (e a) = e (P.partner a) := by
  simp only [relabel, Equiv.permCongr_apply, e.symm_apply_apply]

@[simp] theorem relabel_transpose (a : α) :
    (P.relabel e).transpose (e a) = P.transpose a := by
  simp only [relabel, e.symm_apply_apply]

/-- Relabelling each side relabels the actual endpoint flags without changing
their prescribed endpoint roles. -/
def relabelFlagIso (next : Equiv.Perm α) :
    FlagIso (P.flagMap next) ((P.relabel e).flagMap (e.permCongr next)) where
  equiv := Equiv.prodCongr e (Equiv.refl Bool)
  map0 f := rfl
  map2 := by
    rintro ⟨a, b⟩
    simp [flagMap]
  map1 := by
    rintro ⟨a, b⟩
    cases b <;> simp [flagMap, Equiv.permCongr_def]

end GinibreProducts.Ribbon.SignedPairing
