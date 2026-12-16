import GinibreProducts.Ribbon.SignedLeaf
import GinibreProducts.Ribbon.SignedRelabel
import Mathlib.Data.Finset.Max
import Lean.Elab.Tactic.Omega

/-! # Noncrossing matchings in finite-line order -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

noncomputable section

/-- Noncrossing of the actual partner map in the original finite-line order. -/
def LinearNoncrossing {N : ℕ} (P : SignedPairing (Fin N)) : Prop :=
  ∀ a c, ¬ (a.val < c.val ∧ c.val < (P.partner a).val ∧
    (P.partner a).val < (P.partner c).val)

def OppositePartners {α : Type*} (P : SignedPairing α) : Prop :=
  ∀ a, P.transpose a ≠ P.transpose (P.partner a)

theorem linear_partner_inside {N : ℕ} (P : SignedPairing (Fin N))
    (hn : P.LinearNoncrossing) (a x : Fin N)
    (hax : a.val < x.val) (hxp : x.val < (P.partner a).val) :
    a.val < (P.partner x).val ∧ (P.partner x).val < (P.partner a).val := by
  constructor
  · by_contra hbad
    by_cases heq : P.partner x = a
    · have hx := P.involutive x
      rw [heq] at hx
      have hv := congrArg Fin.val hx
      omega
    · have hne : (P.partner x).val ≠ a.val := fun h => heq (Fin.ext h)
      have hlt : (P.partner x).val < a.val := by omega
      exact hn (P.partner x) a
        ⟨hlt, by simpa only [P.involutive x] using hax,
          by simpa only [P.involutive x] using hxp⟩
  · by_contra hbad
    have hne : (P.partner x).val ≠ (P.partner a).val := by
      intro hv
      have hxa := P.partner.injective (Fin.ext hv)
      have := congrArg Fin.val hxa
      omega
    have hlt : (P.partner a).val < (P.partner x).val := by omega
    exact hn a x ⟨hax, hxp, hlt⟩


end

end GinibreProducts.Ribbon.SignedPairing
