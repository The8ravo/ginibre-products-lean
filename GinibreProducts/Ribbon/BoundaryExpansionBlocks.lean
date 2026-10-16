import GinibreProducts.Ribbon.BoundaryExpansionDeletion
import GinibreProducts.Ribbon.LinearLeafCoordinates

/-! # The literal block invariant under adjacent side deletion

The invariant records the actual signed partner map on the labelled slots.
It is inherited by restriction and the ordinal skip-two chart. The final
expansion theorem supplies this invariant from the given block matchings.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

noncomputable section

variable {α : Type*}

/-- Interior partners stay in their original labelled block, in its linear
noncrossing order; the retained last sides carry the prescribed core. -/
structure BoundaryBlockData (P : SignedPairing α) (ℓ : α → ℕ)
    (R : SignedPairing (BoundarySlots ℓ)) : Prop where
  partner_last : ∀ a, R.partner ⟨a, Fin.last (ℓ a)⟩ =
    ⟨P.partner a, Fin.last (ℓ (P.partner a))⟩
  transpose_last : ∀ a, R.transpose ⟨a, Fin.last (ℓ a)⟩ = P.transpose a
  interior : ∀ a (i : Fin (ℓ a)), ∃ j : Fin (ℓ a),
    R.partner ⟨a, i.castSucc⟩ = ⟨a, j.castSucc⟩
  noncrossing : ∀ a (i j : Fin (ℓ a)),
    ¬ (i.val < j.val ∧ j.val < (R.partner ⟨a, i.castSucc⟩).2.val ∧
      (R.partner ⟨a, i.castSucc⟩).2.val < (R.partner ⟨a, j.castSucc⟩).2.val)
  opposite : ∀ a (i : Fin (ℓ a)),
    R.transpose ⟨a, i.castSucc⟩ ≠ R.transpose (R.partner ⟨a, i.castSucc⟩)

theorem boundaryExpand_blockData (P : SignedPairing α) (ℓ : α → ℕ)
    (Q : ∀ a, SignedPairing (Fin (ℓ a)))
    (hnc : ∀ a, (Q a).LinearNoncrossing)
    (hsign : ∀ a, (Q a).OppositePartners) :
    BoundaryBlockData P ℓ (P.boundaryExpand ℓ Q) where
  partner_last := boundaryExpand_partner_last P ℓ Q
  transpose_last := boundaryExpand_transpose_last P ℓ Q
  interior a i := ⟨(Q a).partner i, boundaryExpand_partner_interior P ℓ Q a i⟩
  noncrossing a i j := by
    rw [boundaryExpand_partner_interior P ℓ Q a i,
      boundaryExpand_partner_interior P ℓ Q a j]
    exact hnc a i j
  opposite a i := by
    simpa only [boundaryExpand_partner_interior, boundaryExpand_transpose_interior]
      using hsign a i

namespace BoundaryBlockData

variable {P : SignedPairing α} {ℓ : α → ℕ}
    {R : SignedPairing (BoundarySlots ℓ)} (H : BoundaryBlockData P ℓ R)

private def interiorPartner (a : α) (i : Fin (ℓ a)) : Fin (ℓ a) :=
  Classical.choose (H.interior a i)

private theorem interiorPartner_spec (a : α) (i : Fin (ℓ a)) :
    R.partner ⟨a, i.castSucc⟩ = ⟨a, (H.interiorPartner a i).castSucc⟩ :=
  Classical.choose_spec (H.interior a i)

private theorem interiorPartner_involutive (a : α) :
    Function.Involutive (H.interiorPartner a) := by
  intro i
  have hi := R.involutive (⟨a, i.castSucc⟩ : BoundarySlots ℓ)
  rw [H.interiorPartner_spec a i,
    H.interiorPartner_spec a (H.interiorPartner a i)] at hi
  exact Fin.ext (congrArg (fun t : BoundarySlots ℓ => t.2.val) hi)

/-- The actual interior restriction, with its literal finite positions. -/
def interiorPairing (a : α) : SignedPairing (Fin (ℓ a)) where
  partner :=
    { toFun := H.interiorPartner a
      invFun := H.interiorPartner a
      left_inv := H.interiorPartner_involutive a
      right_inv := H.interiorPartner_involutive a }
  involutive := H.interiorPartner_involutive a
  free i hi := by
    change H.interiorPartner a i = i at hi
    apply R.free (⟨a, i.castSucc⟩ : BoundarySlots ℓ)
    rw [H.interiorPartner_spec a i, hi]
  transpose i := R.transpose ⟨a, i.castSucc⟩

theorem interiorPairing_partner (a : α) (i : Fin (ℓ a)) :
    R.partner ⟨a, i.castSucc⟩ = ⟨a, ((H.interiorPairing a).partner i).castSucc⟩ :=
  H.interiorPartner_spec a i

@[simp] theorem interiorPairing_transpose (a : α) (i : Fin (ℓ a)) :
    (H.interiorPairing a).transpose i = R.transpose ⟨a, i.castSucc⟩ := rfl

theorem interiorPairing_noncrossing (a : α) :
    (H.interiorPairing a).LinearNoncrossing := by
  intro i j
  have hn := H.noncrossing a i j
  rw [H.interiorPairing_partner a i, H.interiorPairing_partner a j] at hn
  exact hn

theorem interiorPairing_opposite (a : α) :
    (H.interiorPairing a).OppositePartners := by
  intro i
  have hs := H.opposite a i
  rw [H.interiorPairing_partner a i] at hs
  exact hs

include H in
theorem partner_interior (t : BoundarySlots ℓ) (ht : t.2.val < ℓ t.1) :
    (R.partner t).1 = t.1 ∧ (R.partner t).2.val < ℓ t.1 := by
  rcases t with ⟨a, k⟩
  let i : Fin (ℓ a) := ⟨k.val, ht⟩
  have hk : k = i.castSucc := Fin.ext rfl
  obtain ⟨j, hj⟩ := H.interior a i
  change (R.partner ⟨a, k⟩).1 = a ∧ (R.partner ⟨a, k⟩).2.val < ℓ a
  rw [hk, hj]
  exact ⟨rfl, j.isLt⟩

include H in
theorem noncrossing_of_interior (t u : BoundarySlots ℓ)
    (ht : t.2.val < ℓ t.1) (hu : u.2.val < ℓ u.1) (hf : t.1 = u.1) :
    ¬ (t.2.val < u.2.val ∧ u.2.val < (R.partner t).2.val ∧
      (R.partner t).2.val < (R.partner u).2.val) := by
  rcases t with ⟨a, i⟩
  rcases u with ⟨b, j⟩
  change a = b at hf
  subst b
  let i' : Fin (ℓ a) := ⟨i.val, ht⟩
  let j' : Fin (ℓ a) := ⟨j.val, hu⟩
  have hi : i = i'.castSucc := Fin.ext rfl
  have hj : j = j'.castSucc := Fin.ext rfl
  rw [hi, hj]
  exact H.noncrossing a i' j'

include H in
theorem opposite_of_interior (t : BoundarySlots ℓ) (ht : t.2.val < ℓ t.1) :
    R.transpose t ≠ R.transpose (R.partner t) := by
  rcases t with ⟨a, i⟩
  let i' : Fin (ℓ a) := ⟨i.val, ht⟩
  have hi : i = i'.castSucc := Fin.ext rfl
  rw [hi]
  exact H.opposite a i'

end BoundaryBlockData

section Delete

variable [DecidableEq α]
variable (ℓ : α → ℕ) (a : α) (r : ℕ) (hr : r + 1 < ℓ a)
    (R : SignedPairing (BoundarySlots ℓ))
    (hpair : R.partner (boundaryDeleteFirst ℓ a r hr) = boundaryDeleteSecond ℓ a r hr)

/-- Restrict the actual pairing and use the exact smaller ordinal slots. -/
def boundaryDeletePairing : SignedPairing (BoundarySlots (boundaryDeleteLength ℓ a)) :=
  (R.survivingPairing (boundaryDeleteFirst ℓ a r hr)).relabel
    (boundaryDeleteEquiv ℓ a r hr R hpair).symm

theorem boundaryDeletePairing_partner (t : BoundarySlots (boundaryDeleteLength ℓ a)) :
    boundaryDeleteSlot ℓ a r hr ((boundaryDeletePairing ℓ a r hr R hpair).partner t) =
      R.partner (boundaryDeleteSlot ℓ a r hr t) := by
  let e := boundaryDeleteEquiv ℓ a r hr R hpair
  change (e (e.symm ((R.survivingPairing (boundaryDeleteFirst ℓ a r hr)).partner
    (e t)))).val = R.partner (boundaryDeleteSlot ℓ a r hr t)
  exact congrArg Subtype.val (e.apply_symm_apply _)

@[simp] theorem boundaryDeletePairing_transpose (t : BoundarySlots (boundaryDeleteLength ℓ a)) :
    (boundaryDeletePairing ℓ a r hr R hpair).transpose t =
      R.transpose (boundaryDeleteSlot ℓ a r hr t) := rfl

theorem boundaryDeleteSlot_interior_iff (t : BoundarySlots (boundaryDeleteLength ℓ a)) :
    (boundaryDeleteSlot ℓ a r hr t).2.val < ℓ t.1 ↔
      t.2.val < boundaryDeleteLength ℓ a t.1 := by
  have ht := t.2.isLt
  change (if t.1 = a ∧ r ≤ t.2.val then t.2.val + 2 else t.2.val) < ℓ t.1 ↔ _
  by_cases ha : t.1 = a
  · have hlen := congrArg ℓ ha
    simp [boundaryDeleteLength, ha] at ht ⊢
    by_cases hi : r ≤ t.2.val <;> simp [ha, hi] <;> omega
  · simp [boundaryDeleteLength, ha]

theorem BoundaryBlockData.delete {P : SignedPairing α} (H : BoundaryBlockData P ℓ R) :
    BoundaryBlockData P (boundaryDeleteLength ℓ a) (boundaryDeletePairing ℓ a r hr R hpair) := by
  let f := boundaryDeleteSlot ℓ a r hr
  let S := boundaryDeletePairing ℓ a r hr R hpair
  have hpart : ∀ t, f (S.partner t) = R.partner (f t) :=
    boundaryDeletePairing_partner ℓ a r hr R hpair
  have hlast : ∀ b, f ⟨b, Fin.last (boundaryDeleteLength ℓ a b)⟩ =
      ⟨b, Fin.last (ℓ b)⟩ := boundaryDeleteSlot_last ℓ a r hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b
    apply boundaryDeleteSlot_injective ℓ a r hr
    rw [boundaryDeletePairing_partner, boundaryDeleteSlot_last,
      H.partner_last, boundaryDeleteSlot_last]
  · intro b
    change R.transpose (f ⟨b, Fin.last (boundaryDeleteLength ℓ a b)⟩) = P.transpose b
    rw [hlast, H.transpose_last]
  · intro b i
    let t : BoundarySlots (boundaryDeleteLength ℓ a) := ⟨b, i.castSucc⟩
    have ht : (f t).2.val < ℓ b := boundaryDeleteSlot_interior ℓ a r hr b i
    have hp := H.partner_interior (f t) ht
    have hpf : (S.partner t).1 = b := by
      have hf := congrArg Sigma.fst (hpart t)
      exact hf.trans hp.1
    have hpi : (S.partner t).2.val < boundaryDeleteLength ℓ a b := by
      have hv : (f (S.partner t)).2.val < ℓ (S.partner t).1 := by
        rw [hpart t, hpf]
        exact hp.2
      have hi := (boundaryDeleteSlot_interior_iff ℓ a r hr (S.partner t)).mp hv
      simpa only [hpf] using hi
    let j : Fin (boundaryDeleteLength ℓ a b) := ⟨(S.partner t).2.val, hpi⟩
    refine ⟨j, ?_⟩
    exact boundarySlot_ext_of_face_val hpf rfl
  · intro b i j hcross
    let t : BoundarySlots (boundaryDeleteLength ℓ a) := ⟨b, i.castSucc⟩
    let u : BoundarySlots (boundaryDeleteLength ℓ a) := ⟨b, j.castSucc⟩
    have ht : (f t).2.val < ℓ b := boundaryDeleteSlot_interior ℓ a r hr b i
    have hu : (f u).2.val < ℓ b := boundaryDeleteSlot_interior ℓ a r hr b j
    apply H.noncrossing_of_interior (f t) (f u) ht hu rfl
    rw [← hpart t, ← hpart u]
    have hpt : (S.partner t).1 = b := by
      have hh := congrArg Sigma.fst (hpart t)
      exact hh.trans (H.partner_interior (f t) ht).1
    have hpu : (S.partner u).1 = b := by
      have hh := congrArg Sigma.fst (hpart u)
      exact hh.trans (H.partner_interior (f u) hu).1
    exact ⟨(boundaryDeleteSlot_val_lt_iff ℓ a r hr t u rfl).mpr hcross.1,
      (boundaryDeleteSlot_val_lt_iff ℓ a r hr u (S.partner t) hpt.symm).mpr hcross.2.1,
      (boundaryDeleteSlot_val_lt_iff ℓ a r hr (S.partner t) (S.partner u)
        (hpt.trans hpu.symm)).mpr hcross.2.2⟩
  · intro b i
    change R.transpose (f ⟨b, i.castSucc⟩) ≠ R.transpose (f (S.partner ⟨b, i.castSucc⟩))
    rw [hpart]
    exact H.opposite_of_interior (f ⟨b, i.castSucc⟩)
      (boundaryDeleteSlot_interior ℓ a r hr b i)

end Delete

end

end GinibreProducts.Ribbon.SignedPairing
