import GinibreProducts.Ribbon.BoundaryExpansion
import GinibreProducts.Ribbon.BoundaryExpansionBlocks
import GinibreProducts.Ribbon.LinearLeafCoordinates
import GinibreProducts.Ribbon.LeafPruningNaturality
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Actual local leaves in a literal noncrossing boundary expansion

The local step uses the adjacent pair in its original finite-line order.
The retained last occurrence is outside that pair, which excludes the
isolated-edge obstruction to a legal flag leaf deletion.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

noncomputable section

variable {α : Type*}

/-- A literal adjacent opposite pair is a legal leaf whenever its face has
one more occurrence beyond the two sides of the pair. -/
def endLeafData_of_adjacent (P : SignedPairing α) (next : Equiv.Perm α) (a : α)
    (hpair : P.partner a = next a)
    (hsign : P.transpose a ≠ P.transpose (P.partner a))
    (hshort : next (next a) ≠ a) : (P.flagMap next).LocalLeafData where
  c := (a, true)
  leaf := (P.leaf_corner_end_iff next a).mpr ⟨hpair, hsign⟩
  nonisolated h := by
    have hh := congrArg Prod.fst h
    change next.symm a = P.partner a at hh
    apply hshort
    rw [← hpair, ← hh, next.apply_symm_apply]

variable (P : SignedPairing α) (next : Equiv.Perm α) (ℓ : α → ℕ)
    (Q : ∀ a : α, SignedPairing (Fin (ℓ a)))

theorem boundaryLast_ne_interior (b a : α) (i : Fin (ℓ a)) :
    (⟨b, Fin.last (ℓ b)⟩ : BoundarySlots ℓ) ≠ ⟨a, i.castSucc⟩ := by
  intro h
  have hba := congrArg Sigma.fst h
  change b = a at hba
  subst b
  have hv := congrArg (fun t : BoundarySlots ℓ => t.2.val) h
  change ℓ a = i.val at hv
  have := i.isLt
  omega

variable (a : α) (i : Fin (ℓ a))
    (hadj : ((Q a).partner i).val = i.val + 1)

include hadj in
private theorem boundary_adjacent_step :
    boundaryExpandNext ℓ next ⟨a, i.castSucc⟩ =
      ⟨a, ((Q a).partner i).castSucc⟩ := by
  rw [boundaryExpandNext_apply_interior]
  apply congrArg (fun k : Fin (ℓ a + 1) => (⟨a, k⟩ : BoundarySlots ℓ))
  exact Fin.ext hadj.symm

include hadj in
private theorem boundary_adjacent_not_short :
    boundaryExpandNext ℓ next (boundaryExpandNext ℓ next ⟨a, i.castSucc⟩) ≠
      ⟨a, i.castSucc⟩ := by
  rw [boundary_adjacent_step next ℓ Q a i hadj, boundaryExpandNext_apply_interior]
  intro h
  have hv := congrArg (fun t : BoundarySlots ℓ => t.2.val) h
  change ((Q a).partner i).val + 1 = i.val at hv
  omega

/-- The adjacent pair is an actual local flag leaf of the expanded map. -/
def boundaryExpansionLeafData
    (hsign : (Q a).transpose i ≠ (Q a).transpose ((Q a).partner i)) :
    ((P.boundaryExpand ℓ Q).flagMap (boundaryExpandNext ℓ next)).LocalLeafData :=
  endLeafData_of_adjacent (P.boundaryExpand ℓ Q) (boundaryExpandNext ℓ next)
    ⟨a, i.castSucc⟩
    (by rw [boundaryExpand_partner_interior, boundary_adjacent_step next ℓ Q a i hadj])
    (by simpa only [boundaryExpand_partner_interior,
      boundaryExpand_transpose_interior] using hsign)
    (boundary_adjacent_not_short next ℓ Q a i hadj)

@[simp] theorem boundaryExpansionLeafData_c
    (hsign : (Q a).transpose i ≠ (Q a).transpose ((Q a).partner i)) :
    (boundaryExpansionLeafData P next ℓ Q a i hadj hsign).c =
      (⟨a, i.castSucc⟩, true) := rfl

/-- Every retained original side survives this literal local leaf deletion. -/
theorem boundaryExpansionLeafData_last_alive
    (hsign : (Q a).transpose i ≠ (Q a).transpose ((Q a).partner i))
    (b : α) (c : Bool) :
    ¬ (boundaryExpansionLeafData P next ℓ Q a i hadj hsign).removed
      (⟨b, Fin.last (ℓ b)⟩, c) := by
  let D := boundaryExpansionLeafData P next ℓ Q a i hadj hsign
  rw [D.removed_iff_signed_side ⟨a, i.castSucc⟩ rfl,
    boundaryExpand_partner_interior]
  exact not_or.mpr
    ⟨boundaryLast_ne_interior ℓ b a i,
      boundaryLast_ne_interior ℓ b a ((Q a).partner i)⟩

/-- A nonempty noncrossing signed block supplies an actual legal leaf.
No tree, core or pruning condition is assumed. -/
theorem boundaryExpansion_exists_leaf
    (hnc : ∀ a, (Q a).LinearNoncrossing)
    (hsign : ∀ a, (Q a).OppositePartners)
    (hne : ∃ a, 0 < ℓ a) :
    ∃ D : ((P.boundaryExpand ℓ Q).flagMap (boundaryExpandNext ℓ next)).LocalLeafData,
      ∀ b c, ¬ D.removed (⟨b, Fin.last (ℓ b)⟩, c) := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨i, hi⟩ := (Q a).linear_exists_adjacent ha (hnc a)
  exact ⟨boundaryExpansionLeafData P next ℓ Q a i hi (hsign a i),
    boundaryExpansionLeafData_last_alive P next ℓ Q a i hi (hsign a i)⟩

section Zero

variable (hzero : ∀ a, ℓ a = 0)

include hzero in
theorem boundarySlot_eq_last_of_zero (t : BoundarySlots ℓ) :
    t = ⟨t.1, Fin.last (ℓ t.1)⟩ := by
  rcases t with ⟨a, i⟩
  apply congrArg (fun k : Fin (ℓ a + 1) => (⟨a, k⟩ : BoundarySlots ℓ))
  apply Fin.ext
  have hi := i.isLt
  have hz := hzero a
  change i.val = ℓ a
  omega

def boundaryCollapseEquiv : BoundarySlots ℓ ≃ α where
  toFun t := t.1
  invFun a := ⟨a, Fin.last (ℓ a)⟩
  left_inv t := (boundarySlot_eq_last_of_zero ℓ hzero t).symm
  right_inv _ := rfl

include hzero in
private theorem boundary_collapse_partner (t : BoundarySlots ℓ) :
    ((P.boundaryExpand ℓ Q).partner t).1 = P.partner t.1 := by
  rw [boundarySlot_eq_last_of_zero ℓ hzero t, boundaryExpand_partner_last]

include hzero in
private theorem boundary_collapse_transpose (t : BoundarySlots ℓ) :
    (P.boundaryExpand ℓ Q).transpose t = P.transpose t.1 := by
  rw [boundarySlot_eq_last_of_zero ℓ hzero t, boundaryExpand_transpose_last]

include hzero in
private theorem boundary_collapse_next (t : BoundarySlots ℓ) :
    (boundaryExpandNext ℓ next t).1 = next t.1 := by
  rw [boundarySlot_eq_last_of_zero ℓ hzero t, boundaryExpandNext_apply_last]

include hzero in
private theorem boundary_collapse_prev (t : BoundarySlots ℓ) :
    ((boundaryExpandNext ℓ next).symm t).1 = next.symm t.1 := by
  have ht : t = ⟨t.1, 0⟩ := by
    rcases t with ⟨a, i⟩
    apply congrArg (fun k : Fin (ℓ a + 1) => (⟨a, k⟩ : BoundarySlots ℓ))
    apply Fin.ext
    have := i.isLt
    have := hzero a
    change i.val = 0
    omega
  rw [ht, boundaryExpandNext_symm_apply_zero]

/-- With no interior slots the exact expanded map is the original signed
core, through the literal face-label chart. -/
def boundaryZeroFlagIso :
    FlagIso ((P.boundaryExpand ℓ Q).flagMap (boundaryExpandNext ℓ next))
      (P.flagMap next) where
  equiv := Equiv.prodCongr (boundaryCollapseEquiv ℓ hzero) (Equiv.refl Bool)
  map0 _ := rfl
  map1 f := by
    rcases f with ⟨t, b⟩
    cases b with
    | false =>
        change (((boundaryExpandNext ℓ next).symm t).1, true) = (next.symm t.1, true)
        rw [boundary_collapse_prev next ℓ hzero]
    | true =>
        change ((boundaryExpandNext ℓ next t).1, false) = (next t.1, false)
        rw [boundary_collapse_next next ℓ hzero]
  map2 f := by
    rcases f with ⟨t, b⟩
    change (((P.boundaryExpand ℓ Q).partner t).1,
      Bool.xor (Bool.xor b ((P.boundaryExpand ℓ Q).transpose t))
        ((P.boundaryExpand ℓ Q).transpose ((P.boundaryExpand ℓ Q).partner t))) =
      (P.partner t.1, Bool.xor (Bool.xor b (P.transpose t.1)) (P.transpose (P.partner t.1)))
    rw [boundary_collapse_partner P ℓ Q hzero,
      boundary_collapse_transpose P ℓ Q hzero,
      boundary_collapse_transpose P ℓ Q hzero,
      boundary_collapse_partner P ℓ Q hzero]

end Zero

section OrdinalStep

variable [DecidableEq α]
variable (ℓ : α → ℕ) (next : Equiv.Perm α) (a : α) (r : ℕ)
    (hr : r + 1 < ℓ a) (R : SignedPairing (BoundarySlots ℓ))
    (hpair : R.partner (boundaryDeleteFirst ℓ a r hr) = boundaryDeleteSecond ℓ a r hr)

omit [DecidableEq α] in
private theorem boundaryDeleteFirst_next :
    boundaryExpandNext ℓ next (boundaryDeleteFirst ℓ a r hr) =
      boundaryDeleteSecond ℓ a r hr := by
  exact boundaryExpandNext_apply_of_lt ℓ next _ (by change r < ℓ a; omega)

omit [DecidableEq α] in
private theorem boundaryDeleteFirst_not_short :
    boundaryExpandNext ℓ next (boundaryExpandNext ℓ next (boundaryDeleteFirst ℓ a r hr)) ≠
      boundaryDeleteFirst ℓ a r hr := by
  rw [boundaryDeleteFirst_next ℓ next a r hr,
    boundaryExpandNext_apply_of_lt ℓ next (boundaryDeleteSecond ℓ a r hr) hr]
  intro h
  have hv := congrArg (fun t : BoundarySlots ℓ => t.2.val) h
  change r + 1 + 1 = r at hv
  omega

/-- The actual leaf on the two specified original adjacent interior sides. -/
def boundaryOrdinalLeafData
    (hsign : R.transpose (boundaryDeleteFirst ℓ a r hr) ≠
      R.transpose (R.partner (boundaryDeleteFirst ℓ a r hr))) :
    (R.flagMap (boundaryExpandNext ℓ next)).LocalLeafData :=
  endLeafData_of_adjacent R (boundaryExpandNext ℓ next)
    (boundaryDeleteFirst ℓ a r hr)
    (hpair.trans (boundaryDeleteFirst_next ℓ next a r hr).symm) hsign
    (boundaryDeleteFirst_not_short ℓ next a r hr)

variable (D : (R.flagMap (boundaryExpandNext ℓ next)).LocalLeafData)
    (hc : D.c = (boundaryDeleteFirst ℓ a r hr, true))

theorem boundaryDelete_survivingNext :
    (boundaryDeleteEquiv ℓ a r hr R hpair).symm.permCongr
        (D.survivingNext (boundaryDeleteFirst ℓ a r hr) hc) =
      boundaryExpandNext (boundaryDeleteLength ℓ a) next := by
  let e := boundaryDeleteEquiv ℓ a r hr R hpair
  let f := boundaryDeleteSlot ℓ a r hr
  apply Equiv.ext
  intro t
  apply boundaryDeleteSlot_injective ℓ a r hr
  change f (e.symm (D.survivingNext (boundaryDeleteFirst ℓ a r hr) hc (e t))) =
    f (boundaryExpandNext (boundaryDeleteLength ℓ a) next t)
  calc
    _ = (D.survivingNext (boundaryDeleteFirst ℓ a r hr) hc (e t)).val :=
      congrArg Subtype.val (e.apply_symm_apply _)
    _ = if boundaryExpandNext ℓ next (f t) = boundaryDeleteFirst ℓ a r hr
        then boundaryExpandNext ℓ next (boundaryDeleteSecond ℓ a r hr)
        else boundaryExpandNext ℓ next (f t) := by
      have het : (e t).val = f t := boundaryDeleteEquiv_val ℓ a r hr R hpair t
      simpa only [hpair, het] using
        D.survivingNext_val (boundaryDeleteFirst ℓ a r hr) hc (e t)
    _ = _ := (boundaryDeleteSlot_next ℓ next a r hr t).symm

/-- The result of the actual flag leaf operation is the restricted signed
pairing in its smaller literal block coordinates. -/
def boundaryDeleteLeafIso
    (hc : D.c = (boundaryDeleteFirst ℓ a r hr, true)) :
    FlagIso D.map ((boundaryDeletePairing ℓ a r hr R hpair).flagMap
      (boundaryExpandNext (boundaryDeleteLength ℓ a) next)) := by
  let e := boundaryDeleteEquiv ℓ a r hr R hpair
  let q : D.Alive ≃ BoundarySlots (boundaryDeleteLength ℓ a) × Bool :=
    (D.signedFlagEquiv (boundaryDeleteFirst ℓ a r hr) hc).trans
      (Equiv.prodCongr e.symm (Equiv.refl Bool))
  let d := (D.signedFlagIso (boundaryDeleteFirst ℓ a r hr) hc).trans
    ((R.survivingPairing (boundaryDeleteFirst ℓ a r hr)).relabelFlagIso e.symm
      (D.survivingNext (boundaryDeleteFirst ℓ a r hr) hc))
  refine { equiv := q, map0 := d.map0, map2 := d.map2, map1 := ?_ }
  intro f
  have hd := d.map1 f
  change q (D.map.r1 f) =
    (((R.survivingPairing (boundaryDeleteFirst ℓ a r hr)).relabel e.symm).flagMap
      (e.symm.permCongr (D.survivingNext (boundaryDeleteFirst ℓ a r hr) hc))).r1
        (q f) at hd
  have hn : e.symm.permCongr (D.survivingNext (boundaryDeleteFirst ℓ a r hr) hc) =
      boundaryExpandNext (boundaryDeleteLength ℓ a) next :=
    boundaryDelete_survivingNext ℓ next a r hr R hpair D hc
  rw [hn] at hd
  exact hd

theorem boundaryDeleteLeafIso_inclusion (g : D.Alive) :
    (boundaryDeleteSlot ℓ a r hr
        ((boundaryDeleteLeafIso ℓ next a r hr R hpair D hc).equiv g).1,
      ((boundaryDeleteLeafIso ℓ next a r hr R hpair D hc).equiv g).2) = g.val := by
  let e := boundaryDeleteEquiv ℓ a r hr R hpair
  let s := (D.signedFlagEquiv (boundaryDeleteFirst ℓ a r hr) hc g).1
  apply Prod.ext
  · change boundaryDeleteSlot ℓ a r hr (e.symm s) = g.val.1
    calc
      _ = (e (e.symm s)).val :=
        (boundaryDeleteEquiv_val ℓ a r hr R hpair (e.symm s)).symm
      _ = s.val := congrArg Subtype.val (e.apply_symm_apply s)
      _ = g.val.1 := rfl
  · rfl

@[simp] theorem boundaryDeleteLeafIso_endpoint (g : D.Alive) :
    ((boundaryDeleteLeafIso ℓ next a r hr R hpair D hc).equiv g).2 = g.val.2 := rfl

end OrdinalStep

section BlockZero

variable {P : SignedPairing α} {ℓ : α → ℕ}
    {R : SignedPairing (BoundarySlots ℓ)}

/-- The zero-interior case uses the prescribed core pairing and signs. -/
def BoundaryBlockData.zeroFlagIso (H : BoundaryBlockData P ℓ R)
    (next : Equiv.Perm α) (hzero : ∀ a, ℓ a = 0) :
    FlagIso (R.flagMap (boundaryExpandNext ℓ next)) (P.flagMap next) where
  equiv := Equiv.prodCongr (boundaryCollapseEquiv ℓ hzero) (Equiv.refl Bool)
  map0 _ := rfl
  map1 f := by
    rcases f with ⟨t, b⟩
    cases b with
    | false =>
        change (((boundaryExpandNext ℓ next).symm t).1, true) = (next.symm t.1, true)
        rw [boundary_collapse_prev next ℓ hzero]
    | true =>
        change ((boundaryExpandNext ℓ next t).1, false) = (next t.1, false)
        rw [boundary_collapse_next next ℓ hzero]
  map2 f := by
    rcases f with ⟨t, b⟩
    have hp : ∀ s : BoundarySlots ℓ, (R.partner s).1 = P.partner s.1 := by
      intro s
      rw [boundarySlot_eq_last_of_zero ℓ hzero s, H.partner_last]
    have hs : ∀ s : BoundarySlots ℓ, R.transpose s = P.transpose s.1 := by
      intro s
      rw [boundarySlot_eq_last_of_zero ℓ hzero s, H.transpose_last]
    change ((R.partner t).1,
      Bool.xor (Bool.xor b (R.transpose t)) (R.transpose (R.partner t))) =
      (P.partner t.1, Bool.xor (Bool.xor b (P.transpose t.1))
        (P.transpose (P.partner t.1)))
    rw [hp, hs, hs, hp]

theorem BoundaryBlockData.zeroFlagIso_inclusion (H : BoundaryBlockData P ℓ R)
    (next : Equiv.Perm α) (hzero : ∀ a, ℓ a = 0) (f : R.Flag) :
    f = (⟨((H.zeroFlagIso next hzero).equiv f).1,
      Fin.last (ℓ ((H.zeroFlagIso next hzero).equiv f).1)⟩,
      ((H.zeroFlagIso next hzero).equiv f).2) := by
  exact Prod.ext (boundarySlot_eq_last_of_zero ℓ hzero f.1) rfl

end BlockZero

section FiniteFold

open scoped BigOperators

variable {β : Type} [Fintype β]

/-- The finite oriented ribbon with the prescribed literal block order. -/
def boundaryRibbon (ℓ : β → ℕ) (R : SignedPairing (BoundarySlots ℓ))
    (next : Equiv.Perm β) : FiniteOrientedRibbon :=
  FiniteOrientedRibbon.ofMap (R.flagMap (boundaryExpandNext ℓ next))
    (R.faceOrientation (boundaryExpandNext ℓ next))

private theorem boundaryDeleteLength_sum_lt [DecidableEq β]
    (ℓ : β → ℕ) (a : β) (r : ℕ) (hr : r + 1 < ℓ a) :
    (∑ b, boundaryDeleteLength ℓ a b) < ∑ b, ℓ b := by
  apply Finset.sum_lt_sum
  · intro b _
    unfold boundaryDeleteLength
    split_ifs <;> omega
  · refine ⟨a, Finset.mem_univ _, ?_⟩
    simp [boundaryDeleteLength]
    omega

/-- Every finite literal block pairing satisfying the linear conditions is
reduced by actual local flag leaf deletions to the prescribed core. The
surviving original flags are precisely the retained last occurrences.
The proof does not assume a tree decomposition or a pruning witness. -/
theorem BoundaryBlockData.exists_leafPruning (P : SignedPairing β)
    (next : Equiv.Perm β) (ℓ : β → ℕ) (R : SignedPairing (BoundarySlots ℓ))
    (H : BoundaryBlockData P ℓ R) :
    ∃ C : FiniteOrientedRibbon,
      ∃ t : RibbonPruningTransport (boundaryRibbon ℓ R next) C,
        t.IsLeafPruning ∧ ∃ e : FlagIso C.map (P.flagMap next),
          (∀ f, (e.equiv f).2 = C.orientation.endpoint f) ∧
          ∀ f, t.inclusion f =
            (⟨(e.equiv f).1, Fin.last (ℓ (e.equiv f).1)⟩, (e.equiv f).2) := by
  classical
  suffices hmain : ∀ n : ℕ, ∀ (ℓ : β → ℕ) (R : SignedPairing (BoundarySlots ℓ)),
      (∑ b, ℓ b) = n → BoundaryBlockData P ℓ R →
      ∃ C : FiniteOrientedRibbon,
        ∃ t : RibbonPruningTransport (boundaryRibbon ℓ R next) C,
          t.IsLeafPruning ∧ ∃ e : FlagIso C.map (P.flagMap next),
            (∀ f, (e.equiv f).2 = C.orientation.endpoint f) ∧
            ∀ f, t.inclusion f =
              (⟨(e.equiv f).1, Fin.last (ℓ (e.equiv f).1)⟩, (e.equiv f).2) by
    exact hmain (∑ b, ℓ b) ℓ R rfl H
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ℓ R hlen H
    let F := boundaryRibbon ℓ R next
    by_cases hzero : ∀ a, ℓ a = 0
    · refine ⟨F, RibbonPruningTransport.refl F,
        RibbonPruningTransport.IsLeafPruning.refl F,
        H.zeroFlagIso next hzero, fun _ => rfl, ?_⟩
      exact H.zeroFlagIso_inclusion next hzero
    · obtain ⟨a, ha⟩ : ∃ a, 0 < ℓ a := by
        have hh : ∃ a, ℓ a ≠ 0 := not_forall.mp hzero
        exact hh.imp (fun _ h => Nat.pos_of_ne_zero h)
      let Q := H.interiorPairing a
      obtain ⟨i, hi⟩ := Q.linear_exists_adjacent ha (H.interiorPairing_noncrossing a)
      have hr : i.val + 1 < ℓ a := by
        rw [← hi]
        exact (Q.partner i).isLt
      have hfirst : boundaryDeleteFirst ℓ a i.val hr =
          (⟨a, i.castSucc⟩ : BoundarySlots ℓ) :=
        boundarySlot_ext_of_face_val rfl rfl
      have hsecond : boundaryDeleteSecond ℓ a i.val hr =
          (⟨a, (Q.partner i).castSucc⟩ : BoundarySlots ℓ) :=
        boundarySlot_ext_of_face_val rfl hi.symm
      have hpair : R.partner (boundaryDeleteFirst ℓ a i.val hr) =
          boundaryDeleteSecond ℓ a i.val hr := by
        rw [hfirst, hsecond]
        exact H.interiorPairing_partner a i
      have hsign : R.transpose (boundaryDeleteFirst ℓ a i.val hr) ≠
          R.transpose (R.partner (boundaryDeleteFirst ℓ a i.val hr)) := by
        rw [hfirst]
        exact H.opposite a i
      let D := boundaryOrdinalLeafData ℓ next a i.val hr R hpair hsign
      have hc : D.c = (boundaryDeleteFirst ℓ a i.val hr, true) := rfl
      let ℓ' := boundaryDeleteLength ℓ a
      let S := boundaryDeletePairing ℓ a i.val hr R hpair
      have HS : BoundaryBlockData P ℓ' S :=
        BoundaryBlockData.delete ℓ a i.val hr R hpair H
      have hlt : (∑ b, ℓ' b) < n := by
        rw [← hlen]
        exact boundaryDeleteLength_sum_lt ℓ a i.val hr
      obtain ⟨C, t, ht, e, he, hinc⟩ := ih (∑ b, ℓ' b) hlt ℓ' S rfl HS
      let d : FlagIso (F.removeLeaf D).map (boundaryRibbon ℓ' S next).map :=
        boundaryDeleteLeafIso ℓ next a i.val hr R hpair D hc
      have hd : ∀ f,
          (boundaryRibbon ℓ' S next).orientation.endpoint (d.equiv f) =
            (F.removeLeaf D).orientation.endpoint f :=
        boundaryDeleteLeafIso_endpoint ℓ next a i.val hr R hpair D hc
      obtain ⟨C', u, hu, d', hd', huinc⟩ := ht.transfer (F.removeLeaf D) d hd
      refine ⟨C', (F.leafTransport D).trans u,
        RibbonPruningTransport.IsLeafPruning.leaf F D u hu,
        d'.trans e, ?_, ?_⟩
      · intro f
        exact (he (d'.equiv f)).trans (hd' f)
      · intro f
        let embed : S.Flag → R.Flag := fun g =>
          (boundaryDeleteSlot ℓ a i.val hr g.1, g.2)
        change (u.inclusion f).val =
          (⟨(e.equiv (d'.equiv f)).1,
            Fin.last (ℓ (e.equiv (d'.equiv f)).1)⟩,
            (e.equiv (d'.equiv f)).2)
        calc
          _ = embed (d.equiv (u.inclusion f)) :=
            (boundaryDeleteLeafIso_inclusion ℓ next a i.val hr R hpair D hc
              (u.inclusion f)).symm
          _ = embed (t.inclusion (d'.equiv f)) := congrArg embed (huinc f)
          _ = embed
              (⟨(e.equiv (d'.equiv f)).1,
                Fin.last (ℓ' (e.equiv (d'.equiv f)).1)⟩,
                (e.equiv (d'.equiv f)).2) := congrArg embed (hinc (d'.equiv f))
          _ = (⟨(e.equiv (d'.equiv f)).1,
                Fin.last (ℓ (e.equiv (d'.equiv f)).1)⟩,
                (e.equiv (d'.equiv f)).2) :=
            congrArg (fun s : BoundarySlots ℓ => (s, (e.equiv (d'.equiv f)).2))
              (boundaryDeleteSlot_last ℓ a i.val hr (e.equiv (d'.equiv f)).1)

/-- Arbitrary noncrossing opposite-signed interior matchings admit an
actual finite leaf history, ending at the given core with exactly the
original last-slot flags surviving. -/
theorem boundaryExpand_exists_leafPruning (P : SignedPairing β)
    (next : Equiv.Perm β) (ℓ : β → ℕ)
    (Q : ∀ a, SignedPairing (Fin (ℓ a)))
    (hnc : ∀ a, (Q a).LinearNoncrossing)
    (hsign : ∀ a, (Q a).OppositePartners) :
    ∃ C : FiniteOrientedRibbon,
      ∃ t : RibbonPruningTransport (boundaryRibbon ℓ (P.boundaryExpand ℓ Q) next) C,
        t.IsLeafPruning ∧ ∃ e : FlagIso C.map (P.flagMap next),
          (∀ f, (e.equiv f).2 = C.orientation.endpoint f) ∧
          ∀ f, t.inclusion f =
            (⟨(e.equiv f).1, Fin.last (ℓ (e.equiv f).1)⟩, (e.equiv f).2) :=
  BoundaryBlockData.exists_leafPruning P next ℓ (P.boundaryExpand ℓ Q)
    (boundaryExpand_blockData P ℓ Q hnc hsign)

/-- The literal final inclusion includes all retained flags and no interior
flag. This uses surjectivity of the actual terminal flag isomorphism. -/
theorem boundaryPruning_inclusion_range_iff (P : SignedPairing β)
    (next : Equiv.Perm β) (ℓ : β → ℕ) (R : SignedPairing (BoundarySlots ℓ))
    {C : FiniteOrientedRibbon}
    (t : RibbonPruningTransport (boundaryRibbon ℓ R next) C)
    (e : FlagIso C.map (P.flagMap next))
    (hi : ∀ f, t.inclusion f =
      (⟨(e.equiv f).1, Fin.last (ℓ (e.equiv f).1)⟩, (e.equiv f).2))
    (g : (boundaryRibbon ℓ R next).Flag) :
    g ∈ Set.range t.inclusion ↔ g.1.2.val = ℓ g.1.1 := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [hi f]
    rfl
  · intro hg
    refine ⟨e.equiv.symm (g.1.1, g.2), ?_⟩
    rw [hi, e.equiv.apply_symm_apply]
    apply Prod.ext
    · apply boundarySlot_ext_of_face_val
      · rfl
      · exact hg.symm
    · rfl

/-- If the prescribed core has minimum degree two, the actual terminal
ribbon does too. The generic pruning theorem itself needs no degree
assumption on the prescribed finite core. -/
theorem boundaryExpand_exists_leafPruning_minDegree (P : SignedPairing β)
    (next : Equiv.Perm β) (ℓ : β → ℕ)
    (Q : ∀ a, SignedPairing (Fin (ℓ a)))
    (hnc : ∀ a, (Q a).LinearNoncrossing)
    (hsign : ∀ a, (Q a).OppositePartners)
    (hcore : ∀ v : (P.flagMap next).toMultigraph.Vertex,
      2 ≤ (P.flagMap next).toMultigraph.degree v) :
    ∃ C : FiniteOrientedRibbon,
      ∃ t : RibbonPruningTransport (boundaryRibbon ℓ (P.boundaryExpand ℓ Q) next) C,
        t.IsLeafPruning ∧ ∃ e : FlagIso C.map (P.flagMap next),
          (∀ f, (e.equiv f).2 = C.orientation.endpoint f) ∧
          (∀ f, t.inclusion f =
            (⟨(e.equiv f).1, Fin.last (ℓ (e.equiv f).1)⟩, (e.equiv f).2)) ∧
          ∀ v, 2 ≤ C.graph.degree v := by
  obtain ⟨C, t, ht, e, he, hi⟩ := boundaryExpand_exists_leafPruning P next ℓ Q hnc hsign
  refine ⟨C, t, ht, e, he, hi, ?_⟩
  intro v
  change 2 ≤ C.map.toMultigraph.degree v
  rw [e.incidenceEquiv.degree_eq]
  exact hcore (e.incidenceEquiv.vertices v)

end FiniteFold

end

end GinibreProducts.Ribbon.SignedPairing
