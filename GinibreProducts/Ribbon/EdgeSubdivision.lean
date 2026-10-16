import GinibreProducts.Ribbon.BoundaryExpansion
import GinibreProducts.Ribbon.FlagIso
import Lean.Elab.Tactic.Omega

/-! # Actual signed subdivisions of labelled core sides

A core side is replaced by a nonempty ordered path of side occurrences.
The core endpoint flags occur at its first and last segments. Paired path
orders agree or reverse according to the core strip's endpoint holonomy.
Only the paired XOR of segment signs is constrained; individual raw signs
need not agree with any auxiliary sign on the suppressed core.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

noncomputable section

variable {α : Type*}

/-- The endpoint-role change across the actual core strip. -/
def edgeHolonomy (P : SignedPairing α) (a : α) : Bool :=
  Bool.xor (P.transpose a) (P.transpose (P.partner a))

@[simp] theorem edgeHolonomy_partner (P : SignedPairing α) (a : α) :
    P.edgeHolonomy (P.partner a) = P.edgeHolonomy a := by
  unfold edgeHolonomy
  rw [P.involutive a, Bool.xor_comm]

theorem across_edgeHolonomy (P : SignedPairing α) (a : α) (b : Bool) :
    P.across (a, b) = (P.partner a, Bool.xor b (P.edgeHolonomy a)) := by
  change (P.partner a, Bool.xor (Bool.xor b (P.transpose a))
    (P.transpose (P.partner a))) = _
  rw [Bool.xor_assoc]
  rfl

abbrev EdgeSubdivisionSlots (ℓ : α → ℕ) := Σ a : α, Fin (ℓ a)

theorem edgeSubdivisionSlot_ext {ℓ : α → ℕ} {s t : EdgeSubdivisionSlots ℓ}
    (hf : s.1 = t.1) (hi : s.2.val = t.2.val) : s = t := by
  rcases s with ⟨a, i⟩
  rcases t with ⟨b, j⟩
  change a = b at hf
  subst b
  exact congrArg (fun k : Fin (ℓ a) => (⟨a, k⟩ : EdgeSubdivisionSlots ℓ)) (Fin.ext hi)

variable (P : SignedPairing α) (ℓ : α → ℕ)
    (hpairLength : ∀ a, ℓ (P.partner a) = ℓ a)

/-- The exact corresponding segment of the paired core side. -/
def edgeSubdivisionMate (s : EdgeSubdivisionSlots ℓ) : EdgeSubdivisionSlots ℓ :=
  ⟨P.partner s.1, ⟨if P.edgeHolonomy s.1 = true
    then ℓ s.1 - 1 - s.2.val else s.2.val, by
      have hi := s.2.isLt
      rw [hpairLength s.1]
      split_ifs <;> omega⟩⟩

@[simp] theorem edgeSubdivisionMate_face (s : EdgeSubdivisionSlots ℓ) :
    (P.edgeSubdivisionMate ℓ hpairLength s).1 = P.partner s.1 := rfl

@[simp] theorem edgeSubdivisionMate_val (s : EdgeSubdivisionSlots ℓ) :
    (P.edgeSubdivisionMate ℓ hpairLength s).2.val =
      if P.edgeHolonomy s.1 = true then ℓ s.1 - 1 - s.2.val else s.2.val := rfl

theorem edgeSubdivisionMate_involutive :
    Function.Involutive (P.edgeSubdivisionMate ℓ hpairLength) := by
  intro s
  apply edgeSubdivisionSlot_ext
  · exact P.involutive s.1
  · simp only [edgeSubdivisionMate_val, edgeSubdivisionMate_face,
      P.edgeHolonomy_partner, hpairLength]
    have hi := s.2.isLt
    by_cases hd : P.edgeHolonomy s.1 = true
    · simp only [if_pos hd]
      omega
    · simp only [if_neg hd]

theorem edgeSubdivisionMate_free (s : EdgeSubdivisionSlots ℓ) :
    P.edgeSubdivisionMate ℓ hpairLength s ≠ s := by
  intro h
  exact P.free s.1 (congrArg Sigma.fst h)

/-- The actual signed matching on every literal segment occurrence. -/
def edgeSubdivisionPairing (σ : EdgeSubdivisionSlots ℓ → Bool) :
    SignedPairing (EdgeSubdivisionSlots ℓ) where
  partner :=
    { toFun := P.edgeSubdivisionMate ℓ hpairLength
      invFun := P.edgeSubdivisionMate ℓ hpairLength
      left_inv := P.edgeSubdivisionMate_involutive ℓ hpairLength
      right_inv := P.edgeSubdivisionMate_involutive ℓ hpairLength }
  involutive := P.edgeSubdivisionMate_involutive ℓ hpairLength
  free := P.edgeSubdivisionMate_free ℓ hpairLength
  transpose := σ

@[simp] theorem edgeSubdivisionPairing_partner (σ : EdgeSubdivisionSlots ℓ → Bool)
    (s : EdgeSubdivisionSlots ℓ) :
    (P.edgeSubdivisionPairing ℓ hpairLength σ).partner s =
      P.edgeSubdivisionMate ℓ hpairLength s := rfl

@[simp] theorem edgeSubdivisionPairing_transpose (σ : EdgeSubdivisionSlots ℓ → Bool)
    (s : EdgeSubdivisionSlots ℓ) :
    (P.edgeSubdivisionPairing ℓ hpairLength σ).transpose s = σ s := rfl

/-- Precisely the sign data visible to the actual strip involution. -/
def EdgeSubdivisionSigns (σ : EdgeSubdivisionSlots ℓ → Bool) : Prop :=
  ∀ s, Bool.xor (σ s) (σ (P.edgeSubdivisionMate ℓ hpairLength s)) = P.edgeHolonomy s.1

theorem edgeSubdivisionPairing_across (σ : EdgeSubdivisionSlots ℓ → Bool)
    (hσ : P.EdgeSubdivisionSigns ℓ hpairLength σ) (s : EdgeSubdivisionSlots ℓ) (b : Bool) :
    (P.edgeSubdivisionPairing ℓ hpairLength σ).across (s, b) =
      (P.edgeSubdivisionMate ℓ hpairLength s, Bool.xor b (P.edgeHolonomy s.1)) := by
  change (P.edgeSubdivisionMate ℓ hpairLength s,
    Bool.xor (Bool.xor b (σ s)) (σ (P.edgeSubdivisionMate ℓ hpairLength s))) = _
  rw [Bool.xor_assoc, hσ s]

theorem edgeSubdivisionCanonicalSigns :
    P.EdgeSubdivisionSigns ℓ hpairLength (fun s => P.transpose s.1) := fun _ => rfl

section Boundary

variable (hpos : ∀ a, 0 < ℓ a) (next : Equiv.Perm α)

/-- Changing finite-size proofs changes no side label or position. -/
def edgeSubdivisionSlotsEquiv : EdgeSubdivisionSlots ℓ ≃ BoundarySlots (fun a => ℓ a - 1) :=
  Equiv.sigmaCongrRight (fun a => finCongr (by
    change ℓ a = ℓ a - 1 + 1
    have := hpos a
    omega))

@[simp] theorem edgeSubdivisionSlotsEquiv_face (s : EdgeSubdivisionSlots ℓ) :
    (edgeSubdivisionSlotsEquiv ℓ hpos s).1 = s.1 := rfl

@[simp] theorem edgeSubdivisionSlotsEquiv_val (s : EdgeSubdivisionSlots ℓ) :
    (edgeSubdivisionSlotsEquiv ℓ hpos s).2.val = s.2.val := rfl

/-- Traverse each ordered path and then enter the next labelled core side. -/
def edgeSubdivisionNext : Equiv.Perm (EdgeSubdivisionSlots ℓ) :=
  (edgeSubdivisionSlotsEquiv ℓ hpos).symm.permCongr
    (boundaryExpandNext (fun a => ℓ a - 1) next)

theorem edgeSubdivisionNext_chart (s : EdgeSubdivisionSlots ℓ) :
    edgeSubdivisionSlotsEquiv ℓ hpos (edgeSubdivisionNext ℓ hpos next s) =
      boundaryExpandNext (fun a => ℓ a - 1) next (edgeSubdivisionSlotsEquiv ℓ hpos s) := by
  let e := edgeSubdivisionSlotsEquiv ℓ hpos
  change e (e.symm (boundaryExpandNext (fun a => ℓ a - 1) next (e s))) = _
  exact e.apply_symm_apply _

def edgeSubdivisionFirst (a : α) : EdgeSubdivisionSlots ℓ := ⟨a, ⟨0, hpos a⟩⟩

def edgeSubdivisionLast (a : α) : EdgeSubdivisionSlots ℓ :=
  ⟨a, ⟨ℓ a - 1, by have := hpos a; omega⟩⟩

theorem edgeSubdivisionNext_interior (a : α) (i : Fin (ℓ a)) (hi : i.val + 1 < ℓ a) :
    edgeSubdivisionNext ℓ hpos next ⟨a, i⟩ = ⟨a, ⟨i.val + 1, hi⟩⟩ := by
  let e := edgeSubdivisionSlotsEquiv ℓ hpos
  let j : Fin (ℓ a - 1) := ⟨i.val, by omega⟩
  have he : e ⟨a, i⟩ = (⟨a, j.castSucc⟩ : BoundarySlots (fun a => ℓ a - 1)) := by
    apply edgeSubdivisionSlot_ext <;> rfl
  apply e.injective
  rw [edgeSubdivisionNext_chart ℓ hpos next, he,
    boundaryExpandNext_apply_interior]
  apply edgeSubdivisionSlot_ext <;> rfl

theorem edgeSubdivisionNext_last (a : α) :
    edgeSubdivisionNext ℓ hpos next (edgeSubdivisionLast ℓ hpos a) =
      edgeSubdivisionFirst ℓ hpos (next a) := by
  let e := edgeSubdivisionSlotsEquiv ℓ hpos
  have he : e (edgeSubdivisionLast ℓ hpos a) =
      (⟨a, Fin.last (ℓ a - 1)⟩ : BoundarySlots (fun a => ℓ a - 1)) := by
    apply edgeSubdivisionSlot_ext <;> rfl
  apply e.injective
  rw [edgeSubdivisionNext_chart ℓ hpos next, he, boundaryExpandNext_apply_last]
  apply edgeSubdivisionSlot_ext <;> rfl

theorem edgeSubdivisionNext_symm_first (a : α) :
    (edgeSubdivisionNext ℓ hpos next).symm (edgeSubdivisionFirst ℓ hpos a) =
      edgeSubdivisionLast ℓ hpos (next.symm a) := by
  apply (edgeSubdivisionNext ℓ hpos next).injective
  rw [Equiv.apply_symm_apply, edgeSubdivisionNext_last, next.apply_symm_apply]

theorem edgeSubdivisionMate_first (a : α) :
    P.edgeSubdivisionMate ℓ hpairLength (edgeSubdivisionFirst ℓ hpos a) =
      if P.edgeHolonomy a = true then edgeSubdivisionLast ℓ hpos (P.partner a)
      else edgeSubdivisionFirst ℓ hpos (P.partner a) := by
  by_cases hd : P.edgeHolonomy a = true
  · rw [if_pos hd]
    apply edgeSubdivisionSlot_ext
    · rfl
    · simp [edgeSubdivisionMate_val, edgeSubdivisionFirst, edgeSubdivisionLast, hd, hpairLength]
  · rw [if_neg hd]
    apply edgeSubdivisionSlot_ext
    · rfl
    · simp [edgeSubdivisionMate_val, edgeSubdivisionFirst, hd]

theorem edgeSubdivisionMate_last (a : α) :
    P.edgeSubdivisionMate ℓ hpairLength (edgeSubdivisionLast ℓ hpos a) =
      if P.edgeHolonomy a = true then edgeSubdivisionFirst ℓ hpos (P.partner a)
      else edgeSubdivisionLast ℓ hpos (P.partner a) := by
  by_cases hd : P.edgeHolonomy a = true
  · rw [if_pos hd]
    apply edgeSubdivisionSlot_ext
    · rfl
    · simp [edgeSubdivisionMate_val, edgeSubdivisionLast, edgeSubdivisionFirst, hd]
  · rw [if_neg hd]
    apply edgeSubdivisionSlot_ext
    · rfl
    · simp [edgeSubdivisionMate_val, edgeSubdivisionLast, hd, hpairLength]

/-- The two literal core endpoints occur at different path positions. -/
def edgeSubdivisionFlagEmbedding : α × Bool ↪ EdgeSubdivisionSlots ℓ × Bool where
  toFun f := if f.2 then (edgeSubdivisionLast ℓ hpos f.1, true)
    else (edgeSubdivisionFirst ℓ hpos f.1, false)
  inj' := by
    intro f g h
    have hf : (if f.2 then (edgeSubdivisionLast ℓ hpos f.1, true)
        else (edgeSubdivisionFirst ℓ hpos f.1, false)).1.1 = f.1 := by cases f.2 <;> rfl
    have hg : (if g.2 then (edgeSubdivisionLast ℓ hpos g.1, true)
        else (edgeSubdivisionFirst ℓ hpos g.1, false)).1.1 = g.1 := by cases g.2 <;> rfl
    have hfb : (if f.2 then (edgeSubdivisionLast ℓ hpos f.1, true)
        else (edgeSubdivisionFirst ℓ hpos f.1, false)).2 = f.2 := by cases f.2 <;> rfl
    have hgb : (if g.2 then (edgeSubdivisionLast ℓ hpos g.1, true)
        else (edgeSubdivisionFirst ℓ hpos g.1, false)).2 = g.2 := by cases g.2 <;> rfl
    exact Prod.ext (hf.symm.trans ((congrArg (fun z => z.1.1) h).trans hg))
      (hfb.symm.trans ((congrArg Prod.snd h).trans hgb))

@[simp] theorem edgeSubdivisionFlagEmbedding_start (a : α) :
    edgeSubdivisionFlagEmbedding ℓ hpos (a, false) = (edgeSubdivisionFirst ℓ hpos a, false) := rfl

@[simp] theorem edgeSubdivisionFlagEmbedding_end (a : α) :
    edgeSubdivisionFlagEmbedding ℓ hpos (a, true) = (edgeSubdivisionLast ℓ hpos a, true) := rfl

@[simp] theorem edgeSubdivisionFlagEmbedding_endpoint (f : α × Bool) :
    (edgeSubdivisionFlagEmbedding ℓ hpos f).2 = f.2 := by
  rcases f with ⟨a, b⟩
  cases b <;> rfl

theorem edgeSubdivisionFlagEmbedding_corner (σ : EdgeSubdivisionSlots ℓ → Bool)
    (f : P.Flag) :
    edgeSubdivisionFlagEmbedding ℓ hpos ((P.flagMap next).r1 f) =
      ((P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap
        (edgeSubdivisionNext ℓ hpos next)).r1 (edgeSubdivisionFlagEmbedding ℓ hpos f) := by
  rcases f with ⟨a, b⟩
  cases b with
  | false =>
      change (edgeSubdivisionLast ℓ hpos (next.symm a), true) =
        ((edgeSubdivisionNext ℓ hpos next).symm (edgeSubdivisionFirst ℓ hpos a), true)
      rw [edgeSubdivisionNext_symm_first]
  | true =>
      change (edgeSubdivisionFirst ℓ hpos (next a), false) =
        (edgeSubdivisionNext ℓ hpos next (edgeSubdivisionLast ℓ hpos a), false)
      rw [edgeSubdivisionNext_last]

theorem edgeSubdivisionFlagEmbedding_strip (σ : EdgeSubdivisionSlots ℓ → Bool)
    (hσ : P.EdgeSubdivisionSigns ℓ hpairLength σ) (f : P.Flag) :
    edgeSubdivisionFlagEmbedding ℓ hpos (P.across f) =
      (P.edgeSubdivisionPairing ℓ hpairLength σ).across (edgeSubdivisionFlagEmbedding ℓ hpos f) := by
  rcases f with ⟨a, b⟩
  rw [P.across_edgeHolonomy a b]
  cases b with
  | false =>
      rw [edgeSubdivisionFlagEmbedding_start,
        P.edgeSubdivisionPairing_across ℓ hpairLength σ hσ
          (edgeSubdivisionFirst ℓ hpos a) false]
      change edgeSubdivisionFlagEmbedding ℓ hpos (P.partner a, Bool.xor false (P.edgeHolonomy a)) =
        (P.edgeSubdivisionMate ℓ hpairLength (edgeSubdivisionFirst ℓ hpos a),
          Bool.xor false (P.edgeHolonomy a))
      rw [P.edgeSubdivisionMate_first ℓ hpairLength hpos a]
      cases hd : P.edgeHolonomy a <;> simp [hd, edgeSubdivisionFlagEmbedding]
  | true =>
      rw [edgeSubdivisionFlagEmbedding_end,
        P.edgeSubdivisionPairing_across ℓ hpairLength σ hσ
          (edgeSubdivisionLast ℓ hpos a) true]
      change edgeSubdivisionFlagEmbedding ℓ hpos (P.partner a, Bool.xor true (P.edgeHolonomy a)) =
        (P.edgeSubdivisionMate ℓ hpairLength (edgeSubdivisionLast ℓ hpos a),
          Bool.xor true (P.edgeHolonomy a))
      rw [P.edgeSubdivisionMate_last ℓ hpairLength hpos a]
      cases hd : P.edgeHolonomy a <;> simp [hd, edgeSubdivisionFlagEmbedding]

/-- Changing auxiliary raw signs while preserving the actual paired XOR
does not change any endpoint, corner or strip move. -/
def edgeSubdivisionSignsFlagIso (σ : EdgeSubdivisionSlots ℓ → Bool)
    (hσ : P.EdgeSubdivisionSigns ℓ hpairLength σ) :
    FlagIso ((P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap (edgeSubdivisionNext ℓ hpos next))
      ((P.edgeSubdivisionPairing ℓ hpairLength (fun s => P.transpose s.1)).flagMap
        (edgeSubdivisionNext ℓ hpos next)) where
  equiv := Equiv.refl _
  map0 _ := rfl
  map1 _ := rfl
  map2 f := by
    rcases f with ⟨s, b⟩
    exact (P.edgeSubdivisionPairing_across ℓ hpairLength σ hσ s b).trans
      (P.edgeSubdivisionPairing_across ℓ hpairLength (fun s => P.transpose s.1)
        (P.edgeSubdivisionCanonicalSigns ℓ hpairLength) s b).symm

theorem edgeSubdivisionFirst_eq_last_of_one (hone : ∀ a, ℓ a = 1) (a : α) :
    edgeSubdivisionFirst ℓ hpos a = edgeSubdivisionLast ℓ hpos a := by
  apply edgeSubdivisionSlot_ext
  · rfl
  · simp [edgeSubdivisionFirst, edgeSubdivisionLast, hone a]

/-- In the length-one case every actual segment flag is its original core
endpoint. The auxiliary raw signs may still differ from the core signs. -/
def edgeSubdivisionOneEquiv (hone : ∀ a, ℓ a = 1) :
    α × Bool ≃ EdgeSubdivisionSlots ℓ × Bool :=
  Equiv.ofBijective (edgeSubdivisionFlagEmbedding ℓ hpos)
    ⟨(edgeSubdivisionFlagEmbedding ℓ hpos).injective, by
      rintro ⟨⟨a, i⟩, b⟩
      refine ⟨(a, b), ?_⟩
      cases b <;> apply Prod.ext
      · apply edgeSubdivisionSlot_ext
        · rfl
        · have hi := i.isLt
          have hz := hone a
          change 0 = i.val
          omega
      · rfl
      · apply edgeSubdivisionSlot_ext
        · rfl
        · have hi := i.isLt
          have hz := hone a
          change ℓ a - 1 = i.val
          omega
      · rfl⟩

/-- Length-one subdivision is the actual core flag map, with no equality
condition on individual auxiliary transpose bits. -/
def edgeSubdivisionOneFlagIso (hone : ∀ a, ℓ a = 1)
    (σ : EdgeSubdivisionSlots ℓ → Bool) (hσ : P.EdgeSubdivisionSigns ℓ hpairLength σ) :
    FlagIso (P.flagMap next)
      ((P.edgeSubdivisionPairing ℓ hpairLength σ).flagMap (edgeSubdivisionNext ℓ hpos next)) where
  equiv := edgeSubdivisionOneEquiv ℓ hpos hone
  map0 f := by
    rcases f with ⟨a, b⟩
    cases b with
    | false =>
        change (edgeSubdivisionLast ℓ hpos a, true) = (edgeSubdivisionFirst ℓ hpos a, true)
        rw [edgeSubdivisionFirst_eq_last_of_one ℓ hpos hone a]
    | true =>
        change (edgeSubdivisionFirst ℓ hpos a, false) = (edgeSubdivisionLast ℓ hpos a, false)
        rw [edgeSubdivisionFirst_eq_last_of_one ℓ hpos hone a]
  map1 := P.edgeSubdivisionFlagEmbedding_corner ℓ hpairLength hpos next σ
  map2 := P.edgeSubdivisionFlagEmbedding_strip ℓ hpairLength hpos σ hσ

@[simp] theorem edgeSubdivisionOneFlagIso_apply (hone : ∀ a, ℓ a = 1)
    (σ : EdgeSubdivisionSlots ℓ → Bool) (hσ : P.EdgeSubdivisionSigns ℓ hpairLength σ)
    (f : P.Flag) :
    (P.edgeSubdivisionOneFlagIso ℓ hpairLength hpos next hone σ hσ).equiv f =
      edgeSubdivisionFlagEmbedding ℓ hpos f := rfl

end Boundary

end

end GinibreProducts.Ribbon.SignedPairing
