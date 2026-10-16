import GinibreProducts.Ribbon.BoundaryExpansion
import GinibreProducts.Ribbon.SignedLeaf
import Lean.Elab.Tactic.Omega

/-! # Literal expanded-slot coordinates after removing one adjacent pair -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

noncomputable section

variable {α : Type*} [DecidableEq α]

def boundaryDeleteLength (ℓ : α → ℕ) (a : α) (b : α) : ℕ :=
  if b = a then ℓ b - 2 else ℓ b

def boundaryDeleteFirst (ℓ : α → ℕ) (a : α) (r : ℕ) (hr : r + 1 < ℓ a) :
    BoundarySlots ℓ := ⟨a, ⟨r, by omega⟩⟩

def boundaryDeleteSecond (ℓ : α → ℕ) (a : α) (r : ℕ) (hr : r + 1 < ℓ a) :
    BoundarySlots ℓ := ⟨a, ⟨r + 1, by omega⟩⟩

/-- The original face label is fixed; the ordinal map skips exactly `r,r+1`
in the selected face and fixes every other literal position. -/
def boundaryDeleteSlot (ℓ : α → ℕ) (a : α) (r : ℕ) (hr : r + 1 < ℓ a)
    (t : BoundarySlots (boundaryDeleteLength ℓ a)) : BoundarySlots ℓ :=
  ⟨t.1, ⟨if t.1 = a ∧ r ≤ t.2.val then t.2.val + 2 else t.2.val, by
    have ht := t.2.isLt
    by_cases ha : t.1 = a
    · have heq := congrArg ℓ ha
      simp [boundaryDeleteLength, ha] at ht
      split_ifs <;> omega
    · simp [boundaryDeleteLength, ha] at ht
      rw [if_neg (fun h => ha h.1)]
      omega⟩⟩

@[simp] theorem boundaryDeleteSlot_face
    (ℓ : α → ℕ) (a : α) (r : ℕ) (hr : r + 1 < ℓ a)
    (t : BoundarySlots (boundaryDeleteLength ℓ a)) :
    (boundaryDeleteSlot ℓ a r hr t).1 = t.1 := rfl

@[simp] theorem boundaryDeleteSlot_val
    (ℓ : α → ℕ) (a : α) (r : ℕ) (hr : r + 1 < ℓ a)
    (t : BoundarySlots (boundaryDeleteLength ℓ a)) :
    (boundaryDeleteSlot ℓ a r hr t).2.val =
      if t.1 = a ∧ r ≤ t.2.val then t.2.val + 2 else t.2.val := rfl

theorem boundaryDeleteSlot_injective
    (ℓ : α → ℕ) (a : α) (r : ℕ) (hr : r + 1 < ℓ a) :
    Function.Injective (boundaryDeleteSlot ℓ a r hr) := by
  rintro ⟨b, i⟩ ⟨c, j⟩ hij
  have hbc := congrArg Sigma.fst hij
  change b = c at hbc
  subst c
  apply congrArg (fun k : Fin (boundaryDeleteLength ℓ a b + 1) =>
    (⟨b, k⟩ : BoundarySlots (boundaryDeleteLength ℓ a)))
  apply Fin.ext
  have hv := congrArg (fun t : BoundarySlots ℓ => t.2.val) hij
  change (if b = a ∧ r ≤ i.val then i.val + 2 else i.val) =
    (if b = a ∧ r ≤ j.val then j.val + 2 else j.val) at hv
  by_cases hb : b = a <;> by_cases hi : r ≤ i.val <;> by_cases hj : r ≤ j.val <;>
    simp [hb, hi, hj] at hv <;> omega

theorem boundaryDeleteSlot_avoids
    (ℓ : α → ℕ) (a : α) (r : ℕ) (hr : r + 1 < ℓ a)
    (t : BoundarySlots (boundaryDeleteLength ℓ a)) :
    boundaryDeleteSlot ℓ a r hr t ≠ boundaryDeleteFirst ℓ a r hr ∧
      boundaryDeleteSlot ℓ a r hr t ≠ boundaryDeleteSecond ℓ a r hr := by
  constructor <;> intro h
  · have ha := congrArg Sigma.fst h
    change t.1 = a at ha
    have hv := congrArg (fun t : BoundarySlots ℓ => t.2.val) h
    change (if t.1 = a ∧ r ≤ t.2.val then t.2.val + 2 else t.2.val) = r at hv
    by_cases hi : r ≤ t.2.val <;> simp [ha, hi] at hv <;> omega
  · have ha := congrArg Sigma.fst h
    change t.1 = a at ha
    have hv := congrArg (fun t : BoundarySlots ℓ => t.2.val) h
    change (if t.1 = a ∧ r ≤ t.2.val then t.2.val + 2 else t.2.val) = r + 1 at hv
    by_cases hi : r ≤ t.2.val <;> simp [ha, hi] at hv <;> omega

theorem boundaryDeleteSlot_surjective
    (ℓ : α → ℕ) (a : α) (r : ℕ) (hr : r + 1 < ℓ a)
    (t : BoundarySlots ℓ)
    (ht : t ≠ boundaryDeleteFirst ℓ a r hr ∧ t ≠ boundaryDeleteSecond ℓ a r hr) :
    ∃ u : BoundarySlots (boundaryDeleteLength ℓ a), boundaryDeleteSlot ℓ a r hr u = t := by
  rcases t with ⟨b, j⟩
  by_cases hb : b = a
  · subst b
    have hne0 : j.val ≠ r := by
      intro h
      apply ht.1
      apply congrArg (fun k : Fin (ℓ a + 1) => (⟨a, k⟩ : BoundarySlots ℓ))
      exact Fin.ext h
    have hne1 : j.val ≠ r + 1 := by
      intro h
      apply ht.2
      apply congrArg (fun k : Fin (ℓ a + 1) => (⟨a, k⟩ : BoundarySlots ℓ))
      exact Fin.ext h
    have hj := j.isLt
    by_cases hlt : j.val < r
    · let i : Fin (boundaryDeleteLength ℓ a a + 1) :=
        ⟨j.val, by simp [boundaryDeleteLength]; omega⟩
      refine ⟨⟨a, i⟩, ?_⟩
      apply congrArg (fun k : Fin (ℓ a + 1) => (⟨a, k⟩ : BoundarySlots ℓ))
      apply Fin.ext
      change (if a = a ∧ r ≤ j.val then j.val + 2 else j.val) = j.val
      rw [if_neg (by omega)]
    · let i : Fin (boundaryDeleteLength ℓ a a + 1) :=
        ⟨j.val - 2, by simp [boundaryDeleteLength]; omega⟩
      refine ⟨⟨a, i⟩, ?_⟩
      apply congrArg (fun k : Fin (ℓ a + 1) => (⟨a, k⟩ : BoundarySlots ℓ))
      apply Fin.ext
      change (if a = a ∧ r ≤ j.val - 2 then j.val - 2 + 2 else j.val - 2) = j.val
      rw [if_pos ⟨rfl, by omega⟩]
      omega
  · let i : Fin (boundaryDeleteLength ℓ a b + 1) :=
      ⟨j.val, by simpa only [boundaryDeleteLength, if_neg hb] using j.isLt⟩
    refine ⟨⟨b, i⟩, ?_⟩
    apply congrArg (fun k : Fin (ℓ b + 1) => (⟨b, k⟩ : BoundarySlots ℓ))
    apply Fin.ext
    change (if b = a ∧ r ≤ j.val then j.val + 2 else j.val) = j.val
    rw [if_neg (fun h => hb h.1)]

theorem boundaryDeleteSlot_last
    (ℓ : α → ℕ) (a : α) (r : ℕ) (hr : r + 1 < ℓ a) (b : α) :
    boundaryDeleteSlot ℓ a r hr ⟨b, Fin.last (boundaryDeleteLength ℓ a b)⟩ =
      ⟨b, Fin.last (ℓ b)⟩ := by
  apply congrArg (fun k : Fin (ℓ b + 1) => (⟨b, k⟩ : BoundarySlots ℓ))
  apply Fin.ext
  change (if b = a ∧ r ≤ boundaryDeleteLength ℓ a b
    then boundaryDeleteLength ℓ a b + 2 else boundaryDeleteLength ℓ a b) = ℓ b
  by_cases hb : b = a
  · subst b
    have hlen : boundaryDeleteLength ℓ a a = ℓ a - 2 := by simp [boundaryDeleteLength]
    rw [hlen, if_pos ⟨rfl, by omega⟩]
    omega
  · simp only [boundaryDeleteLength, if_neg hb]
    rw [if_neg (fun h => hb h.1)]

/-- The smaller exact position type is equivalent to the actual surviving
sides of any pairing having the specified removed adjacent pair. -/
def boundaryDeleteEquiv
    (ℓ : α → ℕ) (a : α) (r : ℕ) (hr : r + 1 < ℓ a)
    (R : SignedPairing (BoundarySlots ℓ))
    (hpair : R.partner (boundaryDeleteFirst ℓ a r hr) = boundaryDeleteSecond ℓ a r hr) :
    BoundarySlots (boundaryDeleteLength ℓ a) ≃ R.SurvivingSide (boundaryDeleteFirst ℓ a r hr) :=
  Equiv.ofBijective
    (fun u => ⟨boundaryDeleteSlot ℓ a r hr u,
      (boundaryDeleteSlot_avoids ℓ a r hr u).1,
      by simpa only [hpair] using (boundaryDeleteSlot_avoids ℓ a r hr u).2⟩)
    ⟨by
      intro u v huv
      exact boundaryDeleteSlot_injective ℓ a r hr (congrArg Subtype.val huv),
    by
      intro t
      have ht : t.val ≠ boundaryDeleteFirst ℓ a r hr ∧
          t.val ≠ boundaryDeleteSecond ℓ a r hr :=
        ⟨t.property.1, by simpa only [hpair] using t.property.2⟩
      obtain ⟨u, hu⟩ := boundaryDeleteSlot_surjective ℓ a r hr t.val ht
      exact ⟨u, Subtype.ext hu⟩⟩

@[simp] theorem boundaryDeleteEquiv_val
    (ℓ : α → ℕ) (a : α) (r : ℕ) (hr : r + 1 < ℓ a)
    (R : SignedPairing (BoundarySlots ℓ))
    (hpair : R.partner (boundaryDeleteFirst ℓ a r hr) = boundaryDeleteSecond ℓ a r hr)
    (u : BoundarySlots (boundaryDeleteLength ℓ a)) :
    (boundaryDeleteEquiv ℓ a r hr R hpair u).val = boundaryDeleteSlot ℓ a r hr u := rfl

omit [DecidableEq α] in
theorem boundarySlot_ext_of_face_val {ℓ : α → ℕ} {t u : BoundarySlots ℓ}
    (hf : t.1 = u.1) (hv : t.2.val = u.2.val) : t = u := by
  rcases t with ⟨a, i⟩
  rcases u with ⟨b, j⟩
  change a = b at hf
  subst b
  apply congrArg (fun k : Fin (ℓ a + 1) => (⟨a, k⟩ : BoundarySlots ℓ))
  exact Fin.ext hv

theorem boundaryDeleteSlot_interior
    (ℓ : α → ℕ) (a : α) (r : ℕ) (hr : r + 1 < ℓ a)
    (b : α) (i : Fin (boundaryDeleteLength ℓ a b)) :
    (boundaryDeleteSlot ℓ a r hr ⟨b, i.castSucc⟩).2.val < ℓ b := by
  have hi := i.isLt
  change (if b = a ∧ r ≤ i.val then i.val + 2 else i.val) < ℓ b
  by_cases hb : b = a
  · have hlen := congrArg ℓ hb
    simp [boundaryDeleteLength, hb] at hi
    by_cases hir : r ≤ i.val <;> simp [hb, hir] <;> omega
  · simp [boundaryDeleteLength, hb] at hi
    rw [if_neg (fun h => hb h.1)]
    exact hi

theorem boundaryDeleteSlot_val_lt_iff
    (ℓ : α → ℕ) (a : α) (r : ℕ) (hr : r + 1 < ℓ a)
    (t u : BoundarySlots (boundaryDeleteLength ℓ a)) (hface : t.1 = u.1) :
    (boundaryDeleteSlot ℓ a r hr t).2.val < (boundaryDeleteSlot ℓ a r hr u).2.val ↔
      t.2.val < u.2.val := by
  simp only [boundaryDeleteSlot_val]
  by_cases ht : t.1 = a
  · have hu : u.1 = a := hface.symm.trans ht
    by_cases hi : r ≤ t.2.val <;> by_cases hj : r ≤ u.2.val <;>
      simp [ht, hu, hi, hj] <;> omega
  · have hu : u.1 ≠ a := fun h => ht (hface.trans h)
    simp only [ht, hu, false_and, if_false]

omit [DecidableEq α] in
theorem boundaryExpandNext_apply_of_lt
    (ℓ : α → ℕ) (next : Equiv.Perm α) (t : BoundarySlots ℓ)
    (ht : t.2.val < ℓ t.1) :
    boundaryExpandNext ℓ next t = ⟨t.1, ⟨t.2.val + 1, by omega⟩⟩ := by
  rcases t with ⟨b, j⟩
  let i : Fin (ℓ b) := ⟨j.val, ht⟩
  have hj : j = i.castSucc := Fin.ext rfl
  calc
    _ = boundaryExpandNext ℓ next ⟨b, i.castSucc⟩ :=
      congrArg (boundaryExpandNext ℓ next)
        (congrArg (fun k : Fin (ℓ b + 1) => (⟨b, k⟩ : BoundarySlots ℓ)) hj)
    _ = _ := boundaryExpandNext_apply_interior ℓ next b i

/-- The smaller literal successor skips exactly the two removed original
positions. This is the same splice as the actual local leaf successor. -/
theorem boundaryDeleteSlot_next
    (ℓ : α → ℕ) (next : Equiv.Perm α) (a : α) (r : ℕ) (hr : r + 1 < ℓ a)
    (t : BoundarySlots (boundaryDeleteLength ℓ a)) :
    boundaryDeleteSlot ℓ a r hr (boundaryExpandNext (boundaryDeleteLength ℓ a) next t) =
      if boundaryExpandNext ℓ next (boundaryDeleteSlot ℓ a r hr t) =
          boundaryDeleteFirst ℓ a r hr
      then boundaryExpandNext ℓ next (boundaryDeleteSecond ℓ a r hr)
      else boundaryExpandNext ℓ next (boundaryDeleteSlot ℓ a r hr t) := by
  have hsecond : boundaryExpandNext ℓ next (boundaryDeleteSecond ℓ a r hr) =
      ⟨a, ⟨r + 2, by omega⟩⟩ := by
    exact boundaryExpandNext_apply_of_lt ℓ next _ hr
  rcases t with ⟨b, j⟩
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [boundaryDeleteSlot_last, boundaryExpandNext_apply_last,
      boundaryExpandNext_apply_last]
    by_cases hs : (⟨next b, 0⟩ : BoundarySlots ℓ) = boundaryDeleteFirst ℓ a r hr
    · rw [if_pos hs, hsecond]
      have hf := congrArg Sigma.fst hs
      have hv := congrArg (fun t : BoundarySlots ℓ => t.2.val) hs
      change next b = a at hf
      change 0 = r at hv
      apply boundarySlot_ext_of_face_val hf
      change (if next b = a ∧ r ≤ 0 then 2 else 0) = r + 2
      simp only [hf, hv.symm, Nat.zero_le, and_self, if_true, Nat.zero_add]
    · rw [if_neg hs]
      apply boundarySlot_ext_of_face_val
      · rfl
      · change (if next b = a ∧ r ≤ 0 then 2 else 0) = 0
        rw [if_neg (by
          rintro ⟨hf, hle⟩
          apply hs
          apply boundarySlot_ext_of_face_val hf
          change 0 = r
          omega)]
  · rw [boundaryExpandNext_apply_interior]
    have hold := boundaryExpandNext_apply_of_lt ℓ next
      (boundaryDeleteSlot ℓ a r hr ⟨b, i.castSucc⟩)
      (boundaryDeleteSlot_interior ℓ a r hr b i)
    by_cases hs : boundaryExpandNext ℓ next
        (boundaryDeleteSlot ℓ a r hr ⟨b, i.castSucc⟩) = boundaryDeleteFirst ℓ a r hr
    · rw [if_pos hs, hsecond]
      have hf := congrArg Sigma.fst (hold.symm.trans hs)
      have hv := congrArg (fun t : BoundarySlots ℓ => t.2.val) (hold.symm.trans hs)
      change b = a at hf
      change (if b = a ∧ r ≤ i.val then i.val + 2 else i.val) + 1 = r at hv
      apply boundarySlot_ext_of_face_val hf
      change (if b = a ∧ r ≤ i.val + 1 then i.val + 3 else i.val + 1) = r + 2
      by_cases hi : r ≤ i.val <;> by_cases hj : r ≤ i.val + 1 <;>
        simp [hf, hi, hj] at hv ⊢ <;> omega
    · rw [if_neg hs, hold]
      have hguard : ¬ (b = a ∧
          (if b = a ∧ r ≤ i.val then i.val + 2 else i.val) + 1 = r) := by
        rintro ⟨hf, hv⟩
        apply hs
        rw [hold]
        exact boundarySlot_ext_of_face_val hf hv
      apply boundarySlot_ext_of_face_val
      · rfl
      · change (if b = a ∧ r ≤ i.val + 1 then i.val + 3 else i.val + 1) =
          (if b = a ∧ r ≤ i.val then i.val + 2 else i.val) + 1
        by_cases hb : b = a <;> by_cases hi : r ≤ i.val <;> by_cases hj : r ≤ i.val + 1 <;>
          simp [hb, hi, hj] at hguard ⊢ <;> omega

end

end GinibreProducts.Ribbon.SignedPairing
