import GinibreProducts.Ribbon.SignedLeaf
import GinibreProducts.Ribbon.SignedRelabel
import Mathlib.Data.Finset.Max
import Lean.Elab.Tactic.Omega

/-! # Literal ordinal coordinates for deleting one adjacent matching pair -/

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

/-- A nonempty literal noncrossing involution has a pair at consecutive
positions. The proof chooses the last opening, without cyclic rotation. -/
theorem linear_exists_adjacent {N : ℕ} (P : SignedPairing (Fin N))
    (hN : 0 < N) (hn : P.LinearNoncrossing) :
    ∃ a : Fin N, (P.partner a).val = a.val + 1 := by
  classical
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let openings := Finset.univ.filter (fun a : Fin N => a.val < (P.partner a).val)
  have hz : (0 : Fin N).val < (P.partner 0).val := by
    have hne : (P.partner 0).val ≠ 0 := by
      intro h
      exact P.free 0 (Fin.ext (by simpa only [Fin.val_zero] using h))
    simp only [Fin.val_zero]
    omega
  have hnonempty : openings.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image openings Fin.val hnonempty
  have ha' : a.val < (P.partner a).val := (Finset.mem_filter.mp ha).2
  refine ⟨a, ?_⟩
  by_contra hnot
  have hgap : a.val + 1 < (P.partner a).val := by omega
  let x : Fin N := ⟨a.val + 1, lt_trans hgap (P.partner a).isLt⟩
  have hxval : x.val = a.val + 1 := rfl
  have hinside := P.linear_partner_inside hn a x (by omega) (by omega)
  have hne : (P.partner x).val ≠ x.val := fun h => P.free x (Fin.ext h)
  have hopen : x.val < (P.partner x).val := by omega
  have hxmem : x ∈ openings := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hopen⟩
  have := hmax x hxmem
  omega

variable {M : ℕ}

/-- Insert the two omitted ordinal positions immediately at `a` and `a+1`. -/
def skipTwo (a : Fin (M + 1)) (i : Fin M) : Fin (M + 2) :=
  ⟨if i.val < a.val then i.val else i.val + 2, by
    have := i.isLt
    split_ifs <;> omega⟩

@[simp] theorem skipTwo_val (a : Fin (M + 1)) (i : Fin M) :
    (skipTwo a i).val = if i.val < a.val then i.val else i.val + 2 := rfl

theorem skipTwo_strictMono (a : Fin (M + 1)) : StrictMono (skipTwo a) := by
  intro i j hij
  change i.val < j.val at hij
  change (if i.val < a.val then i.val else i.val + 2) <
    (if j.val < a.val then j.val else j.val + 2)
  split_ifs <;> omega

theorem skipTwo_avoids (a : Fin (M + 1)) (i : Fin M) :
    skipTwo a i ≠ a.castSucc ∧ skipTwo a i ≠ a.succ := by
  constructor <;> intro h
  · have hv := congrArg Fin.val h
    change (if i.val < a.val then i.val else i.val + 2) = a.val at hv
    split_ifs at hv <;> omega
  · have hv := congrArg Fin.val h
    change (if i.val < a.val then i.val else i.val + 2) = a.val + 1 at hv
    split_ifs at hv <;> omega

theorem skipTwo_surjective (a : Fin (M + 1)) (x : Fin (M + 2))
    (hx : x ≠ a.castSucc ∧ x ≠ a.succ) : ∃ i : Fin M, skipTwo a i = x := by
  have hleft : x.val ≠ a.val := fun h => hx.1 (Fin.ext h)
  have hright : x.val ≠ a.val + 1 := fun h => hx.2 (Fin.ext h)
  have hxa := x.isLt
  have ha := a.isLt
  by_cases hlt : x.val < a.val
  · let i : Fin M := ⟨x.val, by omega⟩
    refine ⟨i, ?_⟩
    apply Fin.ext
    change (if x.val < a.val then x.val else x.val + 2) = x.val
    rw [if_pos hlt]
  · let i : Fin M := ⟨x.val - 2, by omega⟩
    refine ⟨i, ?_⟩
    apply Fin.ext
    change (if x.val - 2 < a.val then x.val - 2 else x.val - 2 + 2) = x.val
    rw [if_neg (by omega)]
    omega

/-- All and only the two omitted literal positions are removed. -/
def skipTwoEquiv (a : Fin (M + 1)) :
    Fin M ≃ {x : Fin (M + 2) // x ≠ a.castSucc ∧ x ≠ a.succ} :=
  Equiv.ofBijective (fun i => ⟨skipTwo a i, skipTwo_avoids a i⟩)
    ⟨by
      intro i j hij
      exact (skipTwo_strictMono a).injective (congrArg Subtype.val hij),
    by
      intro x
      obtain ⟨i, hi⟩ := skipTwo_surjective a x.val x.property
      exact ⟨i, Subtype.ext hi⟩⟩

variable (P : SignedPairing (Fin (M + 2))) (a : Fin (M + 1))
    (hpair : P.partner a.castSucc = a.succ)

def linearSurvivorEquiv : Fin M ≃ P.SurvivingSide a.castSucc :=
  Equiv.ofBijective
    (fun i => ⟨skipTwo a i, (skipTwo_avoids a i).1,
      by simpa only [hpair] using (skipTwo_avoids a i).2⟩)
    ⟨by
      intro i j hij
      exact (skipTwo_strictMono a).injective (congrArg Subtype.val hij),
    by
      intro x
      have hx : x.val ≠ a.castSucc ∧ x.val ≠ a.succ :=
        ⟨x.property.1, by simpa only [hpair] using x.property.2⟩
      obtain ⟨i, hi⟩ := skipTwo_surjective a x.val hx
      exact ⟨i, Subtype.ext hi⟩⟩

@[simp] theorem linearSurvivorEquiv_val (i : Fin M) :
    (linearSurvivorEquiv P a hpair i).val = skipTwo a i := rfl

/-- Restrict the actual matching and retain the original finite order. -/
def linearDeletePair : SignedPairing (Fin M) :=
  (P.survivingPairing a.castSucc).relabel (linearSurvivorEquiv P a hpair).symm

theorem linearDeletePair_partner (i : Fin M) :
    skipTwo a ((linearDeletePair P a hpair).partner i) = P.partner (skipTwo a i) := by
  let e := linearSurvivorEquiv P a hpair
  change (e (e.symm ((P.survivingPairing a.castSucc).partner (e i)))).val =
    P.partner (skipTwo a i)
  exact congrArg Subtype.val (e.apply_symm_apply _)

@[simp] theorem linearDeletePair_transpose (i : Fin M) :
    (linearDeletePair P a hpair).transpose i = P.transpose (skipTwo a i) := rfl

theorem linearDeletePair_noncrossing (hn : P.LinearNoncrossing) :
    (linearDeletePair P a hpair).LinearNoncrossing := by
  intro i j hcross
  apply hn (skipTwo a i) (skipTwo a j)
  rw [← linearDeletePair_partner P a hpair i, ← linearDeletePair_partner P a hpair j]
  exact ⟨(skipTwo_strictMono a) hcross.1,
    (skipTwo_strictMono a) hcross.2.1, (skipTwo_strictMono a) hcross.2.2⟩

theorem linearDeletePair_opposite (hsign : P.OppositePartners) :
    (linearDeletePair P a hpair).OppositePartners := by
  intro i
  simp only [linearDeletePair_transpose]
  rw [linearDeletePair_partner]
  exact hsign (skipTwo a i)

end

end GinibreProducts.Ribbon.SignedPairing
