import GinibreProducts.Ribbon.BoundaryGap

/-!
# Original consecutive subintervals of a deleted boundary gap

A consecutive sequence of deleted original occurrences which arrives at
one retained endpoint has consecutive indices in that endpoint's literal
gap.  It cannot wrap across the retained endpoint.  This gives an ordinary
convex interval of finite indices, without choosing a colour period or an
orbit enumeration.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FirstReturn.BoundaryGap

variable {α : Type*} (p : Equiv.Perm α) (A : Set α) (b a : α) (n : ℕ)
    (hb : b ∈ A) (hfirst : IsFirst p A b n) (hend : (p^[n]) b = a)
    {N : ℕ} (f : Fin N → α)
    (harrival : ∀ i, Arrival p A (f i) a) (hdeleted : ∀ i, f i ∉ A)

/-- The coordinate of this very original occurrence in the deleted gap. -/
noncomputable def subintervalIndex (i : Fin N) : Fin (n - 1) :=
  (deletedGapEquiv p A b a n hb hfirst hend).symm
    ⟨f i, harrival i, hdeleted i⟩

@[simp] theorem subintervalIndex_iterate (i : Fin N) :
    (p^[(subintervalIndex p A b a n hb hfirst hend f harrival hdeleted i).val + 1]) b =
      f i := by
  have h := congrArg Subtype.val
    ((deletedGapEquiv p A b a n hb hfirst hend).apply_symm_apply
      ⟨f i, harrival i, hdeleted i⟩)
  exact h

variable (hstep : ∀ i : Fin (N - 1),
    f ⟨i.val + 1, by omega⟩ = p (f ⟨i.val, by omega⟩))

include hstep

/-- An original next step remains a next step in the finite deleted gap.
The last deleted occurrence cannot advance to another deleted occurrence
by crossing the final retained point. -/
theorem subintervalIndex_succ (i : Fin (N - 1)) :
    (subintervalIndex p A b a n hb hfirst hend f harrival hdeleted
      ⟨i.val + 1, by omega⟩).val =
        (subintervalIndex p A b a n hb hfirst hend f harrival hdeleted
          ⟨i.val, by omega⟩).val + 1 := by
  let j : Fin N := ⟨i.val, by omega⟩
  let k : Fin N := ⟨i.val + 1, by omega⟩
  let e := subintervalIndex p A b a n hb hfirst hend f harrival hdeleted
  have hj := subintervalIndex_iterate p A b a n hb hfirst hend f harrival hdeleted j
  have hk : (p^[(e j).val + 2]) b = f k := by
    rw [show (e j).val + 2 = ((e j).val + 1) + 1 by omega,
      Function.iterate_succ_apply', hj]
    exact (hstep i).symm
  have hlt : (e j).val + 2 < n := by
    have hle : (e j).val + 2 ≤ n := by
      have := (e j).isLt
      omega
    by_contra hn
    have heq : (e j).val + 2 = n := by omega
    have hfa : f k = a := (hk.symm.trans (congrArg (fun m => (p^[m]) b) heq)).trans hend
    exact hdeleted k (hfa.symm ▸ (hend ▸ hfirst.hit))
  let w : Fin (n - 1) := ⟨(e j).val + 1, by omega⟩
  have hekw : e k = w := by
    apply (deletedGapEquiv p A b a n hb hfirst hend).injective
    apply Subtype.ext
    have hleft := subintervalIndex_iterate p A b a n hb hfirst hend f harrival hdeleted k
    change (p^[(e k).val + 1]) b = (p^[w.val + 1]) b
    rw [hleft]
    exact hk.symm
  change (e k).val = (e j).val + 1
  rw [hekw]

/-- The finite coordinate is the original offset plus the original distance. -/
theorem subintervalIndex_affine (hN : 0 < N) (i : Fin N) :
    (subintervalIndex p A b a n hb hfirst hend f harrival hdeleted i).val =
      (subintervalIndex p A b a n hb hfirst hend f harrival hdeleted ⟨0, hN⟩).val + i.val := by
  let e := subintervalIndex p A b a n hb hfirst hend f harrival hdeleted
  have main : ∀ m : ℕ, ∀ hm : m < N,
      (e ⟨m, hm⟩).val = (e ⟨0, hN⟩).val + m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro hm
        have hs := subintervalIndex_succ p A b a n hb hfirst hend f harrival hdeleted
          hstep (⟨m, by omega⟩ : Fin (N - 1))
        have hi := ih (by omega)
        change (e ⟨m + 1, hm⟩).val = (e ⟨0, hN⟩).val + (m + 1)
        change (e ⟨m + 1, by omega⟩).val = (e ⟨m, by omega⟩).val + 1 at hs
        omega
  exact main i.val i.isLt

/-- The image consists of every original position between the two endpoints. -/
theorem subintervalIndex_range_iff (hN : 0 < N) (j : Fin (n - 1)) :
    (∃ i : Fin N,
      subintervalIndex p A b a n hb hfirst hend f harrival hdeleted i = j) ↔
    (subintervalIndex p A b a n hb hfirst hend f harrival hdeleted ⟨0, hN⟩).val ≤ j.val ∧
      j.val < (subintervalIndex p A b a n hb hfirst hend f harrival hdeleted ⟨0, hN⟩).val + N := by
  let e := subintervalIndex p A b a n hb hfirst hend f harrival hdeleted
  change (∃ i : Fin N, e i = j) ↔
    (e ⟨0, hN⟩).val ≤ j.val ∧ j.val < (e ⟨0, hN⟩).val + N
  constructor
  · rintro ⟨i, rfl⟩
    have hi := subintervalIndex_affine p A b a n hb hfirst hend f harrival hdeleted hstep hN i
    change (e i).val = (e ⟨0, hN⟩).val + i.val at hi
    have := i.isLt
    exact ⟨by omega, by omega⟩
  · rintro ⟨hlo, hhi⟩
    let i : Fin N := ⟨j.val - (e ⟨0, hN⟩).val, by omega⟩
    refine ⟨i, Fin.ext ?_⟩
    have hi := subintervalIndex_affine p A b a n hb hfirst hend f harrival hdeleted hstep hN i
    change (e i).val = j.val
    change (e i).val = (e ⟨0, hN⟩).val + i.val at hi
    have hiv : i.val = j.val - (e ⟨0, hN⟩).val := rfl
    omega

theorem subintervalIndex_strictMono (hN : 0 < N) :
    StrictMono (subintervalIndex p A b a n hb hfirst hend f harrival hdeleted) := by
  intro i j hij
  have hi := subintervalIndex_affine p A b a n hb hfirst hend f harrival hdeleted hstep hN i
  have hj := subintervalIndex_affine p A b a n hb hfirst hend f harrival hdeleted hstep hN j
  change i.val < j.val at hij
  change (subintervalIndex p A b a n hb hfirst hend f harrival hdeleted i).val <
    (subintervalIndex p A b a n hb hfirst hend f harrival hdeleted j).val
  omega

end GinibreProducts.Ribbon.FirstReturn.BoundaryGap

namespace GinibreProducts.Ribbon

/-- A literal consecutive interval closed under the original matching.
The local noncrossing property will be supplied by the actual component
tree, after deriving its matching and interval from the original map. -/
structure LinearMatchingInterval {L : ℕ} (P : Fin L → Fin L) where
  length : ℕ
  offset : ℕ
  position : Fin length → Fin L
  mate : Fin length → Fin length
  position_val : ∀ i, (position i).val = offset + i.val
  partner_image : ∀ i, P (position i) = position (mate i)
  noncrossing : ∀ a c, ¬ (a < c ∧ c < mate a ∧ mate a < mate c)

namespace LinearMatchingInterval

variable {L : ℕ} {P : Fin L → Fin L} (I : LinearMatchingInterval P)

theorem between_mem_range (a b : Fin I.length) (j : Fin L)
    (ha : I.position a < j) (hb : j < I.position b) :
    ∃ c : Fin I.length, I.position c = j := by
  have hva := I.position_val a
  have hvb := I.position_val b
  have hab := b.isLt
  change (I.position a).val < j.val at ha
  change j.val < (I.position b).val at hb
  let c : Fin I.length := ⟨j.val - I.offset, by omega⟩
  refine ⟨c, Fin.ext ?_⟩
  have hvc := I.position_val c
  have hcv : c.val = j.val - I.offset := rfl
  omega

/-- An interval cover by actual paired components transfers noncrossing
to the entire finite corner word. Overlapping components need not be
classified or counted in order to prove this implication. -/
theorem noncrossing_of_cover
    (hcover : ∀ a : Fin L, ∃ I : LinearMatchingInterval P,
      ∃ i : Fin I.length, I.position i = a) :
    ∀ a c : Fin L, ¬ (a < c ∧ c < P a ∧ P a < P c) := by
  intro a c h
  obtain ⟨I, i, hi⟩ := hcover a
  have hp : P a = I.position (I.mate i) := by
    rw [← hi]
    exact I.partner_image i
  obtain ⟨j, hj⟩ := I.between_mem_range i (I.mate i) c
    (by rw [hi]; exact h.1) (by rw [← hp]; exact h.2.1)
  have hq : P c = I.position (I.mate j) := by
    rw [← hj]
    exact I.partner_image j
  have h₁ : (I.position i).val < (I.position j).val := by
    rw [hi, hj]
    exact h.1
  have h₂ : (I.position j).val < (I.position (I.mate i)).val := by
    rw [hj, ← hp]
    exact h.2.1
  have h₃ : (I.position (I.mate i)).val < (I.position (I.mate j)).val := by
    rw [← hp, ← hq]
    exact h.2.2
  rw [I.position_val, I.position_val] at h₁ h₂ h₃
  exact I.noncrossing i j ⟨by change i.val < j.val; omega,
    by change j.val < (I.mate i).val; omega,
    by change (I.mate i).val < (I.mate j).val; omega⟩

end LinearMatchingInterval
end GinibreProducts.Ribbon
