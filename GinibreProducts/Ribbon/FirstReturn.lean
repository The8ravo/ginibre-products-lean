import Mathlib.GroupTheory.Perm.Cycle.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# First hits of retained occurrences along a boundary circuit

A first arrival may stop at its starting occurrence. A positive first return
is the first arrival after one permutation step. Both conventions use the
same orbit certificates. The arrival fibre is the interval after the previous
retained occurrence through the next one.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FirstReturn

variable {α β : Type*}

structure IsFirst (p : α → α) (A : Set α) (x : α) (n : ℕ) : Prop where
  pos : 0 < n
  hit : (p^[n]) x ∈ A
  avoid : ∀ i, 0 < i → i < n → (p^[i]) x ∉ A

theorem IsFirst.unique {p : α → α} {A : Set α} {x : α} {n m : ℕ}
    (hn : IsFirst p A x n) (hm : IsFirst p A x m) : n = m := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact hm.avoid n hn.pos hlt hn.hit
  · exact hn.avoid m hm.pos hlt hm.hit

/-- A first hit, possibly at the starting occurrence. -/
inductive Arrival (p : α → α) (A : Set α) : α → α → Prop
  | here (x : α) (hx : x ∈ A) : Arrival p A x x
  | advance (x : α) (hx : x ∉ A) {y : α}
      (tail : Arrival p A (p x) y) : Arrival p A x y

namespace Arrival

theorem end_mem {p : α → α} {A : Set α} {x y : α}
    (h : Arrival p A x y) : y ∈ A := by
  induction h with
  | here _ hx => exact hx
  | advance _ _ _ ih => exact ih

theorem unique {p : α → α} {A : Set α} {x y z : α}
    (h : Arrival p A x y) (h' : Arrival p A x z) : y = z := by
  induction h generalizing z with
  | here x hx =>
    cases h' with
    | here => rfl
    | advance _ hnot _ => exact (hnot hx).elim
  | advance x hx _ ih =>
    cases h' with
    | here _ hin => exact (hx hin).elim
    | advance _ _ tail => exact ih tail

/-- A first-arrival prefix to a larger subset introduces no hit of the
smaller subset before its own endpoint. -/
theorem splice {p : α → α} {A B : Set α} {x y z : α}
    (h : Arrival p B x y) (hAB : A ⊆ B) (tail : Arrival p A y z) :
    Arrival p A x z := by
  induction h with
  | here _ _ => exact tail
  | advance x hx _ ih =>
    exact .advance x (fun hin => hx (hAB hin)) (ih tail)

end Arrival

/-- A positive first hit is the first arrival from the next occurrence. -/
def NextHit (p : α → α) (A : Set α) (x y : α) : Prop :=
  Arrival p A (p x) y

namespace NextHit

theorem step {p : α → α} {A : Set α} (x : α) (hx : p x ∈ A) :
    NextHit p A x (p x) := Arrival.here _ hx

theorem skip {p : α → α} {A : Set α} (x : α) (hx : p x ∉ A) {y : α}
    (tail : NextHit p A (p x) y) : NextHit p A x y :=
  Arrival.advance _ hx tail

theorem end_mem {p : α → α} {A : Set α} {x y : α}
    (h : NextHit p A x y) : y ∈ A := Arrival.end_mem h

theorem unique {p : α → α} {A : Set α} {x y z : α}
    (h : NextHit p A x y) (h' : NextHit p A x z) : y = z :=
  Arrival.unique h h'

end NextHit

namespace Arrival

/-- Expand the induced steps into original orbit arcs. -/
theorem map_induced {p : α → α} {q : β → β} (e : β ↪ α)
    (hstep : ∀ b, NextHit p (Set.range e) (e b) (e (q b)))
    {C : Set β} {x y : β} (h : Arrival q C x y) :
    Arrival p (e '' C) (e x) (e y) := by
  induction h with
  | here x hx => exact .here (e x) ⟨x, hx, rfl⟩
  | advance x hx _ ih =>
    refine .advance _ ?_ (Arrival.splice (hstep x) (Set.image_subset_range e C) ih)
    rintro ⟨b, hb, heq⟩
    exact hx (e.injective heq ▸ hb)

/-- Successive first arrivals to nested retained sets give the direct arrival. -/
theorem nested {p : α → α} {q : β → β} (e : β ↪ α)
    (hstep : ∀ b, NextHit p (Set.range e) (e b) (e (q b)))
    {C : Set β} {a : α} {b c : β}
    (hfirst : Arrival p (Set.range e) a (e b)) (hsecond : Arrival q C b c) :
    Arrival p (e '' C) a (e c) :=
  hfirst.splice (Set.image_subset_range e C) (hsecond.map_induced e hstep)

private theorem of_iterate {p : α → α} {A : Set α} {x : α} {n : ℕ}
    (hit : (p^[n]) x ∈ A) (avoid : ∀ i < n, (p^[i]) x ∉ A) :
    Arrival p A x ((p^[n]) x) := by
  induction n generalizing x with
  | zero => exact .here x hit
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hit ⊢
    refine .advance x (avoid 0 (Nat.succ_pos n)) (ih hit ?_)
    intro i hi
    simpa only [Function.iterate_succ_apply] using avoid (i + 1) (Nat.succ_lt_succ hi)

end Arrival

theorem arrival_of_length_certificate {p : α → α} {A : Set α} {x y : α} {n : ℕ}
    (hy : y ∈ A) (heq : (p^[n]) x = y)
    (havoid : ∀ i : ℕ, i < n → (p^[i]) x ∉ A) : Arrival p A x y :=
  heq ▸ Arrival.of_iterate (heq.symm ▸ hy) havoid

/-- A positive first hit for the induced permutation is one for the original. -/
theorem NextHit.map_induced {p : α → α} {q : β → β} (e : β ↪ α)
    (hstep : ∀ b, NextHit p (Set.range e) (e b) (e (q b)))
    {C : Set β} {x y : β} (h : NextHit q C x y) :
    NextHit p (e '' C) (e x) (e y) :=
  Arrival.splice (hstep x) (Set.image_subset_range e C) (Arrival.map_induced e hstep h)

theorem IsFirst.nextHit {p : α → α} {A : Set α} {x : α} {n : ℕ}
    (h : IsFirst p A x n) : NextHit p A x ((p^[n]) x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  rw [Function.iterate_succ_apply]
  refine Arrival.of_iterate (by simpa only [Function.iterate_succ_apply] using h.hit) ?_
  intro i hi
  simpa only [Function.iterate_succ_apply] using
    h.avoid (i + 1) (Nat.succ_pos i) (Nat.succ_lt_succ hi)

/-- A first arrival exists whenever some iterate hits the retained set. -/
theorem exists_arrival_of_hit {p : α → α} {A : Set α} {x : α}
    (h : ∃ n : ℕ, (p^[n]) x ∈ A) : ∃ y : α, Arrival p A x y := by
  classical
  refine ⟨_, Arrival.of_iterate (Nat.find_spec h) ?_⟩
  exact fun i hi hmem => (Nat.not_lt_of_ge (Nat.find_min' h hmem)) hi

section FinitePermutation

variable [Finite α]

theorem exists_positive_hit (p : Equiv.Perm α) (A : Set α) (x : A) :
    ∃ n : ℕ, 0 < n ∧ (p^[n]) x.val ∈ A := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  refine ⟨orderOf p, orderOf_pos p, ?_⟩
  have hperiod : (p ^ orderOf p) x.val = x.val := by
    rw [pow_orderOf_eq_one]
    rfl
  have hperiod' : (p^[orderOf p]) x.val = x.val := by
    simpa only [Equiv.Perm.coe_pow] using hperiod
  rw [hperiod']
  exact x.property

noncomputable def returnTime (p : Equiv.Perm α) (A : Set α) (x : A) : ℕ := by
  classical
  exact Nat.find (exists_positive_hit p A x)

theorem returnTime_spec (p : Equiv.Perm α) (A : Set α) (x : A) :
    IsFirst p A x.val (returnTime p A x) := by
  classical
  obtain ⟨hpos, hhit⟩ := Nat.find_spec (exists_positive_hit p A x)
  refine ⟨hpos, hhit, ?_⟩
  intro i hi hilt hmem
  exact (Nat.not_lt_of_ge (Nat.find_min' (exists_positive_hit p A x) ⟨hi, hmem⟩)) hilt

noncomputable def returnPoint (p : Equiv.Perm α) (A : Set α) (x : A) : A :=
  ⟨(p^[returnTime p A x]) x.val, (returnTime_spec p A x).hit⟩

theorem returnPoint_nextHit (p : Equiv.Perm α) (A : Set α) (x : A) :
    NextHit p A x.val (returnPoint p A x).val :=
  (returnTime_spec p A x).nextHit

omit [Finite α] in
theorem inverse_iterate_after {p : Equiv.Perm α} (x : α) {i n : ℕ}
    (hi : i ≤ n) : (p.symm^[i]) ((p^[n]) x) = (p^[n - i]) x := by
  have heq : (p^[n]) x = (p^[i]) ((p^[n - i]) x) := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  rw [heq]
  exact (p.left_inv.iterate i) _

omit [Finite α] in
theorem IsFirst.reverse {p : Equiv.Perm α} {A : Set α} {x : α} {n : ℕ}
    (hx : x ∈ A) (h : IsFirst p A x n) : IsFirst p.symm A ((p^[n]) x) n := by
  refine ⟨h.pos, ?_, ?_⟩
  · rw [inverse_iterate_after x le_rfl]
    simpa only [Nat.sub_self, Function.iterate_zero, id_eq] using hx
  · intro i hi hin
    rw [inverse_iterate_after x hin.le]
    exact h.avoid (n - i) (by omega) (by omega)

theorem returnPoint_symm_returnPoint (p : Equiv.Perm α) (A : Set α) (x : A) :
    returnPoint p.symm A (returnPoint p A x) = x := by
  apply Subtype.ext
  let n := returnTime p A x
  have hreverse : IsFirst p.symm A (returnPoint p A x).val n :=
    (returnTime_spec p A x).reverse x.property
  have hlen := (returnTime_spec p.symm A (returnPoint p A x)).unique hreverse
  change (p.symm^[returnTime p.symm A (returnPoint p A x)])
    ((p^[returnTime p A x]) x.val) = x.val
  rw [hlen]
  exact (p.left_inv.iterate n) x.val

/-- The canonical permutation of the retained original occurrences. -/
noncomputable def induced (p : Equiv.Perm α) (A : Set α) : Equiv.Perm A where
  toFun := returnPoint p A
  invFun := returnPoint p.symm A
  left_inv := returnPoint_symm_returnPoint p A
  right_inv x := by
    simpa only [Equiv.symm_symm] using returnPoint_symm_returnPoint p.symm A x

theorem induced_nextHit (p : Equiv.Perm α) (A : Set α) (x : A) :
    NextHit p A x.val (induced p A x).val := returnPoint_nextHit p A x

end FinitePermutation

end GinibreProducts.Ribbon.FirstReturn

namespace GinibreProducts.Ribbon.FirstReturn

variable {α : Type*}

theorem Arrival.length_certificate {p : α → α} {A : Set α} {x y : α}
    (h : Arrival p A x y) :
    ∃ n : ℕ, (p^[n]) x = y ∧ ∀ i : ℕ, i < n → (p^[i]) x ∉ A := by
  induction h with
  | here x _ =>
    exact ⟨0, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | advance x hx _ ih =>
    obtain ⟨n, hn, havoid⟩ := ih
    refine ⟨n + 1, ?_, ?_⟩
    · simpa only [Function.iterate_succ_apply] using hn
    · intro i hi
      cases i with
      | zero => simpa only [Function.iterate_zero, id_eq] using hx
      | succ i =>
        simpa only [Function.iterate_succ_apply] using havoid i (by omega)

namespace BoundaryGap

variable (p : Equiv.Perm α) (A : Set α) (b a : α) (n : ℕ)
    (hb : b ∈ A) (hfirst : IsFirst p A b n) (hend : (p^[n]) b = a)

include hb hfirst hend

omit hb in
theorem endpoint_mem : a ∈ A := hend ▸ hfirst.hit

/-- The interval uses its original forward order and actual occurrences. -/
def gapPoint (i : Fin n) : {x : α // Arrival p A x a} := by
  let x := (p^[i.val + 1]) b
  refine ⟨x, ?_⟩
  apply arrival_of_length_certificate (endpoint_mem p A b a n hfirst hend)
    (n := n - (i.val + 1))
  · change (p^[n - (i.val + 1)]) ((p^[i.val + 1]) b) = a
    rw [← Function.iterate_add_apply]
    have hsum : n - (i.val + 1) + (i.val + 1) = n := by omega
    rw [hsum]
    exact hend
  · intro j hj
    dsimp [x]
    rw [← Function.iterate_add_apply]
    exact hfirst.avoid (j + (i.val + 1)) (by omega) (by omega)

omit hb in
@[simp] theorem gapPoint_val (i : Fin n) :
    (gapPoint p A b a n hfirst hend i).val = (p^[i.val + 1]) b := rfl

omit hend in
private theorem no_repeat {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j ≤ n) :
    (p^[i]) b ≠ (p^[j]) b := by
  intro heq
  have hcycle : (p^[j - i]) b = b := by
    apply p.injective.iterate i
    rw [← Function.iterate_add_apply]
    have hsum : i + (j - i) = j := by omega
    rw [hsum]
    exact heq.symm
  have hnot := hfirst.avoid (j - i) (by omega) (by omega)
  exact hnot (hcycle.symm ▸ hb)

theorem gapPoint_injective :
    Function.Injective (gapPoint p A b a n hfirst hend) := by
  intro i j heq
  apply Fin.ext
  have hval : (p^[i.val + 1]) b = (p^[j.val + 1]) b := congrArg Subtype.val heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact no_repeat p A b n hb hfirst (by omega) (by omega) (by omega) hval
  · exact no_repeat p A b n hb hfirst (by omega) (by omega) (by omega) hval.symm

theorem gapPoint_surjective :
    Function.Surjective (gapPoint p A b a n hfirst hend) := by
  intro x
  obtain ⟨k, hk, havoid⟩ := x.property.length_certificate
  have hback : (p.symm^[n]) a = b := by
    rw [← hend]
    exact (p.left_inv.iterate n) b
  have hkn : k < n := by
    by_contra hnot
    have hnk : n ≤ k := by omega
    have heq : (p^[k - n]) x.val = b := by
      rw [← inverse_iterate_after x.val hnk, hk, hback]
    exact havoid (k - n) (by have := hfirst.pos; omega) (heq.symm ▸ hb)
  let i : Fin n := ⟨n - k - 1, by omega⟩
  refine ⟨i, ?_⟩
  apply Subtype.ext
  have hxback : (p.symm^[k]) a = x.val := by
    exact (congrArg (fun z : α => (p.symm^[k]) z) hk.symm).trans
      ((p.left_inv.iterate k) x.val)
  have hsplit : (p.symm^[k]) a = (p^[n - k]) b := by
    rw [← hend]
    exact inverse_iterate_after b hkn.le
  change (p^[i.val + 1]) b = x.val
  have hi : i.val + 1 = n - k := by dsimp [i]; omega
  rw [hi, ← hsplit, hxback]

/-- The complete arrival fibre is one literal half-open/half-closed gap. -/
noncomputable def gapEquiv : Fin n ≃ {x : α // Arrival p A x a} :=
  Equiv.ofBijective (gapPoint p A b a n hfirst hend)
    ⟨gapPoint_injective p A b a n hb hfirst hend,
      gapPoint_surjective p A b a n hb hfirst hend⟩

@[simp] theorem gapEquiv_val (i : Fin n) :
    (gapEquiv p A b a n hb hfirst hend i).val = (p^[i.val + 1]) b := rfl

/-- The proper initial part is exactly the old occurrences deleted before
the final retained side.  The supporting colours are not quotient labels. -/
def deletedGapPoint (i : Fin (n - 1)) :
    {x : α // Arrival p A x a ∧ x ∉ A} := by
  let j : Fin n := ⟨i.val, by omega⟩
  refine ⟨(gapPoint p A b a n hfirst hend j).val,
    (gapPoint p A b a n hfirst hend j).property, ?_⟩
  exact hfirst.avoid (i.val + 1) (by omega) (by omega)

noncomputable def deletedGapEquiv :
    Fin (n - 1) ≃ {x : α // Arrival p A x a ∧ x ∉ A} := by
  let full := gapEquiv p A b a n hb hfirst hend
  have h (i : Fin n) : i.val < n - 1 ↔ (full i).val ∉ A := by
    change i.val < n - 1 ↔ (p^[i.val + 1]) b ∉ A
    constructor
    · intro hi
      exact hfirst.avoid (i.val + 1) (by omega) (by omega)
    · intro hnot
      by_contra hi
      have hlast : i.val + 1 = n := by have := i.isLt; omega
      exact hnot (hlast.symm ▸ hfirst.hit)
  let restricted : Fin (n - 1) ≃ {x : α // Arrival p A x a ∧ x ∉ A} :=
    (Fin.castLEquiv (Nat.sub_le n 1)).trans
      ((full.subtypeEquiv (q := fun f : {x : α // Arrival p A x a} => f.val ∉ A) h).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => Arrival p A x a) (fun x => x ∉ A)))
  exact Equiv.ofBijective (deletedGapPoint p A b a n hfirst hend) restricted.bijective

@[simp] theorem deletedGapEquiv_val (i : Fin (n - 1)) :
    (deletedGapEquiv p A b a n hb hfirst hend i).val = (p^[i.val + 1]) b := rfl

end BoundaryGap

section CanonicalGap
variable [Finite α]

/-- The previous retained occurrence is recovered by the actual inverse
induced permutation, including a one-point retained orbit. -/
noncomputable def previousRetained (p : Equiv.Perm α) (A : Set α) (a : A) : A :=
  (induced p A).symm a

theorem previousRetained_hit (p : Equiv.Perm α) (A : Set α) (a : A) :
    (p^[returnTime p A (previousRetained p A a)]) (previousRetained p A a).val = a.val :=
  congrArg Subtype.val ((induced p A).apply_symm_apply a)

/-- Forward order `p^(i+1)` from the previous actual retained occurrence. -/
noncomputable def boundaryGapEquiv (p : Equiv.Perm α) (A : Set α) (a : A) :
    Fin (returnTime p A (previousRetained p A a)) ≃
      {x : α // Arrival p A x a.val} :=
  BoundaryGap.gapEquiv p A (previousRetained p A a).val a.val
    (returnTime p A (previousRetained p A a)) (previousRetained p A a).property
    (returnTime_spec p A (previousRetained p A a)) (previousRetained_hit p A a)

@[simp] theorem boundaryGapEquiv_val (p : Equiv.Perm α) (A : Set α) (a : A)
    (i : Fin (returnTime p A (previousRetained p A a))) :
    (boundaryGapEquiv p A a i).val = (p^[i.val + 1]) (previousRetained p A a).val := rfl

noncomputable def deletedBoundaryGapEquiv (p : Equiv.Perm α) (A : Set α) (a : A) :
    Fin (returnTime p A (previousRetained p A a) - 1) ≃
      {x : α // Arrival p A x a.val ∧ x ∉ A} :=
  BoundaryGap.deletedGapEquiv p A (previousRetained p A a).val a.val
    (returnTime p A (previousRetained p A a)) (previousRetained p A a).property
    (returnTime_spec p A (previousRetained p A a)) (previousRetained_hit p A a)

@[simp] theorem deletedBoundaryGapEquiv_val (p : Equiv.Perm α) (A : Set α) (a : A)
    (i : Fin (returnTime p A (previousRetained p A a) - 1)) :
    (deletedBoundaryGapEquiv p A a i).val = (p^[i.val + 1]) (previousRetained p A a).val := rfl

end CanonicalGap
end GinibreProducts.Ribbon.FirstReturn
