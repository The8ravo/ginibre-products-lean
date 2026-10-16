import Mathlib.GroupTheory.Perm.Cycle.Basic
import Lean.Elab.Tactic.Omega

/-!
# Canonical first returns on finite boundary circuits

The first return is determined by the original permutation and the literal
retained subset.  Its existence uses the positive period of a finite
permutation.  The nested-subset theorem splices actual orbit arcs; it does
not assume that two deletion orders give the same induced permutation.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FirstReturn

variable {α β γ : Type*}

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

/-- A finite nonempty orbit arc whose first positive retained hit is its end. -/
inductive NextHit (p : α → α) (A : Set α) : α → α → Prop
  | step (x : α) (hx : p x ∈ A) : NextHit p A x (p x)
  | skip (x : α) (hx : p x ∉ A) {y : α}
      (tail : NextHit p A (p x) y) : NextHit p A x y

namespace NextHit

theorem end_mem {p : α → α} {A : Set α} {x y : α}
    (h : NextHit p A x y) : y ∈ A := by
  induction h with
  | step _ hx => exact hx
  | skip _ _ _ ih => exact ih

theorem unique {p : α → α} {A : Set α} {x y z : α}
    (h : NextHit p A x y) (h' : NextHit p A x z) : y = z := by
  induction h generalizing z with
  | step x hx =>
    cases h' with
    | step => rfl
    | skip _ hnot _ => exact (hnot hx).elim
  | skip x hx _ ih =>
    cases h' with
    | step _ hin => exact (hx hin).elim
    | skip _ _ tail => exact ih tail

/-- Removing more retained points preserves an arc ending in the smaller set. -/
theorem restrict {p : α → α} {A B : Set α} {x y : α}
    (h : NextHit p B x y) (hAB : A ⊆ B) (hy : y ∈ A) : NextHit p A x y := by
  induction h with
  | step x _ => exact .step x hy
  | skip x hx _ ih => exact .skip x (fun hin => hx (hAB hin)) (ih hy)

/-- Concatenate at an endpoint that the smaller retained subset omits. -/
theorem splice {p : α → α} {A B : Set α} {x y z : α}
    (h : NextHit p B x y) (hAB : A ⊆ B) (hy : y ∉ A)
    (tail : NextHit p A y z) : NextHit p A x z := by
  induction h with
  | step x _ => exact .skip x hy tail
  | skip x hx _ ih => exact .skip x (fun hin => hx (hAB hin)) (ih hy tail)

/-- Splicing successive induced steps yields the original first return to
the literal image of the smaller subset. -/
theorem map_induced {p : α → α} {q : β → β} (e : β ↪ α)
    (hstep : ∀ b, NextHit p (Set.range e) (e b) (e (q b)))
    {C : Set β} {x y : β} (h : NextHit q C x y) :
    NextHit p (e '' C) (e x) (e y) := by
  have hsubset : e '' C ⊆ Set.range e := by
    rintro _ ⟨b, _, rfl⟩
    exact ⟨b, rfl⟩
  induction h with
  | step x hx => exact (hstep x).restrict hsubset ⟨q x, hx, rfl⟩
  | skip x hx _ ih =>
    apply (hstep x).splice hsubset ?_ ih
    rintro ⟨b, hb, heq⟩
    exact hx (e.injective heq ▸ hb)

end NextHit

theorem IsFirst.nextHit {p : α → α} {A : Set α} {x : α} {n : ℕ}
    (h : IsFirst p A x n) : NextHit p A x ((p^[n]) x) := by
  have main : ∀ k : ℕ, ∀ a : α, IsFirst p A a k → NextHit p A a ((p^[k]) a) := by
    intro k
    induction k with
    | zero => intro a ha; exact (Nat.not_lt_zero 0 ha.pos).elim
    | succ k ih =>
      intro a ha
      by_cases hk : k = 0
      · subst k
        exact .step a ha.hit
      · have havoid : p a ∉ A := by
          simpa only [Function.iterate_one, id_eq] using
            ha.avoid 1 Nat.zero_lt_one (by omega)
        have htail : IsFirst p A (p a) k := by
          refine ⟨by omega, ?_, ?_⟩
          · simpa only [Function.iterate_succ_apply] using ha.hit
          · intro i hi hik
            have hnot := ha.avoid (i + 1) (by omega) (by omega)
            simpa only [Function.iterate_succ_apply] using hnot
        simpa only [Function.iterate_succ_apply] using NextHit.skip a havoid (ih (p a) htail)
  exact main n x h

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
private theorem inverse_iterate_after {p : Equiv.Perm α} (x : α) {i n : ℕ}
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

/-- Any actual step with first-return certificates equals the canonical step. -/
theorem induced_eq_of_nextHit (p : Equiv.Perm α) (A : Set α) (q : Equiv.Perm A)
    (hq : ∀ x : A, NextHit p A x.val (q x).val) : induced p A = q := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  exact (induced_nextHit p A x).unique (hq x)

/-- The literal inclusion of a subset of retained occurrences into the old set. -/
def nestedEmbedding (A : Set α) : A ↪ α := ⟨Subtype.val, Subtype.val_injective⟩

omit [Finite α] in
@[simp] theorem range_nestedEmbedding (A : Set α) :
    Set.range (nestedEmbedding A) = A := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    exact b.property
  · intro ha
    exact ⟨⟨a, ha⟩, rfl⟩

/-- First returning to `B`, then to a subset `C` of `B`, is the original
first return to its actual image in the old circuit. -/
theorem nested_nextHit (p : Equiv.Perm α) (B : Set α) (C : Set B) (x : C) :
    NextHit p ((nestedEmbedding B) '' C) x.val.val
      ((induced (induced p B) C x).val.val) := by
  have h := induced_nextHit (induced p B) C x
  apply h.map_induced (nestedEmbedding B)
  intro b
  rw [range_nestedEmbedding]
  exact induced_nextHit p B b

/-- A chart between nested subsets changes no original occurrence. -/
noncomputable def nestedEquiv (B : Set α) (C : Set B) :
    C ≃ ((nestedEmbedding B) '' C) where
  toFun x := ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
  invFun x := ⟨Classical.choose x.property, (Classical.choose_spec x.property).1⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact (Classical.choose_spec
      (show x.val.val ∈ ((nestedEmbedding B) '' C) from ⟨x.val, x.property, rfl⟩)).2
  right_inv x := by
    apply Subtype.ext
    exact (Classical.choose_spec x.property).2

/-- Conjugating the nested first-return permutation uses the literal
inclusion chart and equals the direct first-return permutation. -/
theorem nested_naturality (p : Equiv.Perm α) (B : Set α) (C : Set B) (x : C) :
    nestedEquiv B C (induced (induced p B) C x) =
      induced p ((nestedEmbedding B) '' C) (nestedEquiv B C x) := by
  apply Subtype.ext
  exact (nested_nextHit p B C x).unique
    (induced_nextHit p ((nestedEmbedding B) '' C) (nestedEquiv B C x))

end FinitePermutation

end GinibreProducts.Ribbon.FirstReturn
