import GinibreProducts.Ribbon.FirstReturn

/-!
# First arrival at an original retained boundary occurrence

Unlike a positive first return, first arrival stops immediately at an
already retained occurrence.  The relation records every skipped original
step.  Its nested-subset law supplies the canonicity of contracted corners
once actual leaf contractions have these local certificates.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FirstReturn

variable {α β : Type*}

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

theorem end_eq_of_mem {p : α → α} {A : Set α} {x y : α}
    (h : Arrival p A x y) (hx : x ∈ A) : y = x :=
  h.unique (.here x hx)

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

namespace NextHit

theorem splice_arrival {p : α → α} {A B : Set α} {x y z : α}
    (h : NextHit p B x y) (hAB : A ⊆ B) (hx : x ∉ A)
    (tail : Arrival p A y z) : Arrival p A x z := by
  induction h with
  | step x _ => exact .advance x hx tail
  | skip x hnext _ ih =>
    exact .advance x hx (ih (fun hin => hnext (hAB hin)) tail)

/-- Positive first return equals first arrival when the source was omitted. -/
theorem arrival_of_not_mem {p : α → α} {A : Set α} {x y : α}
    (h : NextHit p A x y) (hx : x ∉ A) : Arrival p A x y := by
  exact h.splice_arrival (fun _ hm => hm) hx (.here y h.end_mem)

end NextHit

namespace Arrival

/-- The zero-or-positive convention agrees with the original positive arcs. -/
theorem nextHit_of_not_mem {p : α → α} {A : Set α} {x y : α}
    (h : Arrival p A x y) (hx : x ∉ A) : NextHit p A x y := by
  induction h with
  | here x hmem => exact (hx hmem).elim
  | advance x _ tail ih =>
    by_cases hp : p x ∈ A
    · have heq := tail.end_eq_of_mem hp
      rw [heq]
      exact .step x hp
    · exact .skip x hp (ih hp)

/-- Every induced advance is expanded into its actual original orbit arc. -/
theorem map_induced {p : α → α} {q : β → β} (e : β ↪ α)
    (hstep : ∀ b, NextHit p (Set.range e) (e b) (e (q b)))
    {C : Set β} {x y : β} (h : Arrival q C x y) :
    Arrival p (e '' C) (e x) (e y) := by
  have hsubset : e '' C ⊆ Set.range e := by
    rintro _ ⟨b, _, rfl⟩
    exact ⟨b, rfl⟩
  induction h with
  | here x hx => exact .here (e x) ⟨x, hx, rfl⟩
  | advance x hx _ ih =>
    apply (hstep x).splice_arrival hsubset ?_ ih
    rintro ⟨b, hb, heq⟩
    exact hx (e.injective heq ▸ hb)

/-- First arriving at an intermediate retained set and then at a smaller
one gives the original first arrival, including all zero-length cases. -/
theorem nested {p : α → α} {q : β → β} (e : β ↪ α)
    (hstep : ∀ b, NextHit p (Set.range e) (e b) (e (q b)))
    {C : Set β} {a : α} {b c : β}
    (hfirst : Arrival p (Set.range e) a (e b)) (hsecond : Arrival q C b c) :
    Arrival p (e '' C) a (e c) := by
  apply hfirst.splice ?_ (hsecond.map_induced e hstep)
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

end Arrival

/-- Existence of a retained point on this orbit is the exact condition needed
to construct a first-arrival value; unrelated cycles need not meet the set. -/
theorem exists_arrival_of_hit {p : α → α} {A : Set α} {x : α}
    (h : ∃ n : ℕ, (p^[n]) x ∈ A) : ∃ y : α, Arrival p A x y := by
  classical
  let n := Nat.find h
  have hhit : (p^[n]) x ∈ A := Nat.find_spec h
  by_cases hx : x ∈ A
  · exact ⟨x, .here x hx⟩
  · have hn : 0 < n := by
      by_contra hnot
      have hnzero : n = 0 := by omega
      have hmem : x ∈ A := by
        simpa only [hnzero, Function.iterate_zero, id_eq] using hhit
      exact hx hmem
    have hfirst : IsFirst p A x n := by
      refine ⟨hn, hhit, ?_⟩
      intro i _ hi hmem
      exact (Nat.not_lt_of_ge (Nat.find_min' h hmem)) hi
    exact ⟨(p^[n]) x, hfirst.nextHit.arrival_of_not_mem hx⟩

noncomputable def arrivalPoint (p : α → α) (A : Set α) (x : α)
    (h : ∃ n : ℕ, (p^[n]) x ∈ A) : A :=
  ⟨Classical.choose (exists_arrival_of_hit h),
    (Classical.choose_spec (exists_arrival_of_hit h)).end_mem⟩

theorem arrivalPoint_spec (p : α → α) (A : Set α) (x : α)
    (h : ∃ n : ℕ, (p^[n]) x ∈ A) : Arrival p A x (arrivalPoint p A x h).val :=
  Classical.choose_spec (exists_arrival_of_hit h)

theorem arrivalPoint_eq_of_certificate (p : α → α) (A : Set α) (x : α)
    (h : ∃ n : ℕ, (p^[n]) x ∈ A) {y : A} (hy : Arrival p A x y.val) :
    arrivalPoint p A x h = y := by
  apply Subtype.ext
  exact (arrivalPoint_spec p A x h).unique hy

end GinibreProducts.Ribbon.FirstReturn
