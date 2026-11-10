import GinibreProducts.Ribbon.FirstArrival
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Literal intervals in a first-arrival fibre

Between a retained occurrence and its next positive retained hit, the open
initial endpoint and closed final endpoint form exactly one arrival fibre.
The parameter is the original forward iterate, including singleton retained
sets and repeated colours.  Omitting the final retained occurrence leaves
the actual deleted-side interval.
-/

set_option autoImplicit false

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

theorem arrival_of_length_certificate {p : α → α} {A : Set α} {x y : α} {n : ℕ}
    (hy : y ∈ A) (heq : (p^[n]) x = y)
    (havoid : ∀ i : ℕ, i < n → (p^[i]) x ∉ A) : Arrival p A x y := by
  by_cases hn : n = 0
  · have hxy : x = y := by simpa only [hn, Function.iterate_zero, id_eq] using heq
    rw [hxy]
    exact .here y hy
  · have hfirst : IsFirst p A x n := by
      refine ⟨by omega, heq.symm ▸ hy, fun i _ hi => havoid i hi⟩
    have hx : x ∉ A := by
      simpa only [Function.iterate_zero, id_eq] using havoid 0 (by omega)
    rw [← heq]
    exact hfirst.nextHit.arrival_of_not_mem hx

namespace BoundaryGap

private theorem reverse_after {p : Equiv.Perm α} (x : α) {i n : ℕ}
    (hi : i ≤ n) : (p.symm^[i]) ((p^[n]) x) = (p^[n - i]) x := by
  have heq : (p^[n]) x = (p^[i]) ((p^[n - i]) x) := by
    simpa only [show i + (n - i) = n by omega] using
      Function.iterate_add_apply p i (n - i) x
  rw [heq]
  exact (p.left_inv.iterate i) _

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
      rw [← reverse_after x.val hnk, hk, hback]
    exact havoid (k - n) (by have := hfirst.pos; omega) (heq.symm ▸ hb)
  let i : Fin n := ⟨n - k - 1, by omega⟩
  refine ⟨i, ?_⟩
  apply Subtype.ext
  have hxback : (p.symm^[k]) a = x.val := by
    calc
      (p.symm^[k]) a = (p.symm^[k]) ((p^[k]) x.val) :=
        congrArg (fun z : α => (p.symm^[k]) z) hk.symm
      _ = x.val := (p.left_inv.iterate k) x.val
  have hsplit : (p.symm^[k]) a = (p^[n - k]) b := by
    rw [← hend]
    exact reverse_after b hkn.le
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
