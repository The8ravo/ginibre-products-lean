import GinibreProducts.Ribbon.Flags
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Side and edge quotients of a signed Wick pairing

The side quotient of the flag map is the original set of polygon-side
occurrences.  Its edge quotient is the set of unordered Wick pairs.  These
facts are independent of the face permutation and of the strip twists.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

variable {Side : Type*} (P : SignedPairing Side)

/-- The unordered pairs of side occurrences in the real Wick matching. -/
def pairSetoid : Setoid Side := involutionSetoid P.partner P.involutive

abbrev Pair : Type _ := Quotient P.pairSetoid

theorem pair_mk_partner (e : Side) :
    (Quotient.mk P.pairSetoid (P.partner e) : P.Pair) =
      Quotient.mk P.pairSetoid e :=
  Quotient.sound (Or.inr (P.involutive e))

variable (next : Equiv.Perm Side)

private theorem side_class_eq_start (e : Side) (b : Bool) :
    (Quotient.mk (P.flagMap next).sideSetoid (e, b) :
      (P.flagMap next).Side) =
      Quotient.mk (P.flagMap next).sideSetoid (e, false) := by
  cases b
  · rfl
  · apply Quotient.sound
    exact Or.inr rfl

/-- A polygon side has exactly one class of its two endpoint flags. -/
def sideEquiv : (P.flagMap next).Side ≃ Side where
  toFun := Quotient.lift Prod.fst (by
    intro f g h
    rcases f with ⟨e, u⟩
    rcases g with ⟨e', v⟩
    rcases h with h | h
    · exact congrArg Prod.fst h
    · simpa only [flagMap, along_apply] using congrArg Prod.fst h)
  invFun := fun e => Quotient.mk (P.flagMap next).sideSetoid (e, false)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    rintro ⟨e, b⟩
    exact (P.side_class_eq_start next e b).symm
  right_inv := by
    intro e
    rfl

@[simp] theorem sideEquiv_mk (e : Side) (b : Bool) :
    P.sideEquiv next (Quotient.mk (P.flagMap next).sideSetoid (e, b)) = e := rfl

@[simp] theorem sideEquiv_symm_apply (e : Side) :
    (P.sideEquiv next).symm e =
      Quotient.mk (P.flagMap next).sideSetoid (e, false) := rfl

private theorem edge_class_eq_start (e : Side) (b : Bool) :
    (Quotient.mk (P.flagMap next).edgeSetoid (e, b) :
      (P.flagMap next).Edge) =
      Quotient.mk (P.flagMap next).edgeSetoid (e, false) := by
  cases b
  · rfl
  · exact Quotient.sound ((P.flagMap next).edge_r0 (e, true))

private theorem edge_relation_projects {f g : P.Flag}
    (h : (P.flagMap next).edgeSetoid f g) : P.pairSetoid f.1 g.1 := by
  change Relation.EqvGen
    (fun x y : P.Flag => P.along x = y ∨ P.across x = y) f g at h
  induction h with
  | rel a b hab =>
      rcases a with ⟨e, u⟩
      rcases b with ⟨f, v⟩
      rcases hab with hab | hab
      · exact Or.inl (by simpa only [along_apply] using congrArg Prod.fst hab)
      · exact Or.inr (by simpa only [across_apply] using congrArg Prod.fst hab)
  | refl => exact (P.pairSetoid).refl _
  | symm _ _ _ ih => exact (P.pairSetoid).symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact (P.pairSetoid).trans ih₁ ih₂

private theorem pair_to_edge_respects {e f : Side} (h : P.pairSetoid e f) :
    (Quotient.mk (P.flagMap next).edgeSetoid (e, false) :
      (P.flagMap next).Edge) =
      Quotient.mk (P.flagMap next).edgeSetoid (f, false) := by
  rcases h with h | h
  · subst f
    rfl
  · subst f
    calc
      (Quotient.mk (P.flagMap next).edgeSetoid (e, false) :
          (P.flagMap next).Edge) =
          Quotient.mk (P.flagMap next).edgeSetoid (P.across (e, false)) :=
        Quotient.sound ((P.flagMap next).edge_r2 (e, false))
      _ = Quotient.mk (P.flagMap next).edgeSetoid (P.partner e, false) := by
        exact P.edge_class_eq_start next (P.partner e)
          (Bool.xor (Bool.xor false (P.transpose e)) (P.transpose (P.partner e)))

/-- The edge classes are precisely the unordered matched side pairs.
This includes the empty side type and same-sign and opposite-sign gluings. -/
def edgeEquiv : (P.flagMap next).Edge ≃ P.Pair where
  toFun := Quotient.lift
    (fun f => Quotient.mk P.pairSetoid f.1)
    (by
      intro f g h
      exact Quotient.sound (P.edge_relation_projects next h))
  invFun := Quotient.lift
    (fun e => Quotient.mk (P.flagMap next).edgeSetoid (e, false))
    (by
      intro e f h
      exact P.pair_to_edge_respects next h)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    rintro ⟨e, b⟩
    exact (P.edge_class_eq_start next e b).symm
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro e
    rfl

@[simp] theorem edgeEquiv_mk (e : Side) (b : Bool) :
    P.edgeEquiv next (Quotient.mk (P.flagMap next).edgeSetoid (e, b)) =
      Quotient.mk P.pairSetoid e := rfl

@[simp] theorem edgeEquiv_symm_mk (e : Side) :
    (P.edgeEquiv next).symm (Quotient.mk P.pairSetoid e) =
      Quotient.mk (P.flagMap next).edgeSetoid (e, false) := rfl

theorem card_side [Fintype Side] :
    Nat.card (P.flagMap next).Side = Nat.card Side :=
  Nat.card_congr (P.sideEquiv next)

theorem card_edge_eq_pair [Fintype Side] :
    Nat.card (P.flagMap next).Edge = Nat.card P.Pair :=
  Nat.card_congr (P.edgeEquiv next)

/-- Every unordered Wick pair has exactly two side occurrences. -/
theorem card_pair_mul_two [Fintype Side] :
    Nat.card P.Pair * 2 = Nat.card Side := by
  classical
  have hfiber (q : P.Pair) :
      (Finset.univ.filter (fun e : Side =>
        Quotient.mk P.pairSetoid e = q)).card = 2 := by
    refine Quotient.inductionOn q ?_
    intro a
    have hset :
        Finset.univ.filter (fun e : Side =>
          Quotient.mk P.pairSetoid e = Quotient.mk P.pairSetoid a) =
          {a, P.partner a} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        rcases Quotient.exact h with h | h
        · exact Or.inl h
        · exact Or.inr (by
            calc
              e = P.partner (P.partner e) := (P.involutive e).symm
              _ = P.partner a := congrArg P.partner h)
      · intro h
        rcases h with rfl | h
        · rfl
        · subst e
          exact Quotient.sound (Or.inr (P.involutive a))
    rw [hset]
    have hne : P.partner a ≠ a := P.free a
    simp [hne.symm]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset Side))
    (t := (Finset.univ : Finset P.Pair))
    (f := Quotient.mk P.pairSetoid)
    (by intro e he; simp)
  simp only [Finset.card_univ, hfiber] at hsum
  simpa [Nat.card_eq_fintype_card] using hsum.symm

theorem card_edge_mul_two [Fintype Side] :
    Nat.card (P.flagMap next).Edge * 2 = Nat.card Side := by
  rw [P.card_edge_eq_pair next]
  exact P.card_pair_mul_two

theorem card_edge [Fintype Side] :
    Nat.card (P.flagMap next).Edge = Nat.card Side / 2 := by
  have h := P.card_edge_mul_two next
  omega

end GinibreProducts.Ribbon.SignedPairing
