import Mathlib.Data.Fintype.Perm

/-!
# Perfect matchings

A perfect matching is a fixed-point-free involution.  The enumeration below
uses permutations rather than functions, so enumeration on six labels has
only `6!` candidates.
-/

set_option autoImplicit false

namespace GinibreProducts

/-- A pairing permutation has order at most two and has no fixed point. -/
def IsPerfectMatching {α : Type*} (σ : Equiv.Perm α) : Prop :=
  Function.Involutive σ ∧ ∀ x, σ x ≠ x

instance {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    Decidable (IsPerfectMatching σ) := by
  unfold IsPerfectMatching Function.Involutive
  infer_instance

/-- Perfect matchings of the `n` labelled positions. -/
def PerfectMatching (n : ℕ) :=
  {σ : Equiv.Perm (Fin n) // IsPerfectMatching σ}

/-- A computable enumeration of every fixed-point-free involution. -/
def allPerfectMatchings (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (permsOfFinset Finset.univ).filter IsPerfectMatching

@[simp] theorem mem_allPerfectMatchings {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ allPerfectMatchings n ↔ IsPerfectMatching σ := by
  simp [allPerfectMatchings, mem_perms_of_finset_iff]

instance perfectMatchingFintype (n : ℕ) : Fintype (PerfectMatching n) :=
  Fintype.subtype (allPerfectMatchings n) (fun _ => mem_allPerfectMatchings)

instance perfectMatchingDecidableEq (n : ℕ) : DecidableEq (PerfectMatching n) := by
  unfold PerfectMatching
  infer_instance

namespace PerfectMatching

/-- The matching partner of a label. -/
def partner {n : ℕ} (π : PerfectMatching n) : Fin n → Fin n := π.val

@[simp] theorem partner_partner {n : ℕ} (π : PerfectMatching n) (i : Fin n) :
    π.partner (π.partner i) = i := π.property.1 i

theorem partner_ne {n : ℕ} (π : PerfectMatching n) (i : Fin n) :
    π.partner i ≠ i := π.property.2 i

theorem partner_injective {n : ℕ} (π : PerfectMatching n) :
    Function.Injective π.partner := π.val.injective

theorem partner_eq_iff {n : ℕ} (π : PerfectMatching n) (i j : Fin n) :
    π.partner i = j ↔ π.partner j = i := by
  constructor
  · intro h
    rw [← h, partner_partner]
  · intro h
    rw [← h, partner_partner]

end PerfectMatching

/-- The cardinality of the matching type is the size of the enumeration. -/
theorem card_perfectMatching (n : ℕ) :
    Fintype.card (PerfectMatching n) = (allPerfectMatchings n).card := by
  exact @Fintype.card_of_subtype (Equiv.Perm (Fin n)) IsPerfectMatching
    (allPerfectMatchings n) (fun _ => mem_allPerfectMatchings)
    (perfectMatchingFintype n)

end GinibreProducts
