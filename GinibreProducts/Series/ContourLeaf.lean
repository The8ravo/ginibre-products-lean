import GinibreProducts.Series.ContourGluing
import Mathlib.Tactic.FinCases

/-!
# Literal adjacent-pair insertion in contour matchings

The two inserted side occurrences are positions zero and one.  All old
occurrences keep their order and move by two.  This is the noncrossing side of
the signed ribbon leaf insertion/deletion bridge.
-/

namespace GinibreProducts.Series.TreeContour

variable {M : ℕ}

local instance (m : ℕ) : NeZero (2 + m) := ⟨by omega⟩

@[simp] private theorem leaf_one_val : (1 : Fin (2 + M)).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

def prependLeafPartner (T : LinearMatching M) (a : Fin (2 + M)) : Fin (2 + M) :=
  if h : a.val < 2 then ⟨1 - a.val, by omega⟩
  else ⟨2 + (T.partner ⟨a.val - 2, by omega⟩).val, by
    have := (T.partner ⟨a.val - 2, by omega⟩).isLt
    omega⟩

@[simp] theorem prependLeafPartner_zero (T : LinearMatching M) :
    prependLeafPartner T 0 = 1 := by
  apply Fin.ext
  have hzero : (0 : Fin (2 + M)).val < 2 := by simp
  rw [prependLeafPartner, dif_pos hzero]
  simp only [Fin.val_zero, Nat.sub_zero, leaf_one_val]

@[simp] theorem prependLeafPartner_one (T : LinearMatching M) :
    prependLeafPartner T 1 = 0 := by
  apply Fin.ext
  have hone : (1 : Fin (2 + M)).val < 2 := by rw [leaf_one_val]; omega
  rw [prependLeafPartner, dif_pos hone]
  simp only [leaf_one_val, Nat.sub_self, Fin.val_zero]

@[simp] theorem prependLeafPartner_shift (T : LinearMatching M) (x : Fin M) :
    prependLeafPartner T (Fin.natAdd 2 x) = Fin.natAdd 2 (T.partner x) := by
  apply Fin.ext
  simp only [prependLeafPartner, Fin.val_natAdd]
  rw [dif_neg (by omega)]
  simp

/-- The two literal prefix positions and every shifted old occurrence cover
the complete carrier, with no dependent finite-case proof conversion. -/
private theorem leaf_slot_cases (a : Fin (2 + M)) :
    a = 0 ∨ a = 1 ∨ ∃ x : Fin M, a = Fin.natAdd 2 x := by
  by_cases ha : a.val < 2
  · have hv : a.val = 0 ∨ a.val = 1 := by omega
    rcases hv with hv | hv
    · exact Or.inl (Fin.ext (by simpa only [Fin.val_zero] using hv))
    · exact Or.inr (Or.inl (Fin.ext (by simpa only [leaf_one_val] using hv)))
  · refine Or.inr (Or.inr ⟨⟨a.val - 2, by have := a.isLt; omega⟩, ?_⟩)
    apply Fin.ext
    change a.val = 2 + (a.val - 2)
    omega

/-- Prepend one actual adjacent matching pair to an arbitrary finite contour. -/
def prependLeafLinear (T : LinearMatching M) : LinearMatching (2 + M) where
  partner := prependLeafPartner T
  involutive a := by
    rcases leaf_slot_cases a with rfl | rfl | ⟨x, rfl⟩
    · rw [prependLeafPartner_zero, prependLeafPartner_one]
    · rw [prependLeafPartner_one, prependLeafPartner_zero]
    · rw [prependLeafPartner_shift, prependLeafPartner_shift, T.involutive x]
  no_fixed a := by
    rcases leaf_slot_cases a with rfl | rfl | ⟨x, rfl⟩
    · intro h
      have hv := congrArg Fin.val h
      rw [prependLeafPartner_zero, leaf_one_val, Fin.val_zero] at hv
      omega
    · intro h
      have hv := congrArg Fin.val h
      rw [prependLeafPartner_one, Fin.val_zero, leaf_one_val] at hv
      omega
    · intro h
      apply T.no_fixed x
      apply Fin.ext
      have hv := congrArg Fin.val h
      rw [prependLeafPartner_shift] at hv
      simp only [Fin.val_natAdd] at hv
      omega
  noncrossing a c := by
    rcases leaf_slot_cases a with rfl | rfl | ⟨x, rfl⟩
    · rw [prependLeafPartner_zero]
      intro h
      simp only [Fin.val_zero, leaf_one_val] at h
      omega
    · rw [prependLeafPartner_one]
      intro h
      simp only [Fin.val_zero, leaf_one_val] at h
      omega
    · rcases leaf_slot_cases c with rfl | rfl | ⟨y, rfl⟩
      · intro h
        simp only [Fin.val_natAdd, Fin.val_zero] at h
        omega
      · intro h
        simp only [Fin.val_natAdd, leaf_one_val] at h
        omega
      · rw [prependLeafPartner_shift, prependLeafPartner_shift]
        intro h
        apply T.noncrossing x y
        simpa only [Fin.val_natAdd, Nat.add_lt_add_iff_left] using h

@[simp] theorem prependLeafLinear_partner_zero (T : LinearMatching M) :
    (prependLeafLinear T).partner 0 = 1 := prependLeafPartner_zero T

@[simp] theorem prependLeafLinear_partner_shift (T : LinearMatching M) (x : Fin M) :
    (prependLeafLinear T).partner (Fin.natAdd 2 x) = Fin.natAdd 2 (T.partner x) :=
  prependLeafPartner_shift T x

/-- Prefix insertion proves noncrossing for a raw involution.  In particular,
the parent is not required to be a contour before its noncrossing proof is
constructed.  The surviving occurrences use their literal shift-by-two map. -/
theorem noncrossing_of_prefix_leaf
    (p : Fin (2 + M) → Fin (2 + M)) (hp : Function.Involutive p)
    (hzero : p 0 = 1) (T : LinearMatching M)
    (hshift : ∀ x : Fin M, p (Fin.natAdd 2 x) = Fin.natAdd 2 (T.partner x)) :
    ∀ a c, ¬ (a.val < c.val ∧ c.val < (p a).val ∧ (p a).val < (p c).val) := by
  have hone : p 1 = 0 := by
    simpa only [hzero] using hp (0 : Fin (2 + M))
  have heq : p = (prependLeafLinear T).partner := by
    funext a
    rcases leaf_slot_cases a with rfl | rfl | ⟨x, rfl⟩
    · rw [hzero, prependLeafLinear_partner_zero]
    · rw [hone]
      change 0 = prependLeafPartner T 1
      rw [prependLeafPartner_one]
    · rw [hshift, prependLeafLinear_partner_shift]
  rw [heq]
  exact (prependLeafLinear T).noncrossing

theorem LinearMatching.partner_one_of_zero (T : LinearMatching (2 + M))
    (hzero : T.partner 0 = 1) : T.partner 1 = 0 := by
  simpa only [hzero] using T.involutive (0 : Fin (2 + M))

/-- No surviving occurrence is paired with one of the removed occurrences. -/
theorem LinearMatching.partner_shift_ge_two (T : LinearMatching (2 + M))
    (hzero : T.partner 0 = 1) (x : Fin M) :
    2 ≤ (T.partner (Fin.natAdd 2 x)).val := by
  have hone := T.partner_one_of_zero hzero
  by_contra hbad
  have hc : (T.partner (Fin.natAdd 2 x)).val = 0 ∨
      (T.partner (Fin.natAdd 2 x)).val = 1 := by omega
  rcases hc with hc | hc
  · have he : T.partner (Fin.natAdd 2 x) = 0 := by
      apply Fin.ext
      simpa only [Fin.val_zero] using hc
    have hi := T.involutive (Fin.natAdd 2 x)
    rw [he, hzero] at hi
    have hv := congrArg Fin.val hi
    simp only [leaf_one_val, Fin.val_natAdd] at hv
    omega
  · have he : T.partner (Fin.natAdd 2 x) = 1 := by
      apply Fin.ext
      simpa only [leaf_one_val] using hc
    have hi := T.involutive (Fin.natAdd 2 x)
    rw [he, hone] at hi
    have hv := congrArg Fin.val hi
    simp only [Fin.val_zero, Fin.val_natAdd] at hv
    omega

def removeLeafPartner (T : LinearMatching (2 + M)) (hzero : T.partner 0 = 1)
    (x : Fin M) : Fin M :=
  ⟨(T.partner (Fin.natAdd 2 x)).val - 2, by
    have hb := T.partner_shift_ge_two hzero x
    have ht := (T.partner (Fin.natAdd 2 x)).isLt
    omega⟩

theorem removeLeafPartner_shift (T : LinearMatching (2 + M))
    (hzero : T.partner 0 = 1) (x : Fin M) :
    Fin.natAdd 2 (removeLeafPartner T hzero x) = T.partner (Fin.natAdd 2 x) := by
  apply Fin.ext
  have hb := T.partner_shift_ge_two hzero x
  dsimp [removeLeafPartner]
  omega

/-- Delete the actual first adjacent pair, retaining all surviving occurrences. -/
def removeLeafLinear (T : LinearMatching (2 + M)) (hzero : T.partner 0 = 1) :
    LinearMatching M where
  partner := removeLeafPartner T hzero
  involutive x := by
    have h := congrArg T.partner (removeLeafPartner_shift T hzero x)
    rw [T.involutive (Fin.natAdd 2 x)] at h
    have h' := (removeLeafPartner_shift T hzero (removeLeafPartner T hzero x)).trans h
    apply Fin.ext
    have hv := congrArg Fin.val h'
    simp only [Fin.val_natAdd] at hv
    omega
  no_fixed x := by
    intro h
    have ht := removeLeafPartner_shift T hzero x
    rw [h] at ht
    exact T.no_fixed (Fin.natAdd 2 x) ht.symm
  noncrossing a c := by
    intro h
    apply T.noncrossing (Fin.natAdd 2 a) (Fin.natAdd 2 c)
    rw [← removeLeafPartner_shift T hzero a, ← removeLeafPartner_shift T hzero c]
    simpa only [Fin.val_natAdd, Nat.add_lt_add_iff_left] using h

@[simp] theorem removeLeafLinear_partner_shift (T : LinearMatching (2 + M))
    (hzero : T.partner 0 = 1) (x : Fin M) :
    Fin.natAdd 2 ((removeLeafLinear T hzero).partner x) = T.partner (Fin.natAdd 2 x) :=
  removeLeafPartner_shift T hzero x

theorem remove_prepend_leaf (T : LinearMatching M) :
    removeLeafLinear (prependLeafLinear T) (prependLeafLinear_partner_zero T) = T := by
  apply LinearMatching.ext
  funext x
  apply Fin.ext
  have h := removeLeafLinear_partner_shift (prependLeafLinear T)
    (prependLeafLinear_partner_zero T) x
  rw [prependLeafLinear_partner_shift] at h
  have hv := congrArg Fin.val h
  simp only [Fin.val_natAdd] at hv
  omega

theorem prepend_remove_leaf (T : LinearMatching (2 + M)) (hzero : T.partner 0 = 1) :
    prependLeafLinear (removeLeafLinear T hzero) = T := by
  apply LinearMatching.ext
  funext a
  rcases leaf_slot_cases a with rfl | rfl | ⟨x, rfl⟩
  · rw [prependLeafLinear_partner_zero]
    exact hzero.symm
  · change prependLeafPartner (removeLeafLinear T hzero) 1 = T.partner 1
    rw [prependLeafPartner_one, T.partner_one_of_zero hzero]
  · rw [prependLeafLinear_partner_shift]
    exact removeLeafLinear_partner_shift T hzero x

/-- Literal NC adjacent-pair insertion/deletion is an inverse equivalence. -/
def adjacentLeafEquiv (M : ℕ) :
    {T : LinearMatching (2 + M) // T.partner 0 = 1} ≃ LinearMatching M where
  toFun T := removeLeafLinear T.val T.property
  invFun T := ⟨prependLeafLinear T, prependLeafLinear_partner_zero T⟩
  left_inv T := Subtype.ext (prepend_remove_leaf T.val T.property)
  right_inv := remove_prepend_leaf

/-- Linear and cyclic coordinates retain exactly the same side occurrences. -/
def contourLinearEquiv (N : ℕ) [NeZero N] : Contour N ≃ LinearMatching N where
  toFun := Contour.toLinear
  invFun := LinearMatching.toContour
  left_inv := Contour.toLinear_toContour
  right_inv := LinearMatching.toContour_toLinear

@[simp] private theorem leaf_finEquiv_zero :
    contourFinEquiv (2 + M) (0 : Fin (2 + M)) = 0 := by
  simp [contourFinEquiv]

@[simp] private theorem leaf_finEquiv_one :
    contourFinEquiv (2 + M) (1 : Fin (2 + M)) = 1 := by
  simp [contourFinEquiv]

theorem Contour.toLinear_prefix_iff (T : Contour (2 + M)) :
    T.toLinear.partner 0 = 1 ↔ T.partner 0 = 1 := by
  constructor
  · intro h
    have ht := congrArg (contourFinEquiv (2 + M)) h
    simpa only [Contour.toLinear, Equiv.apply_symm_apply,
      leaf_finEquiv_zero, leaf_finEquiv_one] using ht
  · intro h
    apply (contourFinEquiv (2 + M)).injective
    simpa only [Contour.toLinear, Equiv.apply_symm_apply,
      leaf_finEquiv_zero, leaf_finEquiv_one] using h

/-- Remove an adjacent cyclic prefix pair without introducing `ZMod 0` slots. -/
def contourAdjacentLeafEquiv (M : ℕ) :
    {T : Contour (2 + M) // T.partner 0 = 1} ≃ LinearMatching M :=
  (Equiv.subtypeEquiv (contourLinearEquiv (2 + M))
    (fun T => T.toLinear_prefix_iff.symm)).trans (adjacentLeafEquiv M)

/-- For nonempty survivors, deletion returns their actual cyclic contour. -/
def contourAdjacentLeafEquivNonempty (M : ℕ) [NeZero M] :
    {T : Contour (2 + M) // T.partner 0 = 1} ≃ Contour M :=
  (contourAdjacentLeafEquiv M).trans (contourLinearEquiv M).symm

end GinibreProducts.Series.TreeContour
