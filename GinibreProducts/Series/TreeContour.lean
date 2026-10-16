import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

/-!
# Periodic plane-tree contours and changes of starting corner

A nonempty plane-tree contour can be encoded by a noncrossing matching of
its cyclic side occurrences.  This file records this finite encoding and
proves that changing its starting corner preserves every occurrence, including
an independently marked corner.  Compatibility with a periodic colored word
is transported at the same time.

`GinibreContour` uses the literal triangular color word, with opposite arrows
on paired sides.  Its zero-period member is the single trivial tree.  The
equivalence with the ordered trees in `DecoratedTrees` and the first-branch
spine decomposition are separate obligations; neither is assumed here.
-/

set_option autoImplicit false

namespace GinibreProducts.Series.TreeContour

variable {L P : ℕ}

/-- Two chords cross when their four endpoints alternate in cyclic order.
The first endpoint is used as the origin, so the condition is independent
of any choice of a distinguished starting corner. -/
def Crossing (a b c d : ZMod L) : Prop :=
  0 < (c - a).val ∧ (c - a).val < (b - a).val ∧
    (b - a).val < (d - a).val

@[simp] theorem crossing_add_right_iff (a b c d t : ZMod L) :
    Crossing (a + t) (b + t) (c + t) (d + t) ↔ Crossing a b c d := by
  simp only [Crossing, add_sub_add_right_eq_sub]

/-- A plane-tree contour represented by the pairing of its side occurrences.
The contour positions are cyclically ordered; the root corner is position
zero.  There are no vertex names or symmetry quotients in the data. -/
@[ext] structure Contour (L : ℕ) where
  partner : ZMod L → ZMod L
  involutive : Function.Involutive partner
  no_fixed : ∀ a, partner a ≠ a
  noncrossing : ∀ a c, ¬ Crossing a (partner a) c (partner c)

instance [NeZero L] : Finite (Contour L) := by
  apply Finite.of_injective (fun T : Contour L => T.partner)
  intro T U h
  exact Contour.ext h

noncomputable instance [NeZero L] : Fintype (Contour L) := Fintype.ofFinite _

/-- Re-root the contour at its old corner `t`.  An old corner `a` has new
position `a - t`. -/
def rotate (t : ZMod L) (T : Contour L) : Contour L where
  partner a := T.partner (a + t) - t
  involutive a := by
    simp only [sub_add_cancel]
    rw [T.involutive (a + t), add_sub_cancel_right]
  no_fixed a := by
    intro h
    apply T.no_fixed (a + t)
    have := congrArg (fun x : ZMod L => x + t) h
    simpa only [sub_add_cancel] using this
  noncrossing a c := by
    intro h
    apply T.noncrossing (a + t) (c + t)
    have h' := (crossing_add_right_iff a (T.partner (a + t) - t)
      c (T.partner (c + t) - t) t).2 h
    simpa only [sub_add_cancel] using h'

@[simp] theorem rotate_partner (t : ZMod L) (T : Contour L) (a : ZMod L) :
    (rotate t T).partner a = T.partner (a + t) - t := rfl

@[simp] theorem rotate_zero (T : Contour L) : rotate 0 T = T := by
  ext a
  simp [rotate]

theorem rotate_rotate (t u : ZMod L) (T : Contour L) :
    rotate u (rotate t T) = rotate (u + t) T := by
  ext a
  simp only [rotate_partner, add_assoc, sub_sub, add_comm t u]

/-- Changing the root corner is a bijection of the actual finite contour
data, even if the unrooted tree has nontrivial automorphisms. -/
def rotateEquiv (t : ZMod L) : Contour L ≃ Contour L where
  toFun := rotate t
  invFun := rotate (-t)
  left_inv T := by rw [rotate_rotate, neg_add_cancel, rotate_zero]
  right_inv T := by rw [rotate_rotate, add_neg_cancel, rotate_zero]

variable {Label : Type*}

/-- Compatibility with a periodic word.  `reverse` reverses the arrow on a
side, and `q` maps an actual side occurrence to its position in one period. -/
def Compatible (q : ZMod L →+ ZMod P) (word : ZMod P → Label)
    (reverse : Label → Label) (phase : ZMod P) (T : Contour L) : Prop :=
  ∀ a, word (phase + q a) = reverse (word (phase + q (T.partner a)))

/-- Finite colored contours with a prescribed starting position in the word. -/
abbrev PeriodicContour (q : ZMod L →+ ZMod P) (word : ZMod P → Label)
    (reverse : Label → Label) (phase : ZMod P) :=
  {T : Contour L // Compatible q word reverse phase T}

theorem compatible_rotate_iff (q : ZMod L →+ ZMod P)
    (word : ZMod P → Label) (reverse : Label → Label)
    (phase : ZMod P) (t : ZMod L) (T : Contour L) :
    Compatible q word reverse (phase + q t) (rotate t T) ↔
      Compatible q word reverse phase T := by
  constructor
  · intro h a
    have ha := h (a - t)
    simpa [Compatible, rotate_partner, map_add, map_sub,
      sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using ha
  · intro h a
    have ha := h (a + t)
    simpa [Compatible, rotate_partner, map_add, map_sub,
      sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using ha

/-- The phase changes by exactly the number of sides through which the root
corner is moved. -/
def periodicRotateEquiv (q : ZMod L →+ ZMod P)
    (word : ZMod P → Label) (reverse : Label → Label)
    (phase : ZMod P) (t : ZMod L) :
    PeriodicContour q word reverse phase ≃
      PeriodicContour q word reverse (phase + q t) :=
  Equiv.subtypeEquiv (rotateEquiv t)
    (fun T => (compatible_rotate_iff q word reverse phase t T).symm)

/-- A specified corner occurrence is transported with the tree.  The map on
marks is a bijection of positions, regardless of which positions have the
same supporting vertex. -/
def markedPeriodicRotateEquiv (q : ZMod L →+ ZMod P)
    (word : ZMod P → Label) (reverse : Label → Label)
    (phase : ZMod P) (t : ZMod L) :
    (PeriodicContour q word reverse phase × ZMod L) ≃
      (PeriodicContour q word reverse (phase + q t) × ZMod L) where
  toFun x := (periodicRotateEquiv q word reverse phase t x.1, x.2 - t)
  invFun y := ((periodicRotateEquiv q word reverse phase t).symm y.1, y.2 + t)
  left_inv x := by simp
  right_inv y := by simp

@[simp] theorem markedPeriodicRotateEquiv_mark (q : ZMod L →+ ZMod P)
    (word : ZMod P → Label) (reverse : Label → Label)
    (phase : ZMod P) (t : ZMod L)
    (x : PeriodicContour q word reverse phase × ZMod L) :
    (markedPeriodicRotateEquiv q word reverse phase t x).2 = x.2 - t := rfl

/-- The transported mark is the same occurrence in the periodic color word.
In particular a color-`K` corner mark remains a color-`K` corner mark. -/
theorem markedPeriodicRotateEquiv_phase (q : ZMod L →+ ZMod P)
    (word : ZMod P → Label) (reverse : Label → Label)
    (phase : ZMod P) (t : ZMod L)
    (x : PeriodicContour q word reverse phase × ZMod L) :
    (phase + q t) + q (markedPeriodicRotateEquiv q word reverse phase t x).2 =
      phase + q x.2 := by
  rw [markedPeriodicRotateEquiv_mark, map_sub]
  abel

/-- Every phase can be reached when the contour consists of whole periods. -/
noncomputable def changePhaseEquiv (q : ZMod L →+ ZMod P)
    (hq : Function.Surjective q) (word : ZMod P → Label)
    (reverse : Label → Label) (phase phase' : ZMod P) :
    PeriodicContour q word reverse phase ≃ PeriodicContour q word reverse phase' := by
  classical
  let t := Classical.choose (hq (phase' - phase))
  have ht : q t = phase' - phase := Classical.choose_spec (hq (phase' - phase))
  have he : phase + q t = phase' := by rw [ht]; abel
  rw [← he]
  exact periodicRotateEquiv q word reverse phase t

/-- Each matrix color has its ascending and descending occurrences in one
period.  The Boolean is the transpose indicator used by `MatrixLetter`:
ascending is `false`, descending is `true`.  Color indices `0,…,K-1`
represent manuscript colors `1,…,K`. -/
def ginibreLetter (K : ℕ) [NeZero K] (p : ZMod (2 * K)) : Fin K × Bool :=
  if h : p.val < K then (⟨p.val, h⟩, false)
  else (⟨2 * K - 1 - p.val, by have hp := p.val_lt; omega⟩, true)

/-- The same color read in the opposite direction. -/
def reverseLetter {K : ℕ} (x : Fin K × Bool) : Fin K × Bool := (x.1, !x.2)

@[simp] theorem reverseLetter_involutive {K : ℕ} (x : Fin K × Bool) :
    reverseLetter (reverseLetter x) = x := by cases x; simp [reverseLetter]

/-- Oppositely read occurrences of one color have complementary positions
in the triangular word.  This identifies the exact possible positions of
the mates of the first ascending spine. -/
theorem ginibreLetter_eq_reverse_iff (K : ℕ) [NeZero K]
    (p q : ZMod (2 * K)) :
    ginibreLetter K p = reverseLetter (ginibreLetter K q) ↔
      p.val + q.val + 1 = 2 * K := by
  have hp := p.val_lt
  have hq := q.val_lt
  by_cases hpK : p.val < K <;> by_cases hqK : q.val < K <;>
    simp [ginibreLetter, reverseLetter, hpK, hqK, Prod.mk.injEq, Fin.ext_iff] <;>
    omega

/-- Reduction of a contour side position to its position in one whole period. -/
def periodMap (K m : ℕ) : ZMod (2 * K * m) →+ ZMod (2 * K) :=
  (ZMod.castHom (dvd_mul_right (2 * K) m) (ZMod (2 * K))).toAddMonoidHom

theorem periodMap_surjective (K m : ℕ) : Function.Surjective (periodMap K m) :=
  ZMod.castHom_surjective (dvd_mul_right (2 * K) m)

/-- The finite nontrivial periodic contours of the real Ginibre word. -/
abbrev NonemptyGinibreContour (K m : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) :=
  PeriodicContour (periodMap K m) (ginibreLetter K) reverseLetter phase

/-- The empty contour is one trivial tree; all positive sizes use the actual
cyclic matching encoding.  A positive size is the number of color-`K` corner
occurrences, rather than the number of distinct vertices of that color. -/
def GinibreContour (K : ℕ) [NeZero K] (phase : ZMod (2 * K)) : ℕ → Type
  | 0 => PUnit
  | m + 1 => NonemptyGinibreContour K (m + 1) phase

instance (K : ℕ) [NeZero K] (phase : ZMod (2 * K)) (m : ℕ) :
    Finite (GinibreContour K phase m) := by
  cases m with
  | zero => unfold GinibreContour; infer_instance
  | succ m => unfold GinibreContour NonemptyGinibreContour; infer_instance

noncomputable instance ginibreContourFintype (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (m : ℕ) : Fintype (GinibreContour K phase m) :=
  Fintype.ofFinite _

/-- Actual finite contour counts are independent of the starting color and
direction, including the trivial contour. -/
noncomputable def ginibreChangePhaseEquiv (K : ℕ) [NeZero K]
    (phase phase' : ZMod (2 * K)) (m : ℕ) :
    GinibreContour K phase m ≃ GinibreContour K phase' m := by
  cases m with
  | zero => exact Equiv.refl PUnit
  | succ m =>
      exact changePhaseEquiv (periodMap K (m + 1))
        (periodMap_surjective K (m + 1)) (ginibreLetter K) reverseLetter phase phase'

theorem ginibreContour_card_phase_independent (K : ℕ) [NeZero K]
    (phase phase' : ZMod (2 * K)) (m : ℕ) :
    Nat.card (GinibreContour K phase m) = Nat.card (GinibreContour K phase' m) :=
  Nat.card_congr (ginibreChangePhaseEquiv K phase phase' m)

@[simp] theorem ginibreContour_card_zero (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) : Nat.card (GinibreContour K phase 0) = 1 := by
  simp [GinibreContour]

end GinibreProducts.Series.TreeContour
