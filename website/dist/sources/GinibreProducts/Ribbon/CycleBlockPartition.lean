import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Lean.Elab.Tactic.Omega

/-!
# Rooted partitions of a literal finite circuit

Strict endpoints determine disjoint consecutive intervals. Every original
position lies in a unique interval, so the block and offset coordinates
give an equivalence with the original circuit. Positive lengths recover
the endpoints by their literal prefix sums.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CycleBlockPartition
noncomputable section

open scoped BigOperators

/-- The final endpoint is included; it is the circuit length, not a position. -/
structure RootedPartition (r L : ℕ) where
  endpoint : Fin (r + 1) → ℕ
  strictMono : StrictMono endpoint
  zero : endpoint 0 = 0
  last : endpoint (Fin.last r) = L

namespace RootedPartition

variable {r L : ℕ} (P : RootedPartition r L)

def start (t : Fin r) : ℕ := P.endpoint t.castSucc

def stop (t : Fin r) : ℕ := P.endpoint t.succ

def gap (t : Fin r) : ℕ := P.stop t - P.start t

theorem start_lt_stop (t : Fin r) : P.start t < P.stop t :=
  P.strictMono t.castSucc_lt_succ

theorem gap_pos (t : Fin r) : 0 < P.gap t := by
  have h := P.start_lt_stop t
  unfold gap
  omega

theorem start_add_gap (t : Fin r) : P.start t + P.gap t = P.stop t := by
  have h := P.start_lt_stop t
  unfold gap
  omega

theorem stop_le_L (t : Fin r) : P.stop t ≤ L := by
  have h := P.strictMono.monotone t.succ.le_last
  simpa only [stop, P.last] using h

theorem start_lt_L (t : Fin r) : P.start t < L :=
  (P.start_lt_stop t).trans_le (P.stop_le_L t)

private theorem partialSum_last (d : Fin r → ℕ) :
    Fin.partialSum d (Fin.last r) = ∑ t, d t := by
  change ((List.ofFn d).take r).sum = _
  rw [show (List.ofFn d).take r = List.ofFn d from
    List.take_of_length_le (by simp)]
  exact Fin.sum_ofFn d

/-- The endpoints are forced by the successive interval lengths. -/
theorem partialSum_gap (i : Fin (r + 1)) :
    Fin.partialSum P.gap i = P.endpoint i := by
  refine Fin.inductionOn i ?_ ?_
  · rw [Fin.partialSum_zero, P.zero]
  · intro j ih
    rw [Fin.partialSum_succ, ih]
    exact P.start_add_gap j

theorem sum_gap : (∑ t : Fin r, P.gap t) = L := by
  have h := P.partialSum_gap (Fin.last r)
  rw [partialSum_last, P.last] at h
  exact h

theorem interval_unique {i : ℕ} {t u : Fin r}
    (ht : P.start t ≤ i ∧ i < P.stop t)
    (hu : P.start u ≤ i ∧ i < P.stop u) : t = u := by
  rcases lt_trichotomy t u with hlt | heq | hgt
  · have hidx : t.succ ≤ u.castSucc := by
      change t.val + 1 ≤ u.val
      change t.val < u.val at hlt
      omega
    have hsep := P.strictMono.monotone hidx
    change P.stop t ≤ P.start u at hsep
    omega
  · exact heq
  · have hidx : u.succ ≤ t.castSucc := by
      change u.val + 1 ≤ t.val
      change u.val < t.val at hgt
      omega
    have hsep := P.strictMono.monotone hidx
    change P.stop u ≤ P.start t at hsep
    omega

/-- Locate a position by the first endpoint strictly above it. -/
theorem exists_interval (i : Fin L) :
    ∃ t : Fin r, P.start t ≤ i.val ∧ i.val < P.stop t := by
  classical
  let above : ℕ → Prop := fun k =>
    ∃ hk : k < r + 1, i.val < P.endpoint ⟨k, hk⟩
  have hex : ∃ k, above k := by
    refine ⟨r, Nat.lt_succ_self r, ?_⟩
    simpa only [show (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r from rfl,
      P.last] using i.isLt
  let k := Nat.find hex
  obtain ⟨hk, hki⟩ := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra hnot
    have hz : k = 0 := by omega
    have heq : (⟨k, hk⟩ : Fin (r + 1)) = 0 := Fin.ext hz
    rw [heq, P.zero] at hki
    omega
  let t : Fin r := ⟨k - 1, by omega⟩
  have hsucc : t.succ = ⟨k, hk⟩ := by
    apply Fin.ext
    change k - 1 + 1 = k
    omega
  refine ⟨t, ?_, ?_⟩
  · change P.endpoint t.castSucc ≤ i.val
    by_contra hnot
    have hprev : above (k - 1) := ⟨by omega, lt_of_not_ge hnot⟩
    have hmin := Nat.find_min' hex hprev
    change k ≤ k - 1 at hmin
    omega
  · change i.val < P.endpoint t.succ
    simpa only [hsucc] using hki

theorem existsUnique_interval (i : Fin L) :
    ∃! t : Fin r, P.start t ≤ i.val ∧ i.val < P.stop t := by
  obtain ⟨t, ht⟩ := P.exists_interval i
  exact ⟨t, ht, fun u hu => P.interval_unique hu ht⟩

def position (x : Σ t : Fin r, Fin (P.gap t)) : Fin L :=
  ⟨P.start x.1 + x.2.val, by
    have hgap := P.start_add_gap x.1
    have hstop := P.stop_le_L x.1
    have hoff := x.2.isLt
    omega⟩

@[simp] theorem position_val (x : Σ t : Fin r, Fin (P.gap t)) :
    (P.position x).val = P.start x.1 + x.2.val := rfl

theorem position_bounds (x : Σ t : Fin r, Fin (P.gap t)) :
    P.start x.1 ≤ (P.position x).val ∧ (P.position x).val < P.stop x.1 := by
  have hgap := P.start_add_gap x.1
  have hoff := x.2.isLt
  simp only [position_val]
  omega

theorem position_injective : Function.Injective P.position := by
  rintro ⟨t, q⟩ ⟨u, v⟩ heq
  have hval := congrArg Fin.val heq
  have ht := P.position_bounds ⟨t, q⟩
  have hu := P.position_bounds ⟨u, v⟩
  rw [← heq] at hu
  have htu : t = u := P.interval_unique ht hu
  cases htu
  have hq : q = v := by
    apply Fin.ext
    change P.start t + q.val = P.start t + v.val at hval
    omega
  cases hq
  rfl

theorem position_surjective : Function.Surjective P.position := by
  intro i
  obtain ⟨t, hlo, hhi⟩ := P.exists_interval i
  let q : Fin (P.gap t) := ⟨i.val - P.start t, by
    have hgap := P.start_add_gap t
    omega⟩
  refine ⟨⟨t, q⟩, Fin.ext ?_⟩
  change P.start t + (i.val - P.start t) = i.val
  omega

/-- Coordinates and inverse are derived from the disjoint literal intervals. -/
def positionEquiv : (Σ t : Fin r, Fin (P.gap t)) ≃ Fin L :=
  Equiv.ofBijective P.position ⟨P.position_injective, P.position_surjective⟩

@[simp] theorem positionEquiv_apply_val (x : Σ t : Fin r, Fin (P.gap t)) :
    (P.positionEquiv x).val = P.start x.1 + x.2.val := rfl

theorem positionEquiv_symm_interval (i : Fin L) :
    P.start (P.positionEquiv.symm i).1 ≤ i.val ∧
      i.val < P.stop (P.positionEquiv.symm i).1 := by
  have h := P.position_bounds (P.positionEquiv.symm i)
  change P.start (P.positionEquiv.symm i).1 ≤
      (P.positionEquiv (P.positionEquiv.symm i)).val ∧
    (P.positionEquiv (P.positionEquiv.symm i)).val <
      P.stop (P.positionEquiv.symm i).1 at h
  simpa only [Equiv.apply_symm_apply] using h

theorem positionEquiv_symm_fst_eq (i : Fin L) {t : Fin r}
    (ht : P.start t ≤ i.val ∧ i.val < P.stop t) :
    (P.positionEquiv.symm i).1 = t :=
  P.interval_unique (P.positionEquiv_symm_interval i) ht

theorem positionEquiv_symm_offset (i : Fin L) :
    (P.positionEquiv.symm i).2.val =
      i.val - P.start (P.positionEquiv.symm i).1 := by
  have h := congrArg Fin.val (P.positionEquiv.apply_symm_apply i)
  rw [positionEquiv_apply_val] at h
  omega

/-- Positive prescribed lengths determine a rooted partition by prefix sums. -/
def fromGaps (d : Fin r → ℕ) (hpos : ∀ t, 0 < d t)
    (hsum : (∑ t, d t) = L) : RootedPartition r L where
  endpoint := Fin.partialSum d
  strictMono := Fin.strictMono_iff_lt_succ.mpr (fun t => by
    rw [Fin.partialSum_succ]
    exact Nat.lt_add_of_pos_right (hpos t))
  zero := Fin.partialSum_zero d
  last := (partialSum_last d).trans hsum

@[simp] theorem gap_fromGaps (d : Fin r → ℕ) (hpos : ∀ t, 0 < d t)
    (hsum : (∑ t, d t) = L) (t : Fin r) :
    (fromGaps d hpos hsum).gap t = d t := by
  change Fin.partialSum d t.succ - Fin.partialSum d t.castSucc = d t
  rw [Fin.partialSum_succ, Nat.add_sub_cancel_left]

@[ext] theorem ext {P Q : RootedPartition r L}
    (h : ∀ i, P.endpoint i = Q.endpoint i) : P = Q := by
  have he : P.endpoint = Q.endpoint := funext h
  cases P
  cases Q
  cases he
  rfl

theorem ext_of_gap {P Q : RootedPartition r L}
    (h : ∀ t, P.gap t = Q.gap t) : P = Q := by
  apply ext
  intro i
  rw [← P.partialSum_gap i, ← Q.partialSum_gap i]
  exact congrArg (fun d : Fin r → ℕ => Fin.partialSum d i) (funext h)

@[simp] theorem fromGaps_gap :
    fromGaps P.gap P.gap_pos P.sum_gap = P := by
  apply ext_of_gap
  intro t
  exact gap_fromGaps P.gap P.gap_pos P.sum_gap t

private theorem rotate_val {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  haveI : NeZero n := i.neZero
  rw [finRotate_apply]
  change (i.val + 1 % n) % n = (i.val + 1) % n
  exact Nat.add_mod_mod _ _ _

theorem next_start_eq_stop_mod [NeZero r] (t : Fin r) :
    P.start (finRotate r t) = P.stop t % L := by
  have hrot := rotate_val t
  by_cases hnext : t.val + 1 < r
  · rw [Nat.mod_eq_of_lt hnext] at hrot
    have heq : (finRotate r t).castSucc = t.succ := by
      apply Fin.ext
      exact hrot
    have hlt : P.stop t < L := by
      have hidx : t.succ < Fin.last r := by
        change t.val + 1 < r
        exact hnext
      simpa only [stop, P.last] using P.strictMono hidx
    change P.endpoint (finRotate r t).castSucc = P.stop t % L
    rw [heq, Nat.mod_eq_of_lt hlt]
    rfl
  · have hlast : t.val + 1 = r := by omega
    have hzero : finRotate r t = 0 := by
      apply Fin.ext
      simpa only [hlast, Nat.mod_self, Fin.val_zero] using hrot
    have heq : t.succ = Fin.last r := by
      apply Fin.ext
      exact hlast
    rw [hzero]
    change P.endpoint 0 = P.endpoint t.succ % L
    rw [P.zero, heq, P.last, Nat.mod_self]

/-- Successor advances within a block, or to offset zero in the next block. -/
theorem positionEquiv_rotate [NeZero r] (t : Fin r) (q : Fin (P.gap t)) :
    finRotate L (P.positionEquiv ⟨t, q⟩) =
      if h : q.val + 1 < P.gap t then
        P.positionEquiv ⟨t, ⟨q.val + 1, h⟩⟩
      else P.positionEquiv ⟨finRotate r t, ⟨0, P.gap_pos _⟩⟩ := by
  split_ifs with h
  · apply Fin.ext
    rw [rotate_val, positionEquiv_apply_val, positionEquiv_apply_val]
    have hgap := P.start_add_gap t
    have hstop := P.stop_le_L t
    have hlt : P.start t + q.val + 1 < L := by omega
    rw [show P.start t + q.val + 1 = P.start t + (q.val + 1) by omega,
      Nat.mod_eq_of_lt (by omega)]
  · apply Fin.ext
    rw [rotate_val, positionEquiv_apply_val, positionEquiv_apply_val]
    have hgap := P.start_add_gap t
    have hoff := q.isLt
    have hend : P.start t + q.val + 1 = P.stop t := by omega
    rw [hend, ← P.next_start_eq_stop_mod t, Nat.add_zero]

end RootedPartition
end
end GinibreProducts.Ribbon.CycleBlockPartition
