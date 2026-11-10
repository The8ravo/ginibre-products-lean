import GinibreProducts.Probability.TraceIncidence
import GinibreProducts.Series.TreeContour
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fin.Rev

/-! # Matrix layer and Gram-factor coordinates for the actual trace slots

Every slot of the literal ordered trace word has a matrix color, a face,
a Gram-factor occurrence, and a transpose flag.  The equivalence below is
obtained from the actual word positions, so the layer label is justified by
the letter at that position.
-/

set_option autoImplicit false

namespace GinibreProducts
noncomputable section
namespace TraceExpansion

/-- Lookup of a local layer and transpose flag in the literal Gram word. -/
theorem gramLetters_get_of_val (K : ℕ) (a : Fin K) (b : Bool)
    (i : Fin (gramLetters K).length)
    (hi : i.val = if b then 2 * K - 1 - a.val else a.val) :
    (gramLetters K).get i = (a, b) := by
  cases b with
  | false =>
      change i.val = a.val at hi
      have hiK : i.val < K := by omega
      rw [List.get_eq_getElem]
      unfold gramLetters
      rw [List.getElem_append_left (by simpa using hiK), List.getElem_ofFn]
      apply Prod.ext
      · exact Fin.ext hi
      · rfl
  | true =>
      change i.val = 2 * K - 1 - a.val at hi
      have hiK : K ≤ i.val := by omega
      rw [List.get_eq_getElem]
      unfold gramLetters
      rw [List.getElem_append_right (by simpa using hiK),
        List.getElem_reverse, List.getElem_ofFn]
      apply Prod.ext
      · apply Fin.ext
        simp only [List.length_ofFn]
        change K - 1 - (i.val - K) = a.val
        omega
      · rfl

/-- Repeating a Gram word preserves the local letter at every block. -/
theorem traceLetters_getElem?_block (K m q r : ℕ)
    (hq : q < m) (hr : r < 2 * K) :
    (traceLetters K m)[2 * K * q + r]? = (gramLetters K)[r]? := by
  induction m generalizing q with
  | zero => omega
  | succ m ih =>
      cases q with
      | zero =>
          simp only [Nat.mul_zero, Nat.zero_add, traceLetters]
          exact List.getElem?_append_left (by simpa using hr)
      | succ q =>
          rw [traceLetters, List.getElem?_append_right (by rw [length_gramLetters, Nat.mul_succ]; omega),
            length_gramLetters, Nat.mul_succ]
          rw [show 2 * K * q + 2 * K + r - 2 * K = 2 * K * q + r by omega]
          exact ih q (by omega)

theorem traceLetters_get_block (K m : ℕ) (q : Fin m) (r : Fin (2 * K))
    (i : Fin (traceLetters K m).length)
    (hi : i.val = 2 * K * q.val + r.val) :
    (traceLetters K m).get i =
      (gramLetters K).get ⟨r.val, by rw [length_gramLetters]; exact r.isLt⟩ := by
  have h := traceLetters_getElem?_block K m q.val r.val q.isLt r.isLt
  rw [← hi] at h
  rw [List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (by rw [length_gramLetters]; exact r.isLt)] at h
  simpa only [List.get_eq_getElem] using Option.some.inj h

/-- The two occurrences of matrix layer `a` in one ordered Gram word. -/
def gramSlotEquiv (K : ℕ) : (Fin K × Bool) ≃ Fin (2 * K) :=
  (((Equiv.prodComm (Fin K) Bool).trans (Equiv.boolProdEquivSum (Fin K))).trans
      (Equiv.sumCongr (Equiv.refl (Fin K)) Fin.revPerm)).trans
    (finSumFinEquiv.trans (finCongr (by omega : K + K = 2 * K)))

theorem gramSlotEquiv_val (K : ℕ) (a : Fin K) (b : Bool) :
    (gramSlotEquiv K (a, b)).val =
      if b then 2 * K - 1 - a.val else a.val := by
  cases b with
  | false => rfl
  | true =>
      change K + a.rev.val = 2 * K - 1 - a.val
      rw [Fin.val_rev]
      omega

/-- A factor number and its local Gram-word position give the literal
slot index in the repeated trace word. -/
def traceBlockSlotEquiv (K m : ℕ) :
    (Fin m × (Fin K × Bool)) ≃ Fin (traceLetters K m).length :=
  ((Equiv.prodCongr (Equiv.refl (Fin m)) (gramSlotEquiv K)).trans
    finProdFinEquiv).trans
      (finCongr (by rw [length_traceLetters]; exact Nat.mul_comm m (2 * K)))

theorem traceBlockSlotEquiv_val (K m : ℕ) (q : Fin m) (a : Fin K) (b : Bool) :
    (traceBlockSlotEquiv K m (q, (a, b))).val =
      2 * K * q.val + (if b then 2 * K - 1 - a.val else a.val) := by
  change (gramSlotEquiv K (a, b)).val + 2 * K * q.val = _
  rw [gramSlotEquiv_val]
  exact Nat.add_comm _ _

/-- The coordinates of a slot reproduce its actual letter, including its
transpose flag. -/
theorem traceBlockSlotEquiv_letter (K m : ℕ) (q : Fin m) (a : Fin K) (b : Bool) :
    (traceLetters K m).get (traceBlockSlotEquiv K m (q, (a, b))) = (a, b) := by
  rw [traceLetters_get_block K m q (gramSlotEquiv K (a, b)) _ (by
    simp only [traceBlockSlotEquiv_val, gramSlotEquiv_val])]
  exact gramLetters_get_of_val K a b _ (gramSlotEquiv_val K a b)

/-- Reorder the explicit face and factor labels without changing them. -/
def traceLayerFactorReindexEquiv {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    (Fin K × ((Σ j : Fin s, Fin (n j)) × Bool)) ≃
      (Σ j : Fin s, Fin (n j) × (Fin K × Bool)) where
  toFun x := ⟨x.2.1.1, (x.2.1.2, (x.1, x.2.2))⟩
  invFun x := (x.2.2.1, (⟨x.1, x.2.1⟩, x.2.2.2))
  left_inv x := by rcases x with ⟨a, ⟨⟨j, q⟩, b⟩⟩; rfl
  right_inv x := by rcases x with ⟨j, ⟨q, ⟨a, b⟩⟩⟩; rfl

/-- The actual ordered slots, indexed by matrix layer and signed factor. -/
def traceSlotLayersEquiv {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    MixedTraceSlots K n ≃
      (Fin K × ((Σ j : Fin s, Fin (n j)) × Bool)) :=
  ((traceLayerFactorReindexEquiv K n).trans
    ((Equiv.sigmaCongrRight (fun j => traceBlockSlotEquiv K (n j))).trans toLex)).symm

@[simp] theorem traceSlotLayersEquiv_symm_face {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (a : Fin K) (j : Fin s) (q : Fin (n j)) (b : Bool) :
    ((traceSlotLayersEquiv K n).symm (a, (⟨j, q⟩, b))).1 = j := rfl

theorem traceSlotLayersEquiv_symm_val {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (a : Fin K) (j : Fin s) (q : Fin (n j)) (b : Bool) :
    ((traceSlotLayersEquiv K n).symm (a, (⟨j, q⟩, b))).2.val =
      2 * K * q.val + (if b then 2 * K - 1 - a.val else a.val) :=
  traceBlockSlotEquiv_val K (n j) q a b

@[simp] theorem slotLetter_traceSlotLayersEquiv_symm {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (a : Fin K) (j : Fin s) (q : Fin (n j)) (b : Bool) :
    slotLetter K n ((traceSlotLayersEquiv K n).symm (a, (⟨j, q⟩, b))) =
      (a, b) :=
  traceBlockSlotEquiv_letter K (n j) q a b

private theorem slotLetter_eq_layer_and_transpose {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (t : MixedTraceSlots K n) :
    slotLetter K n t = ((traceSlotLayersEquiv K n t).1, (traceSlotLayersEquiv K n t).2.2) := by
  obtain ⟨⟨a, ⟨⟨j, q⟩, b⟩⟩, rfl⟩ := (traceSlotLayersEquiv K n).symm.surjective t
  simp only [Equiv.apply_symm_apply, slotLetter_traceSlotLayersEquiv_symm]

/-- The layer coordinate of the slot equivalence is its original matrix color. -/
theorem traceSlotLayersEquiv_color {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ) (t : MixedTraceSlots K n) :
    (traceSlotLayersEquiv K n t).1 = slotColor K n t :=
  (congrArg Prod.fst (slotLetter_eq_layer_and_transpose K n t)).symm

open Series.TreeContour

/-- One literal Gram block is the triangular contour word. -/
theorem gramLetters_get_eq_ginibreLetter (K : ℕ) [NeZero K]
    (u : Fin (gramLetters K).length) :
    (gramLetters K).get u = ginibreLetter K (u.val : ZMod (2 * K)) := by
  let p : ZMod (2 * K) := u.val
  have hu : u.val < 2 * K := by simpa only [length_gramLetters] using u.isLt
  have hp : p.val = u.val := ZMod.val_natCast_of_lt hu
  change _ = ginibreLetter K p
  unfold ginibreLetter
  split
  · exact gramLetters_get_of_val K _ false u hp.symm
  · apply gramLetters_get_of_val
    change u.val = 2 * K - 1 - (2 * K - 1 - p.val)
    omega

/-- Each trace letter is the Gram-block letter at the same residue. -/
theorem traceLetters_get_eq_ginibreLetter (K n : ℕ) [NeZero K]
    (u : Fin (traceLetters K n).length) :
    (traceLetters K n).get u = ginibreLetter K (u.val : ZMod (2 * K)) := by
  have hm : 0 < 2 * K := Nat.pos_of_ne_zero (NeZero.ne _)
  have hu : u.val < n * (2 * K) := by simpa [Nat.mul_comm] using u.isLt
  let q : Fin n := ⟨u.val / (2 * K), (Nat.div_lt_iff_lt_mul hm).mpr hu⟩
  let r : Fin (2 * K) := ⟨u.val % (2 * K), Nat.mod_lt _ hm⟩
  rw [traceLetters_get_block K n q r u (by
    simpa [q, r, Nat.add_comm] using (Nat.mod_add_div u.val (2 * K)).symm)]
  simpa [r, ZMod.natCast_mod] using
    gramLetters_get_eq_ginibreLetter K ⟨r.val, by simpa only [length_gramLetters] using r.isLt⟩

end TraceExpansion
end
end GinibreProducts
