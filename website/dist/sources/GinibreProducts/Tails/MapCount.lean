import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Prod
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Logic.Relation

/-!
# Counting finite real ribbon-map descriptions

We count labeled vertex rotations by their permutation cycles. The resulting
Stirling bound and the factorial estimates combine with a pairing bound and
a free relabeling action to bound the number of marked maps.
-/

set_option autoImplicit false

namespace GinibreProducts.Tails

open Equiv

/-- An exponential bound for permutations with a prescribed number of cycles.
It holds without a minimum-cycle-length hypothesis, so also bounds the
vertex permutations of reduced maps. This follows from the unsigned Stirling
recurrence and supplies the `4 ^ E` in the manuscript's count. -/
theorem stirlingFirst_mul_factorial_le_two_pow_factorial (n k : ℕ) :
    Nat.stirlingFirst n k * k.factorial ≤ 2 ^ n * n.factorial := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hsecond : (k + 1) * (Nat.stirlingFirst n k * k.factorial) ≤
          (n + 1) * (2 ^ n * n.factorial) := by
        by_cases hk : k ≤ n
        · exact Nat.mul_le_mul (Nat.succ_le_succ hk) (ih k)
        · simp [Nat.stirlingFirst_eq_zero_of_lt (lt_of_not_ge hk)]
      rw [Nat.stirlingFirst_succ_succ]
      calc
        _ = n * (Nat.stirlingFirst n (k + 1) * (k + 1).factorial) +
            (k + 1) * (Nat.stirlingFirst n k * k.factorial) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.factorial_succ k]
          ac_rfl
        _ ≤ (n + 1) * (2 ^ n * n.factorial) + (n + 1) * (2 ^ n * n.factorial) :=
          add_le_add (Nat.mul_le_mul (Nat.le_succ n) (ih (k + 1))) hsecond
        _ = _ := by rw [pow_succ, Nat.factorial_succ]; ring

/-- At `2 E` labels the universal Stirling bound has the exact exponential
form needed for real vertex-cycle descriptions. -/
theorem stirlingFirst_two_mul_bound (E V : ℕ) :
    Nat.stirlingFirst (2 * E) V * V.factorial ≤
      4 ^ E * (2 * E).factorial := by
  convert stirlingFirst_mul_factorial_le_two_pow_factorial (2 * E) V using 1
  rw [show (4 : ℕ) = 2 ^ 2 by decide, pow_mul]

private def cycleSetoid {α : Type*} (σ : Perm α) : Setoid α :=
  Relation.EqvGen.setoid (fun x y => σ x = y)

private abbrev Cycles {α : Type*} (σ : Perm α) := Quotient (cycleSetoid σ)

private def cycle {α : Type*} (σ : Perm α) (x : α) : Cycles σ := Quotient.mk _ x

private theorem cycle_step {α : Type*} (σ : Perm α) (x : α) :
    cycle σ x = cycle σ (σ x) := Quotient.sound (Relation.EqvGen.rel _ _ rfl)

/-- A function constant along successor edges descends to the cycles. -/
private def liftCycles {α β : Type*} (σ : Perm α) (f : α → β)
    (h : ∀ x, f x = f (σ x)) : Cycles σ → β :=
  Quotient.lift f fun _ _ e => congrArg
    (Quot.lift f (fun x _ hxy => (h x).trans (congrArg f hxy))) (Quot.eqvGen_sound e)

/-- Number of cycles, including singleton fixed-point cycles. -/
noncomputable def cycleCount {α : Type*} [Finite α] (σ : Perm α) : ℕ :=
  Nat.card (Cycles σ)

private theorem cycleCount_congr {α β : Type*} [Finite α] [Finite β]
    (e : α ≃ β) (σ : Perm α) : cycleCount (e.permCongr σ) = cycleCount σ := by
  let τ := e.permCongr σ
  apply Eq.symm
  exact Nat.card_congr {
    toFun := liftCycles σ (cycle τ ∘ e) fun x => by simpa [τ] using cycle_step τ (e x)
    invFun := liftCycles τ (cycle σ ∘ e.symm) fun y => by
      simpa [τ] using cycle_step σ (e.symm y)
    left_inv := fun q => Quotient.inductionOn q fun x => by
      change cycle σ (e.symm (e x)) = _
      simp [cycle]
    right_inv := fun q => Quotient.inductionOn q fun y => by
      change cycle τ (e (e.symm y)) = cycle τ y
      rw [e.apply_symm_apply] }

private theorem cycleCount_optionCongr {α : Type*} [Finite α] [DecidableEq α]
    (σ : Perm α) : cycleCount σ.optionCongr = cycleCount σ + 1 := by
  let τ := σ.optionCongr
  let f := Option.map (cycle σ)
  have hf (x : Option α) : f x = f (τ x) := by
    cases x with
    | none => rfl
    | some x => exact congrArg some (cycle_step σ x)
  have hg (x : α) : cycle τ (some x) = cycle τ (some (σ x)) := cycle_step τ (some x)
  let g : Option (Cycles σ) → Cycles τ :=
    fun q => q.elim (cycle τ none) (liftCycles σ (cycle τ ∘ some) hg)
  have hcard := Nat.card_congr (β := Option (Cycles σ)) {
    toFun := liftCycles τ f hf
    invFun := g
    left_inv := fun q => Quotient.inductionOn q fun x => by cases x <;> rfl
    right_inv := fun q => match q with
      | none => rfl
      | some q => Quotient.inductionOn q fun _ => rfl }
  simpa only [cycleCount, τ, Finite.card_option] using hcard

/-- Inserting `none` before `p` does not change the cycles of the old points. -/
private theorem cycleCount_insert {α : Type*} [Finite α] [DecidableEq α]
    (p : α) (σ : Perm α) :
    cycleCount (swap none (some p) * σ.optionCongr) = cycleCount σ := by
  let τ := swap none (some p) * σ.optionCongr
  have hn : τ none = some p := by simp [τ]
  have hs (x : α) : τ (some x) = if σ x = p then none else some (σ x) := by
    simp [τ, Equiv.swap_apply_def]
  have hroot : cycle τ none = cycle τ (some p) := hn ▸ cycle_step τ none
  let f : Option α → Cycles σ := fun x => cycle σ (x.getD p)
  have hf (x : Option α) : f x = f (τ x) := by
    cases x with
    | none => simp [f, hn]
    | some x =>
      rw [hs]
      split <;> simpa [f, *] using cycle_step σ x
  have hg (x : α) : cycle τ (some x) = cycle τ (some (σ x)) := by
    have h := cycle_step τ (some x)
    rw [hs] at h
    split at h
    · simpa only [‹σ x = p›] using h.trans hroot
    · exact h
  apply Nat.card_congr
  exact {
    toFun := liftCycles τ f hf
    invFun := liftCycles σ (cycle τ ∘ some) hg
    left_inv := fun q => Quotient.inductionOn q fun x => by
      cases x with
      | none => exact hroot.symm
      | some _ => rfl
    right_inv := fun q => Quotient.inductionOn q fun _ => rfl }

private abbrev CycleFiber (α : Type*) [Finite α] (V : ℕ) :=
  {σ : Perm α // cycleCount σ = V}

private noncomputable def cycleFiberOptionEquiv {α : Type*} [Finite α] [DecidableEq α] (k : ℕ) :
    CycleFiber (Option α) (k + 1) ≃ CycleFiber α k ⊕ (α × CycleFiber α (k + 1)) := by
  let e : Perm (Option α) ≃ Perm α ⊕ (α × Perm α) :=
    Perm.decomposeOption.trans optionProdEquiv
  let P : Perm α ⊕ (α × Perm α) → Prop := fun
    | .inl σ => cycleCount σ = k
    | .inr (_, σ) => cycleCount σ = k + 1
  have h (d) : cycleCount (e.symm d) = k + 1 ↔ P d := by
    cases d with
    | inl σ =>
      change cycleCount (Perm.decomposeOption.symm (none, σ)) = k + 1 ↔ cycleCount σ = k
      have hnone : Perm.decomposeOption.symm (none, σ) = σ.optionCongr :=
        Equiv.ext (Perm.decomposeOption_symm_of_none_apply σ)
      simp [hnone, cycleCount_optionCongr]
    | inr pair =>
      rcases pair with ⟨p, σ⟩
      simp [e, P, cycleCount_insert]
  let eFiber : CycleFiber (Option α) (k + 1) ≃ Subtype P :=
    e.subtypeEquiv (q := P) (fun σ => by simpa only [symm_apply_apply] using h (e σ))
  let eRight : {b : α × Perm α // P (.inr b)} ≃ α × CycleFiber α (k + 1) :=
    (Equiv.subtypeProdEquivSigmaSubtype (fun (_ : α) (σ : Perm α) => cycleCount σ = k + 1)).trans
      (Equiv.sigmaEquivProd α (CycleFiber α (k + 1)))
  exact eFiber.trans (Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _) eRight))

private theorem card_cycleFiber_succ_succ (n k : ℕ) :
    Nat.card (CycleFiber (Fin (n + 1)) (k + 1)) =
      n * Nat.card (CycleFiber (Fin n) (k + 1)) + Nat.card (CycleFiber (Fin n) k) := by
  let e := finSuccEquiv n
  let ec : CycleFiber (Fin (n + 1)) (k + 1) ≃ CycleFiber (Option (Fin n)) (k + 1) :=
    e.permCongr.subtypeEquiv (fun σ => by rw [cycleCount_congr])
  rw [Nat.card_congr (ec.trans (cycleFiberOptionEquiv k)), Nat.card_sum, Nat.card_prod,
    add_comm]
  simp [Nat.card_eq_fintype_card]

private theorem cycleCount_fin_zero (σ : Perm (Fin 0)) : cycleCount σ = 0 := by
  letI : IsEmpty (Cycles σ) := ⟨fun q => Quotient.inductionOn q Fin.elim0⟩
  exact (Finite.card_eq_zero_iff).mpr inferInstance

private theorem card_cycleFiber_eq_stirlingFirst (n V : ℕ) :
    Nat.card (CycleFiber (Fin n) V) = Nat.stirlingFirst n V := by
  induction n generalizing V with
  | zero =>
    cases V with
    | zero =>
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv cycleCount_fin_zero)]
      simp [Nat.card_eq_fintype_card]
    | succ k =>
      letI : IsEmpty (CycleFiber (Fin 0) (k + 1)) :=
        ⟨fun σ => by have := cycleCount_fin_zero σ.val; have := σ.property; omega⟩
      simp
  | succ n ih =>
    cases V with
    | zero =>
      letI : IsEmpty (CycleFiber (Fin (n + 1)) 0) :=
        ⟨fun σ => (Finite.card_pos_iff.mpr ⟨cycle σ.val 0⟩).ne' σ.property⟩
      simp
    | succ k => rw [card_cycleFiber_succ_succ, ih, ih, Nat.stirlingFirst_succ_succ]

/-- Rotations of the labeled half-edges with `V` vertex cycles. -/
noncomputable def rotationSet (n V : ℕ) : Finset (Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (fun σ => cycleCount σ = V)

@[simp] theorem mem_rotationSet {n V : ℕ} {σ : Perm (Fin n)} :
    σ ∈ rotationSet n V ↔ cycleCount σ = V := by
  classical
  simp [rotationSet]

theorem card_rotationSet_eq_stirlingFirst (n V : ℕ) :
    (rotationSet n V).card = Nat.stirlingFirst n V := by
  classical
  rw [← card_cycleFiber_eq_stirlingFirst]
  simp [rotationSet, CycleFiber, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The prescribed vertex-cycle count has the factorial bound used for signed maps. -/
theorem rotationSet_two_mul_bound (E V : ℕ) :
    (rotationSet (2 * E) V).card * V.factorial ≤ 4 ^ E * (2 * E).factorial := by
  rw [card_rotationSet_eq_stirlingFirst]
  exact stirlingFirst_two_mul_bound E V

/-- The last `h` factors in `E!` are bounded by `E ^ h` when `V+h=E`. -/
theorem factorial_ratio_le_pow {E V h : ℕ} (hEV : V + h = E) :
    E.factorial ≤ V.factorial * E ^ h := by
  calc
    E.factorial = V.factorial * (V + 1).ascFactorial h := by
      rw [← hEV, Nat.factorial_mul_ascFactorial]
    _ ≤ V.factorial * (V + h) ^ h :=
      Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add V h)
    _ = V.factorial * E ^ h := by rw [hEV]

/-- The factorial ratio in the real map count, without natural-number division.
This denominator-cleared form is valid even at `E=0`. -/
theorem factorial_map_count_bound {E V h : ℕ} (hEV : V + h = E) :
    (2 * E).factorial ≤
      4 ^ E * E.factorial * V.factorial * E ^ h := by
  have hchoose : (E + E).choose E ≤ 4 ^ E := by
    simpa only [pow_add, ← mul_pow, show (2 : ℕ) * 2 = 4 by decide] using
      Nat.choose_le_two_pow (E + E) E
  rw [two_mul, ← Nat.add_choose_mul_factorial_mul_factorial]
  calc
    _ ≤ 4 ^ E * E.factorial * (V.factorial * E ^ h) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hchoose) (factorial_ratio_le_pow hEV)
    _ = _ := by ring

/-- The cancellation step in the map count. `R` counts vertex rotations,
`P` edge matchings, `T` choices of twists and marked oriented flags, and `O`
unlabeled marked maps. The hypotheses are finite cardinal estimates; no
symmetry factor is silently inserted. -/
theorem orbit_count_transfer
    {A B C U T H R P O : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hrotation : R * C ≤ U * A)
    (hpairing : P * B ≤ A)
    (hlabeled : A * O ≤ R * P * T)
    (hfactorial : A ≤ U * B * C * H) :
    O ≤ U ^ 2 * H * T := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hA (Nat.mul_pos hB hC))
  calc
    A * (B * C) * O = (A * O) * (B * C) := by ac_rfl
    _ ≤ (R * P * T) * (B * C) := Nat.mul_le_mul_right _ hlabeled
    _ = (R * C) * (P * B) * T := by ac_rfl
    _ ≤ (U * A) * A * T := Nat.mul_le_mul_right _ (Nat.mul_le_mul hrotation hpairing)
    _ ≤ (U * A) * (U * B * C * H) * T := by gcongr
    _ = A * (B * C) * (U ^ 2 * H * T) := by ring

end GinibreProducts.Tails
