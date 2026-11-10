import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Prod
import Mathlib.SetTheory.Cardinal.NatCard
import GinibreProducts.Tails.MapCount

/-! Counting vertex permutations by their successor-orbit classes. -/

set_option autoImplicit false

namespace GinibreProducts.Tails

open Equiv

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
  have hf (x : α) : cycle τ (e x) = cycle τ (e (σ x)) := by
    simpa [τ] using cycle_step τ (e x)
  have hg (y : β) : cycle σ (e.symm y) = cycle σ (e.symm (τ y)) := by
    simpa [τ] using cycle_step σ (e.symm y)
  apply Eq.symm
  apply Nat.card_congr
  exact {
    toFun := liftCycles σ (fun x => cycle τ (e x)) hf
    invFun := liftCycles τ (fun y => cycle σ (e.symm y)) hg
    left_inv := fun q => Quotient.inductionOn q fun x => by
      change cycle σ (e.symm (e x)) = cycle σ x
      rw [e.symm_apply_apply]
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
      have he : Perm.decomposeOption.symm (none, σ) = σ.optionCongr := by
        ext x; cases x <;> simp [Perm.decomposeOption]
      rw [he, cycleCount_optionCongr]
      omega
    | inr pair =>
      obtain ⟨p, σ⟩ := pair
      exact Iff.of_eq (congrArg (· = k + 1) (cycleCount_insert p σ))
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
    have h (σ : Perm (Fin 0)) : cycleCount σ = 0 := cycleCount_fin_zero σ
    cases V with
    | zero =>
      let e : CycleFiber (Fin 0) 0 ≃ Perm (Fin 0) := Equiv.subtypeUnivEquiv h
      rw [Nat.card_congr e]
      simp [Nat.card_eq_fintype_card]
    | succ k =>
      letI : IsEmpty (CycleFiber (Fin 0) (k + 1)) :=
        ⟨fun σ => Nat.succ_ne_zero k (σ.property.symm.trans (h σ.val))⟩
      rw [(Finite.card_eq_zero_iff).mpr (inferInstanceAs (IsEmpty (CycleFiber (Fin 0) (k + 1)))),
        Nat.stirlingFirst_zero_succ]
  | succ n ih =>
    cases V with
    | zero =>
      letI : IsEmpty (CycleFiber (Fin (n + 1)) 0) :=
        ⟨fun σ => by
          have h : 0 < cycleCount σ.val := Finite.card_pos_iff.mpr ⟨cycle σ.val 0⟩
          exact h.ne' σ.property⟩
      rw [(Finite.card_eq_zero_iff).mpr (inferInstanceAs (IsEmpty (CycleFiber (Fin (n + 1)) 0))),
        Nat.stirlingFirst_succ_zero]
    | succ k => rw [card_cycleFiber_succ_succ, ih (k + 1), ih k, Nat.stirlingFirst_succ_succ]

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

end GinibreProducts.Tails
