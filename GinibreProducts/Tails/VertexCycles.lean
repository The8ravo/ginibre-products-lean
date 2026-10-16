import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.Prod
import Mathlib.SetTheory.Cardinal.NatCard
import GinibreProducts.Tails.MapCount

/-!
# Cycles in finite permutation descriptions

The successor relation of a permutation generates exactly its cyclic orbits.
This is the semantic basis for counting vertices from the cycles of a
permutation of the labeled half-edges.
-/

set_option autoImplicit false

namespace GinibreProducts.Tails

/-- The directed successor edges of a permutation. -/
def successorRelation {α : Type*} (σ : Equiv.Perm α) (x y : α) : Prop := σ x = y

/-- The equivalence closure of successor edges is the usual same-cycle relation. -/
theorem eqvGen_successor_iff_sameCycle {α : Type*} [Finite α]
    (σ : Equiv.Perm α) (x y : α) :
    Relation.EqvGen (successorRelation σ) x y ↔ σ.SameCycle x y := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
        subst b
        exact ⟨1, by simp⟩
    | refl a => exact Equiv.Perm.SameCycle.refl σ a
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    have hpow : ∀ (k : ℕ) (a : α),
        Relation.EqvGen (successorRelation σ) a ((σ ^ k) a) := by
      intro k
      induction k with
      | zero =>
          intro a
          simpa using (Relation.EqvGen.refl a :
            Relation.EqvGen (successorRelation σ) a a)
      | succ k ih =>
          intro a
          rw [pow_succ']
          exact Relation.EqvGen.trans _ _ _ (ih a)
            (Relation.EqvGen.rel _ _ rfl)
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← hk]
    exact hpow k x

/-- The actual vertices of a permutation successor system. -/
def successorSetoid {α : Type*} (σ : Equiv.Perm α) : Setoid α :=
  Relation.EqvGen.setoid (successorRelation σ)

abbrev CycleClasses {α : Type*} (σ : Equiv.Perm α) :=
  Quotient (successorSetoid σ)

/-- The successor-orbit classes agree with mathlib's permutation cycles,
including the fixed points. -/
noncomputable def cycleClassesSameCycleEquiv {α : Type*} [Finite α]
    (σ : Equiv.Perm α) :
    CycleClasses σ ≃ Quotient (Equiv.Perm.SameCycle.setoid σ) where
  toFun := Quotient.lift
    (fun x => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x)
    (fun x y h => Quotient.sound ((eqvGen_successor_iff_sameCycle σ x y).mp h))
  invFun := Quotient.lift
    (fun x => Quotient.mk (successorSetoid σ) x)
    (fun x y h => Quotient.sound ((eqvGen_successor_iff_sameCycle σ x y).mpr h))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => rfl
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => rfl

theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hstep : ∀ x y, r x y → Relation.EqvGen s (f x) (f y))
    {x y : α} (h : Relation.EqvGen r x y) :
    Relation.EqvGen s (f x) (f y) := by
  induction h with
  | rel a b hab => exact hstep a b hab
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Insert a new point into the cycle containing `p`. -/
def insertIntoCycle {α : Type*} [DecidableEq α] (p : α)
    (σ : Equiv.Perm α) : Equiv.Perm (Option α) :=
  Equiv.swap none (some p) * σ.optionCongr

@[simp] theorem insertIntoCycle_none {α : Type*} [DecidableEq α]
    (p : α) (σ : Equiv.Perm α) :
    insertIntoCycle p σ none = some p := by
  simp [insertIntoCycle]

theorem insertIntoCycle_some {α : Type*} [DecidableEq α]
    (p : α) (σ : Equiv.Perm α) (a : α) :
    insertIntoCycle p σ (some a) =
      if σ a = p then none else some (σ a) := by
  simp [insertIntoCycle, Equiv.swap_apply_def]

def collapseInserted {α : Type*} (p : α) : Option α → α
  | none => p
  | some a => a

@[simp] theorem collapseInserted_none {α : Type*} (p : α) :
    collapseInserted p (none : Option α) = p := rfl

@[simp] theorem collapseInserted_some {α : Type*} (p a : α) :
    collapseInserted p (some a) = a := rfl

/-- Collapsing the inserted point maps each new successor edge into an old
cycle, including the edge from the new point to `p`. -/
theorem insertIntoCycle_edge_collapse {α : Type*} [DecidableEq α]
    (p : α) (σ : Equiv.Perm α) (x : Option α) :
    Relation.EqvGen (successorRelation σ)
      (collapseInserted p x)
      (collapseInserted p (insertIntoCycle p σ x)) := by
  cases x with
  | none =>
      simpa using (Relation.EqvGen.refl p :
        Relation.EqvGen (successorRelation σ) p p)
  | some a =>
      have h : collapseInserted p (insertIntoCycle p σ (some a)) = σ a := by
        rw [insertIntoCycle_some]
        split_ifs with hp
        · simpa [hp, collapseInserted]
        · rfl
      rw [h]
      exact Relation.EqvGen.rel _ _ rfl

theorem insertIntoCycle_edge_lift {α : Type*} [DecidableEq α]
    (p : α) (σ : Equiv.Perm α) (a : α) :
    Relation.EqvGen (successorRelation (insertIntoCycle p σ))
      (some a) (some (σ a)) := by
  by_cases hp : σ a = p
  · have hfirst : Relation.EqvGen (successorRelation (insertIntoCycle p σ))
        (some a) none := Relation.EqvGen.rel _ _ (by
          simp [successorRelation, insertIntoCycle_some, hp])
    have hsecond : Relation.EqvGen (successorRelation (insertIntoCycle p σ))
        none (some p) := Relation.EqvGen.rel _ _ (by
          simp [successorRelation])
    simpa [hp] using hfirst.trans _ _ _ hsecond
  · exact Relation.EqvGen.rel _ _ (by
      simp [successorRelation, insertIntoCycle_some, hp])

theorem insertIntoCycle_sameClass_lift {α : Type*} [DecidableEq α]
    (p : α) (σ : Equiv.Perm α) {a b : α}
    (h : Relation.EqvGen (successorRelation σ) a b) :
    Relation.EqvGen (successorRelation (insertIntoCycle p σ))
      (some a) (some b) :=
  eqvGen_map (some : α → Option α)
    (fun a b hab => by
      subst b
      exact insertIntoCycle_edge_lift p σ a) h

theorem insertIntoCycle_sameClass_collapse {α : Type*} [DecidableEq α]
    (p : α) (σ : Equiv.Perm α) {x y : Option α}
    (h : Relation.EqvGen (successorRelation (insertIntoCycle p σ)) x y) :
    Relation.EqvGen (successorRelation σ)
      (collapseInserted p x) (collapseInserted p y) :=
  eqvGen_map (collapseInserted p)
    (fun x y hxy => by
      subst y
      exact insertIntoCycle_edge_collapse p σ x) h

/-- Inserting a point in an existing cycle preserves the number of actual
successor-orbit classes. -/
noncomputable def insertIntoCycle_classesEquiv {α : Type*} [DecidableEq α]
    (p : α) (σ : Equiv.Perm α) :
    CycleClasses (insertIntoCycle p σ) ≃ CycleClasses σ where
  toFun := Quotient.lift
    (fun x => Quotient.mk (successorSetoid σ) (collapseInserted p x))
    (fun x y h => Quotient.sound (insertIntoCycle_sameClass_collapse p σ h))
  invFun := Quotient.lift
    (fun a => Quotient.mk (successorSetoid (insertIntoCycle p σ)) (some a))
    (fun a b h => Quotient.sound (insertIntoCycle_sameClass_lift p σ h))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
        cases x with
        | none =>
            apply Quotient.sound
            exact Relation.EqvGen.symm _ _
              (Relation.EqvGen.rel _ _ (by simp [successorRelation]))
        | some a => rfl
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ a => rfl

/-- A successor edge among the old points remains a successor edge when a
new isolated point is added. -/
theorem optionCongr_sameClass_lift {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) {a b : α}
    (h : Relation.EqvGen (successorRelation σ) a b) :
    Relation.EqvGen (successorRelation σ.optionCongr)
      (some a) (some b) :=
  eqvGen_map (some : α → Option α)
    (fun a b hab => by
      subst b
      exact Relation.EqvGen.rel _ _ (by simp [successorRelation])) h

/-- Give every cycle class of `σ.optionCongr` either the new singleton label
or an old cycle-class label. -/
noncomputable def optionOrbitLabel {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) : Option α → Option (CycleClasses σ)
  | none => none
  | some a => some (Quotient.mk (successorSetoid σ) a)

theorem optionOrbitLabel_eq_of_step {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) {x y : Option α}
    (h : successorRelation σ.optionCongr x y) :
    optionOrbitLabel σ x = optionOrbitLabel σ y := by
  subst y
  cases x with
  | none => rfl
  | some a =>
      change some (Quotient.mk (successorSetoid σ) a) =
        some (Quotient.mk (successorSetoid σ) (σ a))
      exact congrArg some (Quotient.sound (Relation.EqvGen.rel _ _ rfl))

theorem optionOrbitLabel_eq_of_sameClass {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) {x y : Option α}
    (h : Relation.EqvGen (successorRelation σ.optionCongr) x y) :
    optionOrbitLabel σ x = optionOrbitLabel σ y := by
  induction h with
  | rel x y h => exact optionOrbitLabel_eq_of_step σ h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Adding an isolated point adds exactly one singleton cycle class. -/
noncomputable def optionCongr_classesEquiv {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) :
    CycleClasses σ.optionCongr ≃ Option (CycleClasses σ) where
  toFun := Quotient.lift (optionOrbitLabel σ)
    (fun x y h => optionOrbitLabel_eq_of_sameClass σ h)
  invFun := fun
    | none => Quotient.mk (successorSetoid σ.optionCongr) none
    | some q => Quotient.liftOn q
        (fun a => Quotient.mk (successorSetoid σ.optionCongr) (some a))
        (fun a b h => Quotient.sound (optionCongr_sameClass_lift σ h))
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => cases x <;> rfl
  right_inv := by
    intro q
    cases q with
    | none => rfl
    | some q =>
        induction q using Quotient.inductionOn with
        | _ a => rfl

/-- Relabeling the points of a permutation relabels its cycle classes. -/
noncomputable def cycleClassesCongr {α β : Type*}
    (e : α ≃ β) (σ : Equiv.Perm α) :
    CycleClasses σ ≃ CycleClasses (e.permCongr σ) where
  toFun := Quotient.lift
    (fun x => Quotient.mk (successorSetoid (e.permCongr σ)) (e x))
    (fun x y h => Quotient.sound <|
      eqvGen_map e (fun a b hab => by
        subst b
        exact Relation.EqvGen.rel _ _ (by simp [successorRelation])) h)
  invFun := Quotient.lift
    (fun y => Quotient.mk (successorSetoid σ) (e.symm y))
    (fun x y h => Quotient.sound <|
      eqvGen_map e.symm (fun a b hab => by
        subst b
        exact Relation.EqvGen.rel _ _ (by simp [successorRelation])) h)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => simp
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => simp

/-- Number of actual cycles, including singleton fixed-point cycles. -/
noncomputable def cycleCount {α : Type*} [Finite α]
    (σ : Equiv.Perm α) : ℕ := Nat.card (CycleClasses σ)

theorem cycleCount_insertIntoCycle {α : Type*} [Finite α] [DecidableEq α]
    (p : α) (σ : Equiv.Perm α) :
    cycleCount (insertIntoCycle p σ) = cycleCount σ :=
  Nat.card_congr (insertIntoCycle_classesEquiv p σ)

theorem cycleCount_optionCongr {α : Type*} [Finite α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    cycleCount σ.optionCongr = cycleCount σ + 1 := by
  classical
  letI : Fintype (CycleClasses σ) := Fintype.ofFinite _
  calc
    cycleCount σ.optionCongr = Nat.card (Option (CycleClasses σ)) :=
      Nat.card_congr (optionCongr_classesEquiv σ)
    _ = cycleCount σ + 1 := by
      simp [cycleCount, Nat.card_eq_fintype_card, Fintype.card_option]

theorem cycleCount_congr {α β : Type*} [Finite α] [Finite β]
    (e : α ≃ β) (σ : Equiv.Perm α) :
    cycleCount (e.permCongr σ) = cycleCount σ :=
  (Nat.card_congr (cycleClassesCongr e σ)).symm

/-- The finite fiber of actual permutations having exactly `V` successor
orbits, counting fixed points as singleton cycles. -/
noncomputable def rotationSet (n V : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (fun σ => cycleCount σ = V)

@[simp] theorem mem_rotationSet {n V : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ rotationSet n V ↔ cycleCount σ = V := by
  classical
  simp [rotationSet]

abbrev RotationFiber (n V : ℕ) :=
  {σ : Equiv.Perm (Fin n) // cycleCount σ = V}

theorem card_rotationSet (n V : ℕ) :
    (rotationSet n V).card = Nat.card (RotationFiber n V) := by
  classical
  simp [rotationSet, RotationFiber, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

abbrev CycleFiber (α : Type*) [Finite α] (V : ℕ) :=
  {σ : Equiv.Perm α // cycleCount σ = V}

@[simp] theorem decomposeOption_symm_none {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) :
    Equiv.Perm.decomposeOption.symm (none, σ) = σ.optionCongr := by
  ext x
  cases x <;> simp [Equiv.Perm.decomposeOption]

@[simp] theorem decomposeOption_symm_some {α : Type*} [DecidableEq α]
    (a : α) (σ : Equiv.Perm α) :
    Equiv.Perm.decomposeOption.symm (some a, σ) = insertIntoCycle a σ := rfl

private noncomputable def cycleFiberOptionDecompose {α : Type*}
    [Finite α] [DecidableEq α] (k : ℕ) :
    CycleFiber (Option α) (k + 1) ≃
      {d : Option α × Equiv.Perm α //
        cycleCount (Equiv.Perm.decomposeOption.symm d) = k + 1} :=
  Equiv.Perm.decomposeOption.subtypeEquiv (by intro σ; simp)

private noncomputable def cycleFiberOptionSplit {α : Type*}
    [Finite α] [DecidableEq α] (k : ℕ) :
    {d : Option α × Equiv.Perm α //
      cycleCount (Equiv.Perm.decomposeOption.symm d) = k + 1} ≃
    {d : Equiv.Perm α ⊕ (α × Equiv.Perm α) //
      match d with
      | .inl σ => cycleCount σ = k
      | .inr (_, σ) => cycleCount σ = k + 1} := by
  apply (optionProdEquiv).subtypeEquiv
  rintro ⟨o, σ⟩
  cases o with
  | none =>
      change cycleCount (Equiv.Perm.decomposeOption.symm (none, σ)) = k + 1 ↔
        cycleCount σ = k
      rw [decomposeOption_symm_none, cycleCount_optionCongr]
      omega
  | some a =>
      change cycleCount (Equiv.Perm.decomposeOption.symm (some a, σ)) = k + 1 ↔
        cycleCount σ = k + 1
      rw [decomposeOption_symm_some, cycleCount_insertIntoCycle]

private def cycleFiberRightEquiv {α : Type*} [Finite α] (k : ℕ) :
    {d : α × Equiv.Perm α // cycleCount d.2 = k + 1} ≃
      α × CycleFiber α (k + 1) where
  toFun d := ⟨d.1.1, ⟨d.1.2, d.property⟩⟩
  invFun d := ⟨⟨d.1, d.2.1⟩, d.2.property⟩
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨_, ⟨_, _⟩⟩; rfl

/-- The insertion/deletion bijection for permutations by their actual cycles. -/
noncomputable def cycleFiberOptionEquiv {α : Type*}
    [Finite α] [DecidableEq α] (k : ℕ) :
    CycleFiber (Option α) (k + 1) ≃
      CycleFiber α k ⊕ (α × CycleFiber α (k + 1)) :=
  (cycleFiberOptionDecompose k).trans <|
    (cycleFiberOptionSplit k).trans <|
      (Equiv.subtypeSum).trans <|
        Equiv.sumCongr (Equiv.refl _) (cycleFiberRightEquiv k)

theorem card_cycleFiber_option {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) :
    Nat.card (CycleFiber (Option α) (k + 1)) =
      Nat.card (CycleFiber α k) +
        Nat.card α * Nat.card (CycleFiber α (k + 1)) := by
  calc
    Nat.card (CycleFiber (Option α) (k + 1)) =
        Nat.card (CycleFiber α k ⊕ (α × CycleFiber α (k + 1))) :=
      Nat.card_congr (cycleFiberOptionEquiv k)
    _ = Nat.card (CycleFiber α k) +
        Nat.card α * Nat.card (CycleFiber α (k + 1)) := by
      rw [Nat.card_sum, Nat.card_prod]

noncomputable def cycleFiberCongr {α β : Type*} [Finite α] [Finite β]
    (e : α ≃ β) (k : ℕ) :
    CycleFiber α k ≃ CycleFiber β k :=
  e.permCongr.subtypeEquiv (by
    intro σ
    simp only [cycleCount_congr e σ])

/-- Actual permutation-cycle fibers satisfy the unsigned Stirling recurrence. -/
theorem card_rotationFiber_succ_succ (n k : ℕ) :
    Nat.card (RotationFiber (n + 1) (k + 1)) =
      n * Nat.card (RotationFiber n (k + 1)) +
        Nat.card (RotationFiber n k) := by
  calc
    Nat.card (RotationFiber (n + 1) (k + 1)) =
        Nat.card (CycleFiber (Option (Fin n)) (k + 1)) :=
      Nat.card_congr (cycleFiberCongr (finSuccEquiv n) (k + 1))
    _ = Nat.card (CycleFiber (Fin n) k) +
        Nat.card (Fin n) * Nat.card (CycleFiber (Fin n) (k + 1)) :=
      card_cycleFiber_option k
    _ = n * Nat.card (RotationFiber n (k + 1)) +
        Nat.card (RotationFiber n k) := by
      simp [Nat.card_eq_fintype_card, Fintype.card_fin, add_comm]

theorem cycleCount_fin_zero (σ : Equiv.Perm (Fin 0)) :
    cycleCount σ = 0 := by
  letI : IsEmpty (CycleClasses σ) :=
    ⟨fun q => Quotient.inductionOn q (fun x : Fin 0 => Fin.elim0 x)⟩
  exact (Finite.card_eq_zero_iff).mpr inferInstance

theorem cycleCount_pos {α : Type*} [Finite α] [Nonempty α]
    (σ : Equiv.Perm α) : 0 < cycleCount σ := by
  apply Finite.card_pos_iff.mpr
  exact ⟨Quotient.mk (successorSetoid σ) (Classical.choice inferInstance)⟩

theorem card_rotationFiber_succ_zero (n : ℕ) :
    Nat.card (RotationFiber (n + 1) 0) = 0 := by
  letI : IsEmpty (RotationFiber (n + 1) 0) :=
    ⟨fun x => (Nat.ne_of_gt (cycleCount_pos x.val)) x.property⟩
  exact (Finite.card_eq_zero_iff).mpr inferInstance

theorem card_rotationFiber_zero_zero :
    Nat.card (RotationFiber 0 0) = 1 := by
  let e : RotationFiber 0 0 ≃ Equiv.Perm (Fin 0) := {
    toFun := Subtype.val
    invFun := fun σ => ⟨σ, cycleCount_fin_zero σ⟩
    left_inv := by intro x; cases x; rfl
    right_inv := by intro σ; rfl
  }
  calc
    Nat.card (RotationFiber 0 0) = Nat.card (Equiv.Perm (Fin 0)) :=
      Nat.card_congr e
    _ = 1 := by simp [Nat.card_eq_fintype_card, Fintype.card_perm]

theorem card_rotationFiber_zero_succ (k : ℕ) :
    Nat.card (RotationFiber 0 (k + 1)) = 0 := by
  letI : IsEmpty (RotationFiber 0 (k + 1)) :=
    ⟨fun x => by
      have hx := cycleCount_fin_zero x.val
      omega⟩
  exact (Finite.card_eq_zero_iff).mpr inferInstance

/-- The actual cycle-count fibers have the unsigned Stirling cardinality. -/
theorem card_rotationFiber_eq_stirlingFirst (n V : ℕ) :
    Nat.card (RotationFiber n V) = Nat.stirlingFirst n V := by
  induction n generalizing V with
  | zero =>
      cases V with
      | zero => simpa using card_rotationFiber_zero_zero
      | succ k => simpa using card_rotationFiber_zero_succ k
  | succ n ih =>
      cases V with
      | zero => simpa using card_rotationFiber_succ_zero n
      | succ k =>
          rw [card_rotationFiber_succ_succ, ih (k + 1), ih k,
            Nat.stirlingFirst_succ_succ]

theorem card_rotationSet_eq_stirlingFirst (n V : ℕ) :
    (rotationSet n V).card = Nat.stirlingFirst n V :=
  (card_rotationSet n V).trans (card_rotationFiber_eq_stirlingFirst n V)

/-- The actual vertex-permutation fiber has the factorial bound used in the
real-map tail estimate. The bound includes all cycles, so it applies in
particular when every vertex cycle has length at least three. -/
theorem rotationSet_two_mul_bound (E V : ℕ) :
    (rotationSet (2 * E) V).card * V.factorial ≤
      4 ^ E * (2 * E).factorial := by
  rw [card_rotationSet_eq_stirlingFirst]
  exact stirlingFirst_two_mul_bound E V

end GinibreProducts.Tails
