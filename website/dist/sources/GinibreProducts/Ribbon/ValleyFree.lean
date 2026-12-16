import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finite.Defs
import Lean.Elab.Tactic.Omega

/-! Finite colour words, their unit steps, and extension at the final endpoint. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.ColorChain

/-- Unit steps along the first `L` edges of a natural-valued sequence. -/
def UnitSteps (c : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ i, i < L → c (i + 1) = c i + 1 ∨ c i = c (i + 1) + 1

/-- Colours stay in the finite interval `0,...,K`. -/
def BoundedColors (c : ℕ → ℕ) (K L : ℕ) : Prop :=
  ∀ i, i ≤ L → c i ≤ K

theorem UnitSteps.prefix {c : ℕ → ℕ} {a b : ℕ}
    (h : UnitSteps c b) (hab : a ≤ b) : UnitSteps c a := by
  intro i hi
  exact h i (by omega)

theorem BoundedColors.prefix {c : ℕ → ℕ} {K a b : ℕ}
    (h : BoundedColors c K b) (hab : a ≤ b) : BoundedColors c K a := by
  intro i hi
  exact h i (by omega)

theorem UnitSteps.segment {c : ℕ → ℕ} {L a b : ℕ}
    (h : UnitSteps c L) (hab : a + b ≤ L) :
    UnitSteps (fun i => c (a + i)) b := by
  intro i hi
  simpa only [Nat.add_assoc] using h (a + i) (by omega)

theorem BoundedColors.segment {c : ℕ → ℕ} {K L a b : ℕ}
    (h : BoundedColors c K L) (hab : a + b ≤ L) :
    BoundedColors (fun i => c (a + i)) K b := by
  intro i hi
  exact h (a + i) (by omega)

/-- The actual finite word of colours, including its two endpoints. -/
abbrev Word (K L : ℕ) := Fin (L + 1) → Fin (K + 1)

/-- Extend a finite word constantly after its final endpoint.  Only values at
indices at most `L` occur in the chain conditions. -/
def Word.extend {K L : ℕ} (w : Word K L) (i : ℕ) : ℕ :=
  (w ⟨min i L, by omega⟩).val

@[simp] theorem Word.extend_fin {K L : ℕ} (w : Word K L)
    (i : Fin (L + 1)) : w.extend i.val = (w i).val := by
  have hi : i.val ≤ L := Nat.le_of_lt_succ i.isLt
  simp only [Word.extend, Nat.min_eq_left hi]

@[simp] theorem Word.extend_zero {K L : ℕ} (w : Word K L) :
    w.extend 0 = (w 0).val := by
  simpa using w.extend_fin (0 : Fin (L + 1))

@[simp] theorem Word.extend_last {K L : ℕ} (w : Word K L) :
    w.extend L = (w (Fin.last L)).val := by
  simpa using w.extend_fin (Fin.last L)

theorem Word.extend_bounded {K L : ℕ} (w : Word K L) :
    BoundedColors w.extend K L := by
  intro i _
  have h := (w ⟨min i L, by omega⟩).isLt
  exact Nat.le_of_lt_succ h

end GinibreProducts.Ribbon.ColorChain

namespace GinibreProducts.Ribbon.OpenChainBlocks

/-- A finite colour word with a unit step across every edge. -/
def UnitWords (K L : ℕ) := {w : ColorChain.Word K L // ColorChain.UnitSteps w.extend L}

end GinibreProducts.Ribbon.OpenChainBlocks
