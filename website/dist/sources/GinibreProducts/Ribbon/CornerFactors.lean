import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Range
import Lean.Elab.Tactic.Omega

/-!
# Corner factors

The corner table assigns one tree-series factor per side, with independent
variables on the two sides of an edge.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CornerFactors

inductive Passage where
  | monotone
  | lower
  | upper
  deriving DecidableEq

structure Corner where
  color : ℕ
  passage : Passage
  deriving DecidableEq

/-- The ranges in the three rows of the manuscript's corner table. -/
def Admissible (K : ℕ) (c : Corner) : Prop :=
  match c.passage with
  | .monotone => 0 < c.color ∧ c.color < K
  | .lower => c.color < K
  | .upper => 0 < c.color ∧ c.color ≤ K

/-- Number of independent tree slots exposed by this corner. -/
def exposed (K : ℕ) (c : Corner) : ℕ :=
  match c.passage with
  | .monotone => 1
  | .lower => c.color + 1
  | .upper => K - c.color + 1

def upperIndicator (c : Corner) : ℕ :=
  match c.passage with
  | .upper => 1
  | _ => 0

section Factors

variable {R : Type*} [CommMonoid R]

/-- One side of the corner table: `z` counts the explicit upper-path mark
and `f` is the independently chosen attached-tree series at this side. -/
def sideFactor (K : ℕ) (z f : R) (c : Corner) : R :=
  z ^ upperIndicator c * f ^ exposed K c

def pairFactor (K : ℕ) (u v f g : R) (c : Corner) : R :=
  (u * v) ^ upperIndicator c * (f * g) ^ exposed K c

@[simp] theorem sideFactor_monotone (K i : ℕ) (z f : R) :
    sideFactor K z f ⟨i, .monotone⟩ = f := by
  simp [sideFactor, upperIndicator, exposed]

@[simp] theorem sideFactor_lower (K i : ℕ) (z f : R) :
    sideFactor K z f ⟨i, .lower⟩ = f ^ (i + 1) := by
  simp [sideFactor, upperIndicator, exposed]

@[simp] theorem sideFactor_upper (K i : ℕ) (z f : R) :
    sideFactor K z f ⟨i, .upper⟩ = z * f ^ (K - i + 1) := by
  simp [sideFactor, upperIndicator, exposed]

theorem pairFactor_eq_two_sides (K : ℕ) (u v f g : R) (c : Corner) :
    pairFactor K u v f g c = sideFactor K u f c * sideFactor K v g c := by
  simp only [pairFactor, sideFactor, mul_pow]
  exact mul_mul_mul_comm _ _ _ _

end Factors

end GinibreProducts.Ribbon.CornerFactors
