import GinibreProducts.Ribbon.BoundaryCornerSeries
import GinibreProducts.Series.GradedFiniteProducts
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Actual rooted block data and its corner contours

The root is fixed at zero. Lower colors, every upper choice, every local
corner occurrence are retained.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations

/-- The upper turn of a genuine block is above both lower endpoints. -/
abbrev LiteralBlockUpper (K : ℕ) (i k : Fin K) :=
  {j : Fin (K + 1) // i.val < j.val ∧ k.val < j.val}

end GinibreProducts.Decorations

namespace GinibreProducts.Ribbon.CycleBlockContourCounting
noncomputable section
attribute [local instance] Classical.propDecidable

open CornerFactors Series.GradedFiniteProducts

/-- A literal rooted cyclic block word with all upper choices retained. -/
structure RootedBlockData (K r : ℕ) where
  lower : Fin r → Fin K
  upper : (t : Fin r) →
    Decorations.LiteralBlockUpper K (lower t) (lower (finRotate r t))

/-- The code consists exactly of its lower function and dependent upper function. -/
def rootedBlockDataEquivSigma (K r : ℕ) :
    RootedBlockData K r ≃
      Sigma fun lower : Fin r → Fin K => (t : Fin r) →
        Decorations.LiteralBlockUpper K (lower t) (lower (finRotate r t)) where
  toFun B := ⟨B.lower, B.upper⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv B := by cases B; rfl
  right_inv p := by cases p; rfl

noncomputable instance rootedBlockDataFintype (K r : ℕ) :
    Fintype (RootedBlockData K r) :=
  Fintype.ofEquiv
    (Sigma fun lower : Fin r → Fin K => (t : Fin r) →
      Decorations.LiteralBlockUpper K (lower t) (lower (finRotate r t)))
    (rootedBlockDataEquivSigma K r).symm

variable {K r : ℕ}

/-- One lower turn and the following literal block interior. -/
def localCorners (B : RootedBlockData K r) (t : Fin r) : List Corner :=
  ⟨(B.lower t).val, .lower⟩ ::
    blockCorners (B.lower t).val (B.upper t).val.val
      (B.lower (finRotate r t)).val

/-- The ordered concatenation retains all occurrences, including repeats. -/
def corners (B : RootedBlockData K r) : List Corner :=
  (List.ofFn (localCorners B)).flatten

/-- A corner is indexed by its block position and its position in that block. -/
abbrev CornerOccurrence (B : RootedBlockData K r) :=
  Sigma fun t : Fin r => Fin (localCorners B t).length

noncomputable instance cornerOccurrenceFintype (B : RootedBlockData K r) :
    Fintype (CornerOccurrence B) :=
  inferInstanceAs (Fintype (Sigma fun t : Fin r => Fin (localCorners B t).length))

def corner (B : RootedBlockData K r) (q : CornerOccurrence B) : Corner :=
  (localCorners B q.1).get q.2

theorem localCorners_admissible (B : RootedBlockData K r) (t : Fin r) :
    ∀ c ∈ localCorners B t, Admissible K c := by
  intro c hc
  rcases List.mem_cons.mp hc with hc | hc
  · subst c
    exact (B.lower t).isLt
  · exact blockCorners_admissible (B.upper t).property.1 (B.upper t).property.2
      (Nat.le_of_lt_succ (B.upper t).val.isLt) c hc

theorem corner_admissible (B : RootedBlockData K r) (q : CornerOccurrence B) :
    Admissible K (corner B q) :=
  localCorners_admissible B q.1 _ (List.get_mem _ _)

end
end GinibreProducts.Ribbon.CycleBlockContourCounting
