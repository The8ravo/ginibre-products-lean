import GinibreProducts.Ribbon.BoundaryCornerSeries
import GinibreProducts.Decorations.TerminalColorIndex
import GinibreProducts.Series.GradedFiniteBigrades
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Actual rooted block data and its corner contours

The root is fixed at zero. Lower colors, every upper choice, every local
corner occurrence, both independent side matchings, and their actual grades
are retained. The phase may depend on the entire code, occurrence, and side.
-/

set_option autoImplicit false
open scoped BigOperators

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

/-- All code-dependent monotone phases are allowed; turn rows ignore this phase. -/
abbrev PhaseFamily (K r : ℕ) :=
  (B : RootedBlockData K r) → CornerOccurrence B → Bool → ZMod (2 * K)

variable [NeZero K]

/-- Both independently chosen actual side matchings, with one total grade. -/
abbrev OneFaceAt (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n : ℕ) :=
  TotalGrade (fun p : CornerOccurrence B × Bool =>
    CornerContourAtPeaks K (phase p.1 p.2) (corner B p.1)) n

/-- The two actual side matchings retain their separate total grades. -/
abbrev TwoFaceAt (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n m : ℕ) :=
  TotalBigrade (fun q : CornerOccurrence B => fun p p' =>
    CornerContourAtPeaks K (phase q false) (corner B q) p ×
      CornerContourAtPeaks K (phase q true) (corner B q) p') n m

noncomputable instance oneFaceAtFintype (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n : ℕ) :
    Fintype (OneFaceAt B phase n) := inferInstance

noncomputable instance twoFaceAtFintype (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n m : ℕ) :
    Fintype (TwoFaceAt B phase n m) := inferInstance

/-- All rooted codes and their actual one-face decorations. -/
abbrev OneFaceRootedData (K r : ℕ) [NeZero K] (phase : PhaseFamily K r) (n : ℕ) :=
  Sigma fun B : RootedBlockData K r => OneFaceAt B (phase B) n

/-- All rooted codes and their actual decorations on two labelled faces. -/
abbrev TwoFaceRootedData (K r : ℕ) [NeZero K]
    (phase : PhaseFamily K r) (n m : ℕ) :=
  Sigma fun B : RootedBlockData K r => TwoFaceAt B (phase B) n m

noncomputable instance oneFaceRootedDataFintype (phase : PhaseFamily K r) (n : ℕ) :
    Fintype (OneFaceRootedData K r phase n) := inferInstance

noncomputable instance twoFaceRootedDataFintype (phase : PhaseFamily K r) (n m : ℕ) :
    Fintype (TwoFaceRootedData K r phase n m) := inferInstance

end
end GinibreProducts.Ribbon.CycleBlockContourCounting
