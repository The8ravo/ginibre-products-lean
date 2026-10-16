import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Range
import Lean.Elab.Tactic.Omega

/-!
# Literal corner lists and their two-side factors

The lists below keep the occurrences at different chain vertices separate.
Block interiors omit both lower endpoints.  End-chain lists omit the
retained initial vertex and include their terminal lower turn.  The factor
identities are obtained from these lists and the corner table, with two
independent side variables throughout.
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

def exposedCount (K : ℕ) (cs : List Corner) : ℕ :=
  (cs.map (exposed K)).sum

def upperCount (cs : List Corner) : ℕ :=
  (cs.map upperIndicator).sum

@[simp] theorem exposedCount_nil (K : ℕ) : exposedCount K [] = 0 := rfl
@[simp] theorem upperCount_nil : upperCount [] = 0 := rfl

@[simp] theorem exposedCount_cons (K : ℕ) (c : Corner) (cs : List Corner) :
    exposedCount K (c :: cs) = exposed K c + exposedCount K cs := rfl

@[simp] theorem upperCount_cons (c : Corner) (cs : List Corner) :
    upperCount (c :: cs) = upperIndicator c + upperCount cs := rfl

@[simp] theorem exposedCount_append (K : ℕ) (a b : List Corner) :
    exposedCount K (a ++ b) = exposedCount K a + exposedCount K b := by
  simp [exposedCount]

@[simp] theorem upperCount_append (a b : List Corner) :
    upperCount (a ++ b) = upperCount a + upperCount b := by
  simp [upperCount]

@[simp] theorem exposedCount_reverse (K : ℕ) (cs : List Corner) :
    exposedCount K cs.reverse = exposedCount K cs := by
  simp [exposedCount]

@[simp] theorem upperCount_reverse (cs : List Corner) :
    upperCount cs.reverse = upperCount cs := by
  simp [upperCount]

/-- Consecutive monotonically passed colors `a, ..., a + length - 1`. -/
def monotoneRun (a length : ℕ) : List Corner :=
  (List.range length).map (fun t => ⟨a + t, .monotone⟩)

@[simp] theorem exposedCount_monotoneRun (K a length : ℕ) :
    exposedCount K (monotoneRun a length) = length := by
  simp [monotoneRun, exposedCount, exposed, List.map_map, Function.comp_def]

@[simp] theorem upperCount_monotoneRun (a length : ℕ) :
    upperCount (monotoneRun a length) = 0 := by
  simp [monotoneRun, upperCount, upperIndicator, List.map_map, Function.comp_def]

theorem monotoneRun_admissible {K a length : ℕ} (ha : 0 < a)
    (hK : a + length ≤ K) :
    ∀ c ∈ monotoneRun a length, Admissible K c := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨t, ht, rfl⟩
  have ht' := List.mem_range.mp ht
  change 0 < a + t ∧ a + t < K
  omega

/-- Interior of `i, i+1, ..., j, ..., k+1, k`, without either lower endpoint. -/
def blockCorners (i j k : ℕ) : List Corner :=
  (monotoneRun (i + 1) (j - i - 1) ++ [⟨j, .upper⟩]) ++
    (monotoneRun (k + 1) (j - k - 1)).reverse

@[simp] theorem block_upperCount (i j k : ℕ) :
    upperCount (blockCorners i j k) = 1 := by
  simp [blockCorners, upperIndicator]

theorem block_exposedCount {K i j k : ℕ}
    (hi : i < j) (hk : k < j) (hj : j ≤ K) :
    exposedCount K (blockCorners i j k) = K + j - i - k - 1 := by
  simp only [blockCorners, exposedCount_append, exposedCount_reverse,
    exposedCount_monotoneRun, exposedCount_cons, exposedCount_nil, exposed,
    Nat.add_zero]
  omega

theorem blockCorners_admissible {K i j k : ℕ}
    (hi : i < j) (hk : k < j) (hj : j ≤ K) :
    ∀ c ∈ blockCorners i j k, Admissible K c := by
  intro c hc
  simp only [blockCorners, List.mem_append, List.mem_singleton,
    List.mem_reverse] at hc
  rcases hc with (hc | hc) | hc
  · exact monotoneRun_admissible (by omega) (by omega) c hc
  · subst c
    change 0 < j ∧ j ≤ K
    omega
  · exact monotoneRun_admissible (by omega) (by omega) c hc

/-- A decreasing end chain omits `c` and includes its terminal lower turn `i`. -/
def decreasingEndCorners (c i : ℕ) : List Corner :=
  (monotoneRun (i + 1) (c - i - 1)).reverse ++ [⟨i, .lower⟩]

@[simp] theorem decreasingEnd_upperCount (c i : ℕ) :
    upperCount (decreasingEndCorners c i) = 0 := by
  simp [decreasingEndCorners, upperIndicator]

theorem decreasingEnd_exposedCount {K c i : ℕ} (hi : i < c) :
    exposedCount K (decreasingEndCorners c i) = c := by
  simp only [decreasingEndCorners, exposedCount_append, exposedCount_reverse,
    exposedCount_monotoneRun, exposedCount_cons, exposedCount_nil, exposed,
    Nat.add_zero]
  omega

theorem decreasingEndCorners_admissible {K c i : ℕ}
    (hi : i < c) (hc : c ≤ K) :
    ∀ q ∈ decreasingEndCorners c i, Admissible K q := by
  intro q hq
  simp only [decreasingEndCorners, List.mem_append, List.mem_reverse,
    List.mem_singleton] at hq
  rcases hq with hq | hq
  · exact monotoneRun_admissible (by omega) (by omega) q hq
  · subst q
    change i < K
    omega

/-- An increasing end chain goes over the upper color `j`; it omits the
retained color `c` and includes its terminal lower turn `i`. -/
def increasingEndCorners (c j i : ℕ) : List Corner :=
  ((monotoneRun (c + 1) (j - c - 1) ++ [⟨j, .upper⟩]) ++
    (monotoneRun (i + 1) (j - i - 1)).reverse) ++ [⟨i, .lower⟩]

@[simp] theorem increasingEnd_upperCount (c j i : ℕ) :
    upperCount (increasingEndCorners c j i) = 1 := by
  simp [increasingEndCorners, upperIndicator]

theorem increasingEnd_exposedCount {K c j i : ℕ}
    (hc : c < j) (hi : i < j) (hj : j ≤ K) :
    exposedCount K (increasingEndCorners c j i) = K + j - c := by
  simp only [increasingEndCorners, exposedCount_append, exposedCount_reverse,
    exposedCount_monotoneRun, exposedCount_cons, exposedCount_nil, exposed,
    Nat.add_zero]
  omega

theorem increasingEndCorners_admissible {K c j i : ℕ}
    (hc : c < j) (hi : i < j) (hj : j ≤ K) :
    ∀ q ∈ increasingEndCorners c j i, Admissible K q := by
  intro q hq
  simp only [increasingEndCorners, List.mem_append, List.mem_reverse,
    List.mem_singleton] at hq
  rcases hq with ((hq | hq) | hq) | hq
  · exact monotoneRun_admissible (by omega) (by omega) q hq
  · subst q
    change 0 < j ∧ j ≤ K
    omega
  · exact monotoneRun_admissible (by omega) (by omega) q hq
  · subst q
    change i < K
    omega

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

/-- Product over the actual corner occurrences of one assigned chain piece. -/
def pieceFactor (K : ℕ) (u v f g : R) (cs : List Corner) : R :=
  (cs.map (pairFactor K u v f g)).prod

def sidePieceFactor (K : ℕ) (z f : R) (cs : List Corner) : R :=
  (cs.map (sideFactor K z f)).prod

theorem sidePieceFactor_eq_counts (K : ℕ) (z f : R) (cs : List Corner) :
    sidePieceFactor K z f cs = z ^ upperCount cs * f ^ exposedCount K cs := by
  induction cs with
  | nil => simp [sidePieceFactor]
  | cons c cs ih =>
      change sideFactor K z f c * sidePieceFactor K z f cs = _
      rw [ih]
      simp only [upperCount_cons, exposedCount_cons, sideFactor, pow_add]
      exact mul_mul_mul_comm _ _ _ _

theorem pieceFactor_eq_counts (K : ℕ) (u v f g : R) (cs : List Corner) :
    pieceFactor K u v f g cs =
      (u * v) ^ upperCount cs * (f * g) ^ exposedCount K cs := by
  induction cs with
  | nil => simp [pieceFactor]
  | cons c cs ih =>
      change pairFactor K u v f g c * pieceFactor K u v f g cs = _
      rw [ih]
      simp only [upperCount_cons, exposedCount_cons, pairFactor, pow_add]
      exact mul_mul_mul_comm _ _ _ _

/-- Both sides use the same corner occurrence list, with independent tree
choices and independent variables. -/
theorem pieceFactor_eq_sidePieceFactors (K : ℕ) (u v f g : R)
    (cs : List Corner) :
    pieceFactor K u v f g cs =
      sidePieceFactor K u f cs * sidePieceFactor K v g cs := by
  rw [pieceFactor_eq_counts, sidePieceFactor_eq_counts, sidePieceFactor_eq_counts]
  simp only [mul_pow]
  exact mul_mul_mul_comm _ _ _ _

/-- The block weight follows from its explicitly listed interior corners. -/
theorem block_factor {K i j k : ℕ} (hi : i < j) (hk : k < j) (hj : j ≤ K)
    (u v f g : R) :
    pieceFactor K u v f g (blockCorners i j k) =
      u * v * (f * g) ^ (K + j - i - k - 1) := by
  rw [pieceFactor_eq_counts, block_upperCount, block_exposedCount hi hk hj]
  simp only [pow_one]

theorem decreasingEnd_factor {K c i : ℕ} (hi : i < c) (u v f g : R) :
    pieceFactor K u v f g (decreasingEndCorners c i) = (f * g) ^ c := by
  rw [pieceFactor_eq_counts, decreasingEnd_upperCount,
    decreasingEnd_exposedCount hi]
  simp only [pow_zero, one_mul]

theorem increasingEnd_factor {K c j i : ℕ}
    (hc : c < j) (hi : i < j) (hj : j ≤ K) (u v f g : R) :
    pieceFactor K u v f g (increasingEndCorners c j i) =
      u * v * (f * g) ^ (K + j - c) := by
  rw [pieceFactor_eq_counts, increasingEnd_upperCount,
    increasingEnd_exposedCount hc hi hj]
  simp only [pow_one]

end Factors

end GinibreProducts.Ribbon.CornerFactors
