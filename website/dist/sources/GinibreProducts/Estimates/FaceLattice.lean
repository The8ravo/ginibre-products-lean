import GinibreProducts.Estimates.GraphIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Literal finite face-count fibers and their rescaling to the omitted-side
coordinates.  The omitted count is a natural subtraction justified by the
defining face inequality. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Estimates
noncomputable section

variable {Face : Type*} [Fintype Face] [DecidableEq Face]

abbrev BoundedFaceCounts (d n : Face → ℕ) := ∀ f, Fin (d f) → Fin (n f + 1)

/-- One face, with its marked side omitted. -/
def SingleFaceCounts (d n : ℕ) :=
  {m : Fin d → Fin (n + 1) // (∑ i, (m i).val) ≤ n}

instance (d n : ℕ) : Fintype (SingleFaceCounts d n) := by
  classical
  unfold SingleFaceCounts
  infer_instance

/-- The free side counts with the exact nonnegative omitted-side constraint. -/
def AdmissibleFaceCounts (d n : Face → ℕ) :=
  {m : BoundedFaceCounts d n // ∀ f, (∑ i : Fin (d f), (m f i).val) ≤ n f}

instance (d n : Face → ℕ) : Fintype (AdmissibleFaceCounts d n) := by
  classical
  unfold AdmissibleFaceCounts
  infer_instance

/-- The constrained count fiber is exactly a product of independent face
fibers; this is the finite-factorization used by the boundary bounds. -/
def admissibleFaceCountsEquivPi (d n : Face → ℕ) :
    AdmissibleFaceCounts d n ≃ ∀ f, SingleFaceCounts (d f) (n f) where
  toFun m f := ⟨m.val f, m.property f⟩
  invFun m := ⟨fun f => (m f).val, fun f => (m f).property⟩
  left_inv m := by cases m; rfl
  right_inv m := by funext f; rfl

/-- Exact factorization of any product of independent face weights. -/
theorem sum_admissibleFaceCounts_prod (d n : Face → ℕ)
    (F : ∀ f, SingleFaceCounts (d f) (n f) → ℝ) :
    (∑ m : AdmissibleFaceCounts d n,
      ∏ f, F f (admissibleFaceCountsEquivPi d n m f)) =
        ∏ f, ∑ u : SingleFaceCounts (d f) (n f), F f u := by
  classical
  calc
    _ = ∑ m : ∀ f, SingleFaceCounts (d f) (n f), ∏ f, F f (m f) :=
      (admissibleFaceCountsEquivPi d n).sum_comp (fun m => ∏ f, F f (m f))
    _ = _ := (Fintype.prod_sum F).symm

def sideCount (d n : Face → ℕ) (m : AdmissibleFaceCounts d n)
    (σ : FaceSide d) : ℕ :=
  match σ with
  | ⟨f, none⟩ => n f - ∑ i : Fin (d f), (m.val f i).val
  | ⟨f, some i⟩ => (m.val f i).val
omit [Fintype Face] [DecidableEq Face] in

theorem sum_sideCount (d n : Face → ℕ) (m : AdmissibleFaceCounts d n) (f : Face) :
    (∑ i : Option (Fin (d f)), sideCount d n m ⟨f, i⟩) = n f := by
  simp only [Fintype.sum_option, sideCount]
  exact Nat.sub_add_cancel (m.property f)

/-- The manuscript's literal side-count lattice: every side occurrence has a
nonnegative count and every face has its prescribed exact total. -/
def LiteralSideCounts (d n : Face → ℕ) :=
  {m : FaceSide d → ℕ // ∀ f, (∑ i : Option (Fin (d f)), m ⟨f, i⟩) = n f}

def sideCountFiberEquiv (d n : Face → ℕ) :
    AdmissibleFaceCounts d n ≃ LiteralSideCounts d n where
  toFun m := ⟨sideCount d n m, sum_sideCount d n m⟩
  invFun m := by
    let u : BoundedFaceCounts d n := fun f i => ⟨m.val ⟨f, some i⟩, by
      apply Nat.lt_succ_iff.mpr
      calc
        m.val ⟨f, some i⟩ ≤ ∑ j : Option (Fin (d f)), m.val ⟨f, j⟩ :=
          Finset.single_le_sum (f := fun j : Option (Fin (d f)) => m.val ⟨f, j⟩)
            (fun j _ => Nat.zero_le _) (Finset.mem_univ (some i))
        _ = n f := m.property f⟩
    refine ⟨u, fun f => ?_⟩
    have h := m.property f
    simp only [Fintype.sum_option] at h
    change (∑ i : Fin (d f), m.val ⟨f, some i⟩) ≤ n f
    omega
  left_inv m := by
    apply Subtype.ext
    funext f i
    apply Fin.ext
    rfl
  right_inv m := by
    apply Subtype.ext
    funext σ
    rcases σ with ⟨f, i⟩
    cases i with
    | some i => rfl
    | none =>
      change n f - ∑ i : Fin (d f), m.val ⟨f, some i⟩ = m.val ⟨f, none⟩
      have h := m.property f
      simp only [Fintype.sum_option] at h
      omega

instance (d n : Face → ℕ) : Fintype (LiteralSideCounts d n) :=
  Fintype.ofEquiv (AdmissibleFaceCounts d n) (sideCountFiberEquiv d n)

/-- Coordinates in the original fiber with perimeters `n f / a`. -/
def rescaledFaceCounts (d n : Face → ℕ) (a : ℝ) (m : AdmissibleFaceCounts d n) :
    FreeSide d → ℝ := fun q => (m.val q.1 q.2).val / a

/-- Coordinates in the fixed product of standard simplices. -/
def standardFaceCounts (d n : Face → ℕ) (m : AdmissibleFaceCounts d n) :
    FreeSide d → ℝ := fun q => (m.val q.1 q.2).val / (n q.1 : ℝ)
omit [Fintype Face] [DecidableEq Face] in

theorem sideLength_rescaledFaceCounts (d n : Face → ℕ) (a : ℝ)
    (m : AdmissibleFaceCounts d n) (σ : FaceSide d) :
    sideLength d (fun f => (n f : ℝ) / a) (rescaledFaceCounts d n a m) σ =
      (sideCount d n m σ : ℝ) / a := by
  rcases σ with ⟨f, i⟩
  cases i with
  | none =>
    simp only [sideLength, rescaledFaceCounts, sideCount,
      Nat.cast_sub (m.property f), Nat.cast_sum, Finset.sum_div, sub_div]
  | some i => rfl
omit [Fintype Face] [DecidableEq Face] in

theorem rescaledFaceCounts_mem_faceSimplex (d n : Face → ℕ) {a : ℝ}
    (ha : 0 < a) (m : AdmissibleFaceCounts d n) :
    rescaledFaceCounts d n a m ∈ faceSimplex d (fun f => (n f : ℝ) / a) := by
  apply (mem_faceSimplex_iff_sideLength_nonneg _ _ _).mpr
  intro σ
  rw [sideLength_rescaledFaceCounts]
  exact div_nonneg (Nat.cast_nonneg _) ha.le
omit [Fintype Face] [DecidableEq Face] in

theorem scale_standardFaceCounts (d n : Face → ℕ) (hn : ∀ f, 0 < n f)
    (a : ℝ) (m : AdmissibleFaceCounts d n) :
    scaleFaceCoordinates d (fun f => (n f : ℝ) / a) (standardFaceCounts d n m) =
      rescaledFaceCounts d n a m := by
  funext q
  change (n q.1 : ℝ) / a * ((m.val q.1 q.2).val / (n q.1 : ℝ)) =
    (m.val q.1 q.2).val / a
  have hn' : (n q.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hn q.1))
  by_cases ha : a = 0
  · simp [ha]
  · field_simp

omit [Fintype Face] [DecidableEq Face] in

theorem standardFaceCounts_mem_standardFaceSimplex (d n : Face → ℕ)
    (hn : ∀ f, 0 < n f) (m : AdmissibleFaceCounts d n) :
    standardFaceCounts d n m ∈ standardFaceSimplex d := by
  have h := rescaledFaceCounts_mem_faceSimplex d n (a := 1) (by norm_num) m
  rw [← scale_standardFaceCounts d n hn 1 m] at h
  apply (scaleFaceCoordinates_mem_iff d (fun f => (n f : ℝ) / 1)
    (fun f => by simpa using (Nat.cast_pos.mpr (hn f) : (0 : ℝ) < n f)) _).mp h

end
end GinibreProducts.Estimates
