import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Lean.Elab.Tactic.Omega

/-! Finite side counts with one residual marked corner per face. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Estimates
noncomputable section

variable {Face : Type*}

/-- The strip-side coordinates of the faces. -/
abbrev FreeSide (d : Face → ℕ) := Σ f, Fin (d f)

/-- The strip-side coordinates together with one marked corner per face. -/
abbrev FaceSide (d : Face → ℕ) := Σ f, Option (Fin (d f))

variable [Fintype Face] [DecidableEq Face]

abbrev BoundedFaceCounts (d n : Face → ℕ) := ∀ f, Fin (d f) → Fin (n f + 1)

/-- Strip-side counts on one face, before adding its residual marked count. -/
def SingleFaceCounts (d n : ℕ) :=
  {m : Fin d → Fin (n + 1) // (∑ i, (m i).val) ≤ n}

instance (d n : ℕ) : Fintype (SingleFaceCounts d n) := by
  classical
  unfold SingleFaceCounts
  infer_instance

/-- Strip-side counts whose residual marked count is nonnegative on every face. -/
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

/-- The literal lattice has a count at every side and marked corner, with
the prescribed total on each face. -/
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

end
end GinibreProducts.Estimates
