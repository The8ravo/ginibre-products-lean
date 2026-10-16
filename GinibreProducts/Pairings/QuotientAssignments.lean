import GinibreProducts.Pairings.IndicatorCard
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Quotient assignments

An assignment satisfying an equivalence relation is precisely a function on
its quotient. Thus each quotient class has one freely chosen value. This is
the finite counting step used after the Gaussian Kronecker constraints have
been identified; no random-matrix or diagram identity is assumed here.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Pairings

noncomputable section
attribute [local instance] Classical.propDecidable

/-- An assignment is constant on every equivalence class. -/
def Respects {Vertex A : Type*} (r : Setoid Vertex) (f : Vertex → A) : Prop :=
  ∀ u v, r.r u v → f u = f v

/-- Assignments satisfying all identifications imposed by `r`. -/
def ConstrainedAssignment {Vertex : Type*} (r : Setoid Vertex) (A : Type*) :=
  {f : Vertex → A // Respects r f}

/-- Descent and pullback identify compatible assignments with quotient maps. -/
def constrainedAssignmentEquiv {Vertex : Type*} (r : Setoid Vertex) (A : Type*) :
    ConstrainedAssignment r A ≃ (Quotient r → A) where
  toFun f := Quotient.lift f.val (fun u v h => f.property u v h)
  invFun g := ⟨fun v => g (Quotient.mk r v),
    fun u v h => congrArg g (Quotient.sound h)⟩
  left_inv f := by
    apply Subtype.ext
    rfl
  right_inv g := by
    funext q
    exact Quotient.inductionOn q (fun _ => rfl)

@[simp] theorem constrainedAssignmentEquiv_apply_mk {Vertex A : Type*}
    (r : Setoid Vertex) (f : ConstrainedAssignment r A) (v : Vertex) :
    constrainedAssignmentEquiv r A f (Quotient.mk r v) = f.val v := rfl

@[simp] theorem constrainedAssignmentEquiv_symm_apply {Vertex A : Type*}
    (r : Setoid Vertex) (g : Quotient r → A) (v : Vertex) :
    ((constrainedAssignmentEquiv r A).symm g).val v = g (Quotient.mk r v) := rfl

noncomputable instance constrainedAssignmentFintype {Vertex A : Type*}
    [Fintype Vertex] [Fintype A] (r : Setoid Vertex) :
    Fintype (ConstrainedAssignment r A) := by
  classical
  unfold ConstrainedAssignment
  infer_instance

/-- Each quotient class can receive any one of the available values. -/
theorem card_constrainedAssignment {Vertex A : Type*}
    [Fintype Vertex] [Fintype A] (r : Setoid Vertex) [Fintype (Quotient r)] :
    Fintype.card (ConstrainedAssignment r A) =
      Fintype.card A ^ Fintype.card (Quotient r) := by
  classical
  calc
    _ = Fintype.card (Quotient r → A) :=
      Fintype.card_congr (constrainedAssignmentEquiv r A)
    _ = _ := by simp [Fintype.card_pi]

/-- The same count without choosing a finite enumeration of the quotient. -/
theorem natCard_constrainedAssignment {Vertex A : Type*}
    [Finite Vertex] (r : Setoid Vertex) :
    Nat.card (ConstrainedAssignment r A) =
      Nat.card A ^ Nat.card (Quotient r) := by
  rw [Nat.card_congr (constrainedAssignmentEquiv r A), Nat.card_fun]

/-- The row-index assignment count for matrices of dimension `N`. -/
theorem card_constrainedAssignment_fin {Vertex : Type*}
    [Fintype Vertex] (r : Setoid Vertex) [Fintype (Quotient r)] (N : ℕ) :
    Fintype.card (ConstrainedAssignment r (Fin N)) =
      N ^ Fintype.card (Quotient r) := by
  simpa only [Fintype.card_fin] using
    (card_constrainedAssignment (A := Fin N) r)

/-- Natural-valued indicator of all assignment constraints. -/
noncomputable def constraintIndicatorNat {Vertex A : Type*}
    (r : Setoid Vertex) (f : Vertex → A) : ℕ := by
  classical
  exact if Respects r f then 1 else 0

/-- Real-valued indicator of all assignment constraints. -/
noncomputable def constraintIndicatorReal {Vertex A : Type*}
    (r : Setoid Vertex) (f : Vertex → A) : ℝ := by
  classical
  exact if Respects r f then 1 else 0

/-- Summing the indicator over all assignments gives the quotient count. -/
theorem sum_constraint_indicator_nat {Vertex A : Type*}
    [Fintype Vertex] [Fintype A] (r : Setoid Vertex) [Fintype (Quotient r)] :
    (∑ f : Vertex → A, constraintIndicatorNat r f) =
      Fintype.card A ^ Fintype.card (Quotient r) := by
  classical
  calc
    _ = Fintype.card (ConstrainedAssignment r A) := by
      unfold constraintIndicatorNat ConstrainedAssignment
      exact sum_indicator_nat_eq_card (Vertex → A) (Respects r)
    _ = _ := card_constrainedAssignment r

/-- The same sum with real-valued indicators. -/
theorem sum_constraint_indicator_real {Vertex A : Type*}
    [Fintype Vertex] [Fintype A] (r : Setoid Vertex) [Fintype (Quotient r)] :
    (∑ f : Vertex → A, constraintIndicatorReal r f) =
      (Fintype.card A : ℝ) ^ Fintype.card (Quotient r) := by
  classical
  calc
    _ = (Fintype.card (ConstrainedAssignment r A) : ℝ) := by
      unfold constraintIndicatorReal ConstrainedAssignment
      exact sum_indicator_real_eq_card (Vertex → A) (Respects r)
    _ = _ := by rw [card_constrainedAssignment]; simp only [Nat.cast_pow]

/-- Natural indicator count for matrix indices, including `N = 0`. -/
theorem sum_constraint_indicator_nat_fin {Vertex : Type*}
    [Fintype Vertex] (r : Setoid Vertex) [Fintype (Quotient r)] (N : ℕ) :
    (∑ f : Vertex → Fin N, constraintIndicatorNat r f) =
      N ^ Fintype.card (Quotient r) := by
  simpa only [Fintype.card_fin] using
    (sum_constraint_indicator_nat (A := Fin N) r)

/-- Real indicator count for matrix indices, including `N = 0`. -/
theorem sum_constraint_indicator_real_fin {Vertex : Type*}
    [Fintype Vertex] (r : Setoid Vertex) [Fintype (Quotient r)] (N : ℕ) :
    (∑ f : Vertex → Fin N, constraintIndicatorReal r f) =
      (N : ℝ) ^ Fintype.card (Quotient r) := by
  simpa only [Fintype.card_fin] using
    (sum_constraint_indicator_real (A := Fin N) r)

end
end GinibreProducts.Pairings

