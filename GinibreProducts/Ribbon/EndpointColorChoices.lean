import GinibreProducts.Ribbon.EndpointAssignments

/-! Reindex endpoint assignments by independently chosen allowed signs at darts. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts

/-- Upward is true and downward is false, as in the edge states. -/
def edgeSignAllowed {K : ℕ} (c : Fin (K + 1)) (b : Bool) : Prop :=
  if b then c.val < K else 0 < c.val

instance {K : ℕ} (c : Fin (K + 1)) (b : Bool) : Decidable (edgeSignAllowed c b) := by
  unfold edgeSignAllowed
  split <;> infer_instance

/-- At a fixed color the direction determines the outward edge state. -/
def edgeStateAtColorEquiv {K : ℕ} (c : Fin (K + 1)) :
    {u : EdgeState K // u.sourceColor = c} ≃ {b : Bool // edgeSignAllowed c b} where
  toFun
    | ⟨(i, false), hi⟩ => by
      have h : i.val + 1 = c.val := congrArg Fin.val hi
      exact ⟨false, by change 0 < c.val; omega⟩
    | ⟨(i, true), hi⟩ => by
      have h : i.val = c.val := congrArg Fin.val hi
      exact ⟨true, by change c.val < K; rw [← h]; exact i.isLt⟩
  invFun
    | ⟨false, hb⟩ => by
      have hp : 0 < c.val := hb
      have htop := c.isLt
      refine ⟨(⟨c.val - 1, by omega⟩, false), Fin.ext ?_⟩
      change c.val - 1 + 1 = c.val
      omega
    | ⟨true, hb⟩ =>
      ⟨(⟨c.val, hb⟩, true), Fin.ext rfl⟩
  left_inv := by
    rintro ⟨⟨i, b⟩, hi⟩
    apply Subtype.ext
    cases b
    · have h : i.val + 1 = c.val := congrArg Fin.val hi
      exact Prod.ext (Fin.ext (show c.val - 1 = i.val by omega)) rfl
    · have h : i.val = c.val := congrArg Fin.val hi
      exact Prod.ext (Fin.ext h.symm) rfl
  right_inv := by
    rintro ⟨b, hb⟩
    cases b <;> rfl

@[simp] theorem edgeStateAtColorEquiv_val {K : ℕ} (c : Fin (K + 1))
    (u : {u : EdgeState K // u.sourceColor = c}) :
    (edgeStateAtColorEquiv c u).val = u.val.2 := by
  rcases u with ⟨⟨i, b⟩, hi⟩
  cases b <;> rfl

/-- Extend a sum over allowed signs by zero weights on forbidden choices. -/
theorem sum_allowed_edgeSigns_eq {Dart : Type} [Fintype Dart] [DecidableEq Dart] {K : ℕ}
    (color : Dart → Fin (K + 1)) (weight : (Dart → Bool) → ℝ)
    (hzero : ∀ f, (¬ ∀ d, edgeSignAllowed (color d) (f d)) → weight f = 0) :
    (∑ f : (∀ d, {b : Bool // edgeSignAllowed (color d) b}), weight (fun d => (f d).val)) =
      ∑ f : Dart → Bool, weight f := by
  classical
  let valid (f : Dart → Bool) : Prop := ∀ d, edgeSignAllowed (color d) (f d)
  have hbad : (∑ f : {f : Dart → Bool // ¬ valid f}, weight f.val) = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    exact hzero f.val f.property
  rw [← Fintype.sum_subtype_add_sum_subtype valid weight, hbad, add_zero]
  apply Fintype.sum_equiv (Equiv.subtypePiEquivPi
    (p := fun d => edgeSignAllowed (color d))).symm
  intro f
  rfl

namespace Ribbon.EdgeSubdivisionColors.EndpointAssignment

variable {Dart : Type} (P : VertexPresentation.Data Dart) (K : ℕ)

/-- The only compatibility constraint is that each selected sign is allowed
at the prescribed color of its own vertex. -/
def equivColorsSigns :
    EndpointAssignment P K ≃
      (Σ colors : P.RotationOrbit → Fin (K + 1),
        ∀ d : Dart, {b : Bool // edgeSignAllowed (colors (P.dartVertex d)) b}) where
  toFun A :=
    ⟨A.colors, fun d =>
      edgeStateAtColorEquiv (A.colors (P.dartVertex d)) ⟨A.state d, A.source_eq d⟩⟩
  invFun A :=
    { colors := A.1
      state := fun d => ((edgeStateAtColorEquiv (A.1 (P.dartVertex d))).symm (A.2 d)).val
      source_eq := fun d => ((edgeStateAtColorEquiv (A.1 (P.dartVertex d))).symm (A.2 d)).property }
  left_inv A := by
    apply EndpointAssignment.ext
    · rfl
    · funext d
      exact congrArg Subtype.val
        ((edgeStateAtColorEquiv (A.colors (P.dartVertex d))).symm_apply_apply
          ⟨A.state d, A.source_eq d⟩)
  right_inv := by
    rintro ⟨colors, signs⟩
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      funext d
      exact (edgeStateAtColorEquiv (colors (P.dartVertex d))).apply_symm_apply (signs d)

@[simp] theorem equivColorsSigns_colors (A : EndpointAssignment P K) :
    (equivColorsSigns P K A).1 = A.colors := rfl

@[simp] theorem equivColorsSigns_sign (A : EndpointAssignment P K) (d : Dart) :
    ((equivColorsSigns P K A).2 d).val = (A.state d).2 :=
  edgeStateAtColorEquiv_val _ _

end Ribbon.EdgeSubdivisionColors.EndpointAssignment
end GinibreProducts
