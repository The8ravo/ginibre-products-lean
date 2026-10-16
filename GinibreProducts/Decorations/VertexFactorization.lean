import GinibreProducts.Decorations.GraphWeights
import GinibreProducts.Decorations.GraphCounts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Card

/-!
# Exact factorization over actual retained vertices

The coordinates here are the rotation-orbit fibers of the original darts.
In particular, a loop still contributes its two separate incidences.  The
equivalence only regroups retained colors and end chains; it does not assert
a reconstruction theorem for schemes or for infinite tree decorations.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section

attribute [local instance] Classical.propDecidable

variable {Dart : Type*} (P : Ribbon.VertexPresentation.Data Dart)

/-- Group one global retained decoration into the actual incidence fibers.
The only transport is along the defining equality of a dart's fiber. -/
def retainedVertexEquiv (K : ℕ) :
    RetainedDecoration P K ≃ VertexDecoration P K where
  toFun δ v :=
    ⟨δ.1 v, fun d =>
      cast (congrArg (fun w : P.RotationOrbit =>
        EndChainData K (δ.1 w).val) d.property) (δ.2 d.val)⟩
  invFun η :=
    ⟨fun v => (η v).1,
      fun d => (η (P.dartVertex d)).2 ⟨d, rfl⟩⟩
  left_inv δ := by
    apply Sigma.ext rfl
    apply heq_of_eq
    funext d
    rfl
  right_inv η := by
    funext v
    change (⟨(η v).1, _⟩ : LocalDecoration K (P.DartsAt v)) = η v
    apply Sigma.ext_iff.mpr
    constructor
    · rfl
    · apply heq_of_eq
      funext d
      rcases d with ⟨d, h⟩
      cases h
      rfl

@[simp] theorem retainedVertexEquiv_color {K : ℕ}
    (δ : RetainedDecoration P K) (v : P.RotationOrbit) :
    (retainedVertexEquiv P K δ v).1 = δ.1 v := rfl

@[simp] theorem retainedVertexEquiv_sign {K : ℕ}
    (δ : RetainedDecoration P K) (v : P.RotationOrbit) (d : P.DartsAt v) :
    endChainIsDecreasing ((retainedVertexEquiv P K δ v).2 d) =
      retainedDecorationSign P δ d.val := by
  rcases d with ⟨d, h⟩
  cases h
  rfl

@[simp] theorem retainedVertexEquiv_endWeight {K : ℕ}
    (δ : RetainedDecoration P K) (v : P.RotationOrbit) (d : P.DartsAt v) :
    endChainWeight K (retainedVertexEquiv P K δ v).1.val
      ((retainedVertexEquiv P K δ v).2 d) = retainedEndFactor P δ d.val := by
  rcases d with ⟨d, h⟩
  cases h
  rfl

section Finite

variable [Fintype Dart] [Fintype P.RotationOrbit]

omit [Fintype P.RotationOrbit] in
/-- Local incidence products read exactly the same literal factors as the
global dart coordinates. -/
theorem localDecorationWeight_retainedVertexEquiv {K : ℕ}
    (δ : RetainedDecoration P K) (v : P.RotationOrbit) :
    localDecorationWeight K (P.vertexRotation v) (retainedVertexEquiv P K δ v) =
      (∏ d : P.DartsAt v, retainedEndFactor P δ d.val) *
        ∏ d : P.DartsAt v,
          retainedCornerFactor K (δ.1 (P.dartVertex d.val)).val
            (retainedDecorationSign P δ d.val)
            (retainedDecorationSign P δ (P.rotation d.val)) := by
  unfold localDecorationWeight localColorWeight
  apply congrArg₂ (fun a b : ℝ => a * b)
  · apply Finset.prod_congr rfl
    intro d _
    exact retainedVertexEquiv_endWeight P δ v d
  · apply Finset.prod_congr rfl
    intro d _
    rw [retainedVertexEquiv_sign P δ v d,
      retainedVertexEquiv_sign P δ v (P.vertexRotation v d)]
    simp only [retainedVertexEquiv_color,
      Ribbon.VertexPresentation.Data.vertexRotation_val, d.property]

variable [Fintype (P.flagMap).Corner]

/-- The global product over genuine retained corners factors into products
over the actual cyclic incidence fibers. -/
theorem retainedGraphWeight_eq_prod_vertex {K : ℕ}
    (δ : RetainedDecoration P K) :
    retainedGraphWeight P δ =
      ∏ v : P.RotationOrbit,
        localDecorationWeight K (P.vertexRotation v) (retainedVertexEquiv P K δ v) := by
  rw [retainedGraphWeight_eq_dart_products]
  calc
    (∏ d : Dart, retainedEndFactor P δ d) *
        (∏ d : Dart, retainedCornerFactor K (δ.1 (P.dartVertex d)).val
          (retainedDecorationSign P δ d)
          (retainedDecorationSign P δ (P.rotation d))) =
      (∏ v : P.RotationOrbit, ∏ d : P.DartsAt v, retainedEndFactor P δ d.val) *
        (∏ v : P.RotationOrbit, ∏ d : P.DartsAt v,
          retainedCornerFactor K (δ.1 (P.dartVertex d.val)).val
            (retainedDecorationSign P δ d.val)
            (retainedDecorationSign P δ (P.rotation d.val))) := by
      apply congrArg₂ (fun a b : ℝ => a * b)
      · exact (Fintype.prod_fiberwise P.dartVertex (retainedEndFactor P δ)).symm
      · exact (Fintype.prod_fiberwise P.dartVertex
          (fun d : Dart => retainedCornerFactor K (δ.1 (P.dartVertex d)).val
            (retainedDecorationSign P δ d)
            (retainedDecorationSign P δ (P.rotation d)))).symm
    _ = ∏ v : P.RotationOrbit,
        ((∏ d : P.DartsAt v, retainedEndFactor P δ d.val) *
          ∏ d : P.DartsAt v,
            retainedCornerFactor K (δ.1 (P.dartVertex d.val)).val
              (retainedDecorationSign P δ d.val)
              (retainedDecorationSign P δ (P.rotation d.val))) := by
      rw [Finset.prod_mul_distrib]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      exact (localDecorationWeight_retainedVertexEquiv P δ v).symm

/-- The inverse coordinate map also preserves the literal graph weight. -/
theorem retainedGraphWeight_vertex_inv {K : ℕ} (η : VertexDecoration P K) :
    retainedGraphWeight P ((retainedVertexEquiv P K).symm η) =
      ∏ v : P.RotationOrbit, localDecorationWeight K (P.vertexRotation v) (η v) := by
  rw [retainedGraphWeight_eq_prod_vertex]
  simp only [Equiv.apply_symm_apply]

/-- The finite sum over actual retained colors and actual end chains. -/
def retainedGraphMass (K : ℕ) : ℝ :=
  ∑ δ : RetainedDecoration P K, retainedGraphWeight P δ

set_option maxHeartbeats 800000 in
/-- Independent vertex colors and ends give an exact product of local
masses. This follows from the explicit equivalence and distributivity. -/
theorem retainedGraphMass_eq_prod_localDecorationMass (K : ℕ) :
    retainedGraphMass P K =
      ∏ v : P.RotationOrbit, localDecorationMass K (P.vertexRotation v) := by
  let W : VertexDecoration P K → ℝ := fun η =>
    ∏ v : P.RotationOrbit, localDecorationWeight K (P.vertexRotation v) (η v)
  have heq : retainedGraphMass P K =
      ∑ δ : RetainedDecoration P K, W (retainedVertexEquiv P K δ) := by
    unfold retainedGraphMass
    apply Finset.sum_congr rfl
    intro δ hδ
    exact retainedGraphWeight_eq_prod_vertex P δ
  calc
    retainedGraphMass P K =
        ∑ δ : RetainedDecoration P K, W (retainedVertexEquiv P K δ) := heq
    _ = ∑ η : VertexDecoration P K, W η := (retainedVertexEquiv P K).sum_comp W
    _ = _ := by
      let A : P.RotationOrbit → Type _ :=
        fun v => LocalDecoration K (P.DartsAt v)
      -- The two sums need not use definitionally identical enumerations.
      -- Prove instance independence while their finite families are opaque.
      have sumPi
          (FA : (v : P.RotationOrbit) → Fintype (A v))
          (I : Fintype ((v : P.RotationOrbit) → A v))
          (f : (v : P.RotationOrbit) → A v → ℝ) :
          @Finset.sum ((v : P.RotationOrbit) → A v) ℝ _
            (@Finset.univ _ I) (fun η => ∏ v : P.RotationOrbit, f v (η v)) =
              ∏ v : P.RotationOrbit,
                @Finset.sum (A v) ℝ _ (@Finset.univ _ (FA v)) (f v) := by
        letI : (v : P.RotationOrbit) → Fintype (A v) := FA
        let standard : Fintype ((v : P.RotationOrbit) → A v) :=
          @Pi.instFintype P.RotationOrbit A inferInstance inferInstance FA
        calc
          _ = @Finset.sum ((v : P.RotationOrbit) → A v) ℝ _
              (@Finset.univ _ standard)
              (fun η => ∏ v : P.RotationOrbit, f v (η v)) := by
            apply Finset.sum_congr
            · ext η
              simp only [Finset.mem_univ]
            · intro η hη
              rfl
          _ = _ := (Fintype.prod_sum (ι := P.RotationOrbit) (R := ℝ)
            (κ := A) f).symm
      have localMass (v : P.RotationOrbit) (FS : Fintype (P.DartsAt v))
          (I : Fintype (LocalDecoration K (P.DartsAt v))) :
          @Finset.sum (LocalDecoration K (P.DartsAt v)) ℝ _ (@Finset.univ _ I)
            (@localDecorationWeight (P.DartsAt v) FS K (P.vertexRotation v)) =
              @localDecorationMass (P.DartsAt v) FS K (P.vertexRotation v) := by
        unfold localDecorationMass
        apply Finset.sum_congr
        · ext δ
          simp only [Finset.mem_univ]
        · intro δ hδ
          rfl
      let FA : (v : P.RotationOrbit) → Fintype (A v) := fun _ => inferInstance
      let f : (v : P.RotationOrbit) → A v → ℝ :=
        fun v δ => localDecorationWeight K (P.vertexRotation v) δ
      calc
        (∑ η : VertexDecoration P K, W η) =
            ∏ v : P.RotationOrbit,
              @Finset.sum (A v) ℝ _ (@Finset.univ _ (FA v)) (f v) :=
          sumPi FA (inferInstance : Fintype (VertexDecoration P K)) f
        _ = _ := by
          apply Finset.prod_congr rfl
          intro v hv
          exact localMass v (inferInstance : Fintype (P.DartsAt v)) (FA v)

end Finite
end
end GinibreProducts.Decorations
