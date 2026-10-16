import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Regrouping finite product coordinates

Currying a sigma-indexed family preserves its product measure.  In particular,
grouping real coordinates by face preserves ordinary product volume.
-/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace GinibreProducts.Estimates
noncomputable section

variable {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ f, Fintype (κ f)]

/-- Flattening a finite family of finite products preserves product measure. -/
theorem measurePreserving_piCurry_measures_symm
    {X : (f : ι) → κ f → Type*} [∀ f i, MeasurableSpace (X f i)]
    (μ : (f : ι) → (i : κ f) → Measure (X f i))
    [∀ f i, SigmaFinite (μ f i)] :
    MeasurePreserving (MeasurableEquiv.piCurry X).symm
      (Measure.pi fun f => Measure.pi (μ f))
      (Measure.pi fun p : Sigma κ => μ p.1 p.2) where
  measurable := (MeasurableEquiv.piCurry X).symm.measurable
  map_eq := by
    refine (Measure.pi_eq fun s _ => ?_).symm
    have hpre :
        (MeasurableEquiv.piCurry X).symm ⁻¹' Set.pi Set.univ s =
          Set.pi Set.univ (fun f => Set.pi Set.univ (fun i => s ⟨f, i⟩)) := by
      ext x
      constructor
      · intro hx f _ i _
        exact hx ⟨f, i⟩ (Set.mem_univ _)
      · intro hx p _
        exact hx p.1 (Set.mem_univ _) p.2 (Set.mem_univ _)
    rw [MeasurableEquiv.map_apply, hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma (fun p : Sigma κ => μ p.1 p.2 (s p))).symm

/-- Grouping a sigma-indexed family into finite products preserves its measure. -/
theorem measurePreserving_piCurry_measures
    {X : (f : ι) → κ f → Type*} [∀ f i, MeasurableSpace (X f i)]
    (μ : (f : ι) → (i : κ f) → Measure (X f i))
    [∀ f i, SigmaFinite (μ f i)] :
    MeasurePreserving (MeasurableEquiv.piCurry X)
      (Measure.pi fun p : Sigma κ => μ p.1 p.2)
      (Measure.pi fun f => Measure.pi (μ f)) :=
  (measurePreserving_piCurry_measures_symm μ).symm

/-- Flattening real coordinates grouped by face preserves ordinary volume. -/
theorem measurePreserving_piCurry_symm :
    MeasurePreserving
      (MeasurableEquiv.piCurry (fun (f : ι) (_ : κ f) => ℝ)).symm
      volume volume :=
  measurePreserving_piCurry_measures_symm
    (X := fun (f : ι) (_ : κ f) => ℝ) (fun _ _ => volume)

/-- Grouping real coordinates by face preserves ordinary volume. -/
theorem measurePreserving_piCurry :
    MeasurePreserving
      (MeasurableEquiv.piCurry (fun (f : ι) (_ : κ f) => ℝ))
      volume volume :=
  measurePreserving_piCurry_measures
    (X := fun (f : ι) (_ : κ f) => ℝ) (fun _ _ => volume)

end
end GinibreProducts.Estimates
