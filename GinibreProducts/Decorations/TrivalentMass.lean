import GinibreProducts.Decorations.GraphWeights
import GinibreProducts.Decorations.CubicMass
import GinibreProducts.Decorations.ThreeCycleEquiv
import GinibreProducts.Decorations.VertexFactorization
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mass of actual trivalent end-chain decorations

The finite sum here is over the literal end-chain data.  Splitting its three
sum-type entries gives the eight first-direction choices; only after that
finite decomposition do we use the exact end-chain masses.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section

attribute [local instance] Classical.propDecidable
universe u v w

/-- Reindex the actual end records along an incidence equivalence. -/
def endChoiceReindex {Slot : Type u} {Target : Type v} {E : Type w}
    (e : Slot ≃ Target) :
    (Slot → E) ≃ (Target → E) where
  toFun f := fun d => f (e.symm d)
  invFun f := fun d => f (e d)
  left_inv f := by funext d; simp
  right_inv f := by funext d; simp

/-- End weights and retained-corner weights respect a cyclic-incidence
equivalence. This reindexes the actual end data, including repeated ports. -/
theorem localColorWeight_reindex {Slot : Type u} {Target : Type v} [Fintype Slot]
    [Fintype Target] (K c : ℕ) (nextS : Equiv.Perm Slot)
    (nextT : Equiv.Perm Target) (e : Slot ≃ Target)
    (he : ∀ d, e (nextS d) = nextT (e d))
    (ends : Slot → EndChainData K c) :
    localColorWeight K c nextS ends =
      localColorWeight K c nextT (endChoiceReindex e ends) := by
  unfold localColorWeight
  apply congrArg₂ (fun a b : ℝ => a * b)
  · apply Fintype.prod_equiv e
    intro d
    simp [endChoiceReindex]
  · apply Fintype.prod_equiv e
    intro d
    simp [endChoiceReindex, ← he]

/-- The finite mass is independent of the names used for cyclic incidences. -/
theorem localColorMass_reindex {Slot : Type u} {Target : Type v} [Fintype Slot]
    [Fintype Target] (K c : ℕ) (nextS : Equiv.Perm Slot)
    (nextT : Equiv.Perm Target) (e : Slot ≃ Target)
    (he : ∀ d, e (nextS d) = nextT (e d)) :
    localColorMass K c nextS = localColorMass K c nextT := by
  classical
  unfold localColorMass
  apply Fintype.sum_equiv (endChoiceReindex e)
  intro ends
  exact localColorWeight_reindex K c nextS nextT e he ends

/-- The dependent sum over retained colors also respects reindexing. -/
theorem localDecorationMass_reindex {Slot : Type u} {Target : Type v} [Fintype Slot]
    [Fintype Target] (K : ℕ) (nextS : Equiv.Perm Slot)
    (nextT : Equiv.Perm Target) (e : Slot ≃ Target)
    (he : ∀ d, e (nextS d) = nextT (e d)) :
    localDecorationMass K nextS = localDecorationMass K nextT := by
  unfold localDecorationMass
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  change (∑ c : Fin (K + 1), localColorMass K c.val nextS) =
    ∑ c : Fin (K + 1), localColorMass K c.val nextT
  apply Finset.sum_congr rfl
  intro c _
  exact localColorMass_reindex K c.val nextS nextT e he

private def tripleEquiv (E : Type*) : (Fin 3 → E) ≃ E × E × E where
  toFun f := (f 0, f 1, f 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv x := rfl

private theorem sum_triples {E : Type*} [Fintype E]
    (I : Fintype (Fin 3 → E)) (f : (Fin 3 → E) → ℝ) :
    @Finset.sum (Fin 3 → E) ℝ _ (@Finset.univ _ I) f =
      ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  calc
    _ = ∑ x : Fin 3 → E, f x := by
      apply Finset.sum_congr
      · ext x
        simp only [Finset.mem_univ]
      · intro x hx
        rfl
    _ = ∑ x : E × E × E, f ![x.1, x.2.1, x.2.2] := by
      apply Fintype.sum_equiv (tripleEquiv E)
      intro x
      congr 1
      funext i
      fin_cases i <;> rfl
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- The exact eight-case sum before critical normalization. The decreasing
and increasing masses are sums of genuine end-chain weights. -/
theorem trivalent_localColorMass_eight_cases (K c : ℕ) :
    localColorMass K c (finRotate 3) =
      decreasingEndMass K c ^ 3 * retainedCornerFactor K c true true ^ 3 +
      increasingEndMass K c ^ 3 * retainedCornerFactor K c false false ^ 3 +
      3 * decreasingEndMass K c ^ 2 * increasingEndMass K c *
        retainedCornerFactor K c true true * tau K ^ 2 +
      3 * decreasingEndMass K c * increasingEndMass K c ^ 2 *
        retainedCornerFactor K c false false * tau K ^ 2 := by
  classical
  have sum₂_right {A B : Type} [Fintype A] [Fintype B]
      (f : A → ℝ) (g : B → ℝ) (r : ℝ) :
      (∑ a, ∑ b, f a * g b * r) = (∑ a, f a) * (∑ b, g b) * r := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have sum₂_left {A B : Type} [Fintype A] [Fintype B]
      (f : A → ℝ) (g : B → ℝ) (r : ℝ) :
      (∑ a, ∑ b, r * f a * g b) = r * (∑ a, f a) * (∑ b, g b) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  unfold localColorMass
  rw [sum_triples]
  simp only [localColorWeight, Fin.prod_univ_three, finRotate_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons,
    show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl]
  simp only [Fintype.sum_sum_type, endChainIsDecreasing, endChainWeight,
    retainedCornerFactor_minus_plus, retainedCornerFactor_plus_minus]
  simp_rw [Finset.sum_add_distrib]
  try simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  unfold decreasingEndMass increasingEndMass
  simp (failIfUnchanged := false) only [sum₂_right, sum₂_left]
  ring

/-- A literal trivalent vertex has the quadratic color mass obtained in the
manuscript after all eight first-step cases have been summed. -/
theorem trivalent_localColorMass_eq {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) :
    localColorMass K c (finRotate 3) = cubicVertexColorWeight K c := by
  rw [trivalent_localColorMass_eight_cases]
  simp only [decreasingEndMass_eq hK hc, increasingEndMass_eq hK hc,
    retainedCornerFactor_minus_minus_critical hK hc,
    retainedCornerFactor_plus_plus, pow_succ (tau K) c]
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  let s : ℝ := tau K ^ c
  let t : ℝ := tau K
  have hs : s ≠ 0 := pow_ne_zero _ (tau_pos hK).ne'
  have hkp : (K : ℝ) + 1 ≠ 0 := by positivity
  change ((c : ℝ) * s) ^ 3 * ((K : ℝ)⁻¹ * s⁻¹) ^ 3 +
      ((((K : ℝ) - c) / (K : ℝ)) * (s * t)⁻¹) ^ 3 * (s * t) ^ 3 +
      3 * ((c : ℝ) * s) ^ 2 *
        ((((K : ℝ) - c) / (K : ℝ)) * (s * t)⁻¹) *
        ((K : ℝ)⁻¹ * s⁻¹) * t ^ 2 +
      3 * ((c : ℝ) * s) *
        ((((K : ℝ) - c) / (K : ℝ)) * (s * t)⁻¹) ^ 2 *
        (s * t) * t ^ 2 = cubicVertexColorWeight K c
  have htdef : t = ((K : ℝ) + 1) / (K : ℝ) := rfl
  rw [htdef]
  unfold cubicVertexColorWeight
  field_simp [hk, hs, hkp]
  ring

private theorem localDecorationMass_eq_color_sum {Slot : Type*} [Fintype Slot]
    (K : ℕ) (next : Equiv.Perm Slot) :
    localDecorationMass K next =
      ∑ c : Fin (K + 1), localColorMass K c.val next := by
  unfold localDecorationMass
  rw [Fintype.sum_sigma]
  rfl

/-- Summing retained colors and actual finite end-chain choices gives the
universal one-vertex mass. -/
theorem trivalent_localDecorationMass_eq {K : ℕ} (hK : 0 < K) :
    localDecorationMass K (finRotate 3) = ((K : ℝ) + 1) ^ 2 / 2 := by
  rw [localDecorationMass_eq_color_sum]
  calc
    _ = ∑ c : Fin (K + 1), cubicVertexColorWeight K c.val := by
      apply Finset.sum_congr rfl
      intro c _
      exact trivalent_localColorMass_eq hK (Nat.le_of_lt_succ c.isLt)
    _ = _ := cubic_vertex_color_mass_fin K hK

/-- The color mass for any actual incidence type with a specified cyclic
three-port equivalence. -/
theorem localColorMass_of_equiv_fin3 {Slot : Type*} [Fintype Slot]
    {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) (next : Equiv.Perm Slot)
    (e : Slot ≃ Fin 3) (he : ∀ d, e (next d) = finRotate 3 (e d)) :
    localColorMass K c next = cubicVertexColorWeight K c := by
  rw [localColorMass_reindex K c next (finRotate 3) e he]
  exact trivalent_localColorMass_eq hK hc

/-- The retained-color and literal end-chain mass for any three-port cyclic
incidence fiber, with no assumption that its underlying type is `Fin 3`. -/
theorem localDecorationMass_of_equiv_fin3 {Slot : Type*} [Fintype Slot]
    {K : ℕ} (hK : 0 < K) (next : Equiv.Perm Slot)
    (e : Slot ≃ Fin 3) (he : ∀ d, e (next d) = finRotate 3 (e d)) :
    localDecorationMass K next = ((K : ℝ) + 1) ^ 2 / 2 := by
  rw [localDecorationMass_reindex K next (finRotate 3) e he]
  exact trivalent_localDecorationMass_eq hK

/-- The actual color mass on any three-element cyclic incidence fiber. -/
theorem localColorMass_trivalent {Slot : Type*} [Fintype Slot]
    {K c : ℕ} (hK : 0 < K) (hc : c ≤ K)
    (hcard : Fintype.card Slot = 3) (next : Equiv.Perm Slot)
    (hfix : ∀ d, next d ≠ d) (htwo : ∀ d, next (next d) ≠ d) :
    localColorMass K c next = cubicVertexColorWeight K c := by
  obtain ⟨e, he⟩ := exists_threeCycleCoordinates hcard next hfix htwo
  exact localColorMass_of_equiv_fin3 hK hc next e he

/-- Summing all retained-color and end choices at an arbitrary trivalent
cyclic incidence fiber gives the universal critical vertex factor. -/
theorem localDecorationMass_trivalent {Slot : Type*} [Fintype Slot]
    {K : ℕ} (hK : 0 < K) (hcard : Fintype.card Slot = 3)
    (next : Equiv.Perm Slot) (hfix : ∀ d, next d ≠ d)
    (htwo : ∀ d, next (next d) ≠ d) :
    localDecorationMass K next = ((K : ℝ) + 1) ^ 2 / 2 := by
  obtain ⟨e, he⟩ := exists_threeCycleCoordinates hcard next hfix htwo
  exact localDecorationMass_of_equiv_fin3 hK next e he

/-- The critical retained-decoration mass on the actual vertices of a
trivalent ribbon presentation. The product factorization is proved from
the literal retained decorations, and each local mass is evaluated above. -/
theorem retainedGraphMass_trivalent {Dart : Type*}
    (P : Ribbon.VertexPresentation.Data Dart) [Fintype Dart]
    [Fintype P.RotationOrbit] [Fintype (P.flagMap).Corner]
    {K : ℕ} (hK : 0 < K)
    (hcard : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 3)
    (hrot : ∀ d : Dart, P.rotation d ≠ d ∧ P.rotation (P.rotation d) ≠ d) :
    retainedGraphMass P K =
      (((K : ℝ) + 1) ^ 2 / 2) ^ Fintype.card P.RotationOrbit := by
  rw [retainedGraphMass_eq_prod_localDecorationMass]
  calc
    _ = ∏ _v : P.RotationOrbit, ((K : ℝ) + 1) ^ 2 / 2 := by
      apply Finset.prod_congr rfl
      intro v _
      apply localDecorationMass_trivalent hK (hcard v) (P.vertexRotation v)
      · intro d hd
        exact (hrot d.val).1 (congrArg Subtype.val hd)
      · intro d hd
        exact (hrot d.val).2 (congrArg Subtype.val hd)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ]

end
end GinibreProducts.Decorations
