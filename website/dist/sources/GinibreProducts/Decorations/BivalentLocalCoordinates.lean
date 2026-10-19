import GinibreProducts.Decorations.MarkedBivalentMass

/-! The pointed local mass on the actual two-incidence type of a marked vertex. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section
open Ribbon.CornerFactors
attribute [local instance] Classical.propDecidable

/-- Point the specified retained corner, keeping the literal end-chain choices. -/
def pointedLocalDecorationWeight {Slot : Type*} [Fintype Slot]
    (K : ℕ) (next : Equiv.Perm Slot) (a : Slot)
    (δ : LocalDecoration K Slot) : ℝ :=
  localDecorationWeight K next δ *
    (exposed K (retainedCorner δ.1.val (endChainIsDecreasing (δ.2 a))
      (endChainIsDecreasing (δ.2 (next a)))) : ℝ)

/-- The same actual pointed weight with its retained color fixed. -/
def pointedLocalColorMass {Slot : Type*} [Fintype Slot]
    (K c : ℕ) (next : Equiv.Perm Slot) (a : Slot) : ℝ :=
  ∑ ends : Slot → EndChainData K c,
    localColorWeight K c next ends *
      (exposed K (retainedCorner c (endChainIsDecreasing (ends a))
        (endChainIsDecreasing (ends (next a)))) : ℝ)

/-- Based coordinates for the two actual incidences of a bivalent vertex. -/
theorem exists_based_twoCycleEquiv {Slot : Type*} [Fintype Slot]
    (hcard : Fintype.card Slot = 2) (next : Equiv.Perm Slot)
    (hfix : ∀ a, next a ≠ a) (a : Slot) :
    ∃ e : Fin 2 ≃ Slot, e 0 = a ∧ ∀ i, e (finRotate 2 i) = next (e i) := by
  classical
  let f : Fin 2 → Slot := fun i => if i = 0 then a else next a
  have h01 : a ≠ next a := (hfix a).symm
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2
      ⟨hinj, by simpa only [Fintype.card_fin] using hcard.symm⟩
  have hcycle : next (next a) = a := by
    obtain ⟨i, hi⟩ := hbij.surjective (next (next a))
    fin_cases i
    · simpa [f] using hi.symm
    · exact False.elim (hfix a (next.injective (by simpa [f] using hi.symm)))
  refine ⟨Equiv.ofBijective f hbij, rfl, ?_⟩
  intro i
  change f (finRotate 2 i) = next (f i)
  fin_cases i
  · rfl
  · exact hcycle.symm

theorem pointedLocalColorMass_reindex {Slot Target : Type*}
    [Fintype Slot] [Fintype Target] (K c : ℕ)
    (nextS : Equiv.Perm Slot) (nextT : Equiv.Perm Target)
    (e : Slot ≃ Target) (he : ∀ d, e (nextS d) = nextT (e d)) (a : Slot) :
    pointedLocalColorMass K c nextS a =
      pointedLocalColorMass K c nextT (e a) := by
  classical
  unfold pointedLocalColorMass
  apply Fintype.sum_equiv (endChoiceReindex e)
  intro ends
  rw [localColorWeight_reindex K c nextS nextT e he ends]
  congr 2
  simp [endChoiceReindex, ← he]

private def pairEquiv (E : Type*) : (Fin 2 → E) ≃ E × E where
  toFun f := (f 0, f 1)
  invFun x := ![x.1, x.2]
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv x := rfl

private theorem sum_pairs {E : Type*} [Fintype E]
    (I : Fintype (Fin 2 → E)) (f : (Fin 2 → E) → ℝ) :
    @Finset.sum (Fin 2 → E) ℝ _ (@Finset.univ _ I) f =
      ∑ a, ∑ b, f ![a, b] := by
  calc
    _ = ∑ x : Fin 2 → E, f x := by
      apply Finset.sum_congr
      · ext x
        simp only [Finset.mem_univ]
      · intro x hx
        rfl
    _ = ∑ x : E × E, f ![x.1, x.2] := by
      apply Fintype.sum_equiv (pairEquiv E)
      intro x
      congr 1
      funext i
      fin_cases i <;> rfl
    _ = _ := by simp only [Fintype.sum_prod_type]

theorem pointedLocalColorMass_fin2 (K c : ℕ) :
    pointedLocalColorMass K c (finRotate 2) 0 = markedBivalentColorMass K c := by
  classical
  unfold pointedLocalColorMass
  rw [sum_pairs]
  unfold markedBivalentColorMass
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [localColorWeight, Fin.prod_univ_two, finRotate_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    show (0 : Fin 2) + 1 = 1 from rfl,
    show (1 : Fin 2) + 1 = 0 from rfl]
  ring

/-- The arbitrary incidence type gives the same literal pair sum; no
assumption about names of half-edges or distinct neighboring vertices is used. -/
theorem pointedLocalColorMass_bivalent {Slot : Type*} [Fintype Slot]
    (K c : ℕ) (hcard : Fintype.card Slot = 2) (next : Equiv.Perm Slot)
    (hfix : ∀ d, next d ≠ d) (a : Slot) :
    pointedLocalColorMass K c next a = markedBivalentColorMass K c := by
  obtain ⟨e, ha, he⟩ := exists_based_twoCycleEquiv hcard next hfix a
  rw [← ha, ← pointedLocalColorMass_reindex K c (finRotate 2) next e he 0]
  exact pointedLocalColorMass_fin2 K c

/-- Summing genuine end-chain records and the retained color at a marked
bivalent vertex yields the universal critical vertex mass. -/
theorem pointedLocalDecorationMass_bivalent {Slot : Type*} [Fintype Slot]
    {K : ℕ} (hK : 0 < K) (hcard : Fintype.card Slot = 2)
    (next : Equiv.Perm Slot) (hfix : ∀ d, next d ≠ d) (a : Slot) :
    (∑ δ : LocalDecoration K Slot, pointedLocalDecorationWeight K next a δ) =
      ((K : ℝ) + 1) ^ 2 / 2 := by
  classical
  rw [Fintype.sum_sigma]
  change (∑ c : Fin (K + 1), pointedLocalColorMass K c.val next a) = _
  simp_rw [pointedLocalColorMass_bivalent K _ hcard next hfix a]
  exact markedBivalentColorMass_sum hK

end
end GinibreProducts.Decorations
