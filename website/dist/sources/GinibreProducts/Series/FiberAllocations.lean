import GinibreProducts.Series.GradedFiniteProducts
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Coefficient allocations by face

Independent rows contribute grades on their assigned faces. The finite
coefficient sum is unchanged when the rows on each face are grouped first.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Series.GradedFiniteProducts
noncomputable section

/-- All allocations with the prescribed total at each label. -/
abbrev FiberAllocation {A F : Type*} [Fintype A] [DecidableEq F]
    (label : A → F) (n : F → ℕ) :=
  {d : A → ℕ // ∀ j, (∑ a : {a // label a = j}, d a.val) = n j}

variable {A B F : Type*} [Fintype A] [Fintype B] [DecidableEq F]

theorem fiberAllocation_le (label : A → F) (n : F → ℕ)
    (d : FiberAllocation label n) (a : A) : d.val a ≤ n (label a) := by
  classical
  calc
    d.val a ≤ ∑ b : {b // label b = label a}, d.val b.val :=
      Finset.single_le_sum (fun b _ => Nat.zero_le (d.val b.val))
        (Finset.mem_univ (⟨a, rfl⟩ : {b // label b = label a}))
    _ = _ := d.property (label a)

instance finiteFiberAllocation (label : A → F) (n : F → ℕ) :
    Finite (FiberAllocation label n) := by
  classical
  let f : FiberAllocation label n → ((a : A) → Fin (n (label a) + 1)) :=
    fun d a => ⟨d.val a, Nat.lt_succ_of_le (fiberAllocation_le label n d a)⟩
  exact Finite.of_injective f (fun _ _ h =>
    Subtype.ext (funext fun a => congrArg Fin.val (congrFun h a)))

noncomputable instance fintypeFiberAllocation (label : A → F) (n : F → ℕ) :
    Fintype (FiberAllocation label n) :=
  Fintype.ofFinite _

private def labelFiberEquiv (e : A ≃ B) (p : A → F) (q : B → F)
    (h : ∀ a, q (e a) = p a) (j : F) :
    {a // p a = j} ≃ {b // q b = j} :=
  e.subtypeEquiv fun a => by rw [h a]

/-- Transport an allocation along a bijection preserving its row labels. -/
def fiberAllocationCongr (e : A ≃ B) (p : A → F) (q : B → F)
    (h : ∀ a, q (e a) = p a) (n : F → ℕ) :
    FiberAllocation p n ≃ FiberAllocation q n where
  toFun d := ⟨d.val ∘ e.symm, fun j =>
    ((Fintype.sum_equiv (labelFiberEquiv e p q h j)
      (fun a => d.val a.val) (fun b => d.val (e.symm b.val))
      (fun a => by simp [labelFiberEquiv])).symm.trans (d.property j))⟩
  invFun D := ⟨D.val ∘ e, fun j =>
    ((Fintype.sum_equiv (labelFiberEquiv e p q h j)
      (fun a => D.val (e a.val)) (fun b => D.val b.val) (fun _ => rfl)).trans (D.property j))⟩
  left_inv d := Subtype.ext (funext fun a => by simp)
  right_inv D := Subtype.ext (funext fun b => by simp)

@[simp] theorem fiberAllocationCongr_apply (e : A ≃ B) (p : A → F) (q : B → F)
    (h : ∀ a, q (e a) = p a) (n : F → ℕ) (d : FiberAllocation p n) (b : B) :
    (fiberAllocationCongr e p q h n d).val b = d.val (e.symm b) := rfl

@[simp] theorem fiberAllocationCongr_symm_apply (e : A ≃ B) (p : A → F) (q : B → F)
    (h : ∀ a, q (e a) = p a) (n : F → ℕ) (D : FiberAllocation q n) (a : A) :
    ((fiberAllocationCongr e p q h n).symm D).val a = D.val (e a) := rfl

variable [DecidableEq B]

private def fiberCompositionEquiv (part : A → B) (label : B → F) (j : F) :
    (Σ b : {b // label b = j}, {a // part a = b.val}) ≃
      {a // (label ∘ part) a = j} where
  toFun x := ⟨x.2.val, by change label (part x.2.val) = j; rw [x.2.property]; exact x.1.property⟩
  invFun a := ⟨⟨part a.val, a.property⟩, ⟨a.val, rfl⟩⟩
  left_inv x := by
    rcases x with ⟨⟨b, hb⟩, ⟨a, ha⟩⟩
    dsimp at ha
    subst b
    rfl
  right_inv _ := rfl

private theorem sum_fiberComposition (part : A → B) (label : B → F) (j : F)
    (d : A → ℕ) :
    (∑ b : {b // label b = j}, ∑ a : {a // part a = b.val}, d a.val) =
      ∑ a : {a // (label ∘ part) a = j}, d a.val := by
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv (fiberCompositionEquiv part label j) _ _ (fun _ => rfl)

omit [Fintype B] in
private theorem sum_localAllocation (part : A → B) {m : B → ℕ}
    (grades : (b : B) → TotalAllocation {a // part a = b} (m b)) (b : B) :
    (∑ a : {a // part a = b}, (grades (part a.val)).val ⟨a.val, rfl⟩) = m b := by
  calc
    _ = ∑ a : {a // part a = b}, (grades b).val a := by
      apply Finset.sum_congr rfl
      rintro ⟨a, rfl⟩ _
      rfl
    _ = _ := (grades b).property

/-- Split each face allocation into the totals of its parts and independent
allocations within those parts. -/
def fiberAllocationEquiv (part : A → B) (label : B → F) (n : F → ℕ) :
    FiberAllocation (label ∘ part) n ≃
      (Σ D : FiberAllocation label n,
        ∀ b, TotalAllocation {a // part a = b} (D.val b)) where
  toFun d :=
    ⟨⟨fun b => ∑ a : {a // part a = b}, d.val a.val,
      fun j => (sum_fiberComposition part label j d.val).trans (d.property j)⟩,
      fun b => ⟨fun a => d.val a.val, rfl⟩⟩
  invFun x :=
    ⟨fun a => (x.2 (part a)).val ⟨a, rfl⟩, fun j => by
      rw [← sum_fiberComposition part label j
        (fun a => (x.2 (part a)).val ⟨a, rfl⟩)]
      simp_rw [sum_localAllocation part x.2]
      exact x.1.property j⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨D, localGrades⟩
    have htot := sum_localAllocation part localGrades
    refine Sigma.ext (Subtype.ext (funext htot)) ?_
    apply Function.hfunext rfl
    intro b b' hb
    have hb' : b = b' := eq_of_heq hb
    subst b'
    have hgrade (d : {a // part a = b} → ℕ) :
        ((∑ a, d a) = ∑ a : {a // part a = b},
          (localGrades (part a.val)).val ⟨a.val, rfl⟩) ↔
          (∑ a, d a) = D.val b := by
      rw [htot b]
    apply (Subtype.heq_iff_coe_eq hgrade).mpr
    funext a
    rcases a with ⟨a, ha⟩
    subst b
    rfl

set_option maxHeartbeats 1000000 in
/-- Grouping rows on a face replaces their separate coefficient factors by
the coefficient of the product on each part. -/
theorem sum_fiberAllocations_group {R : Type*} [CommSemiring R]
    (part : A → B) (label : B → F) (n : F → ℕ) (c : A → PowerSeries R) :
    (∑ d : FiberAllocation (label ∘ part) n,
      ∏ a, PowerSeries.coeff (d.val a) (c a)) =
      ∑ D : FiberAllocation label n,
        ∏ b, PowerSeries.coeff (D.val b) (∏ a : {a // part a = b}, c a.val) := by
  classical
  calc
    _ = ∑ x : (Σ D : FiberAllocation label n,
        ∀ b, TotalAllocation {a // part a = b} (D.val b)),
        ∏ b, ∏ a : {a // part a = b}, PowerSeries.coeff ((x.2 b).val a) (c a.val) := by
      apply Fintype.sum_equiv (fiberAllocationEquiv part label n)
      intro d
      change (∏ a, PowerSeries.coeff (d.val a) (c a)) =
        ∏ b, ∏ a : {a // part a = b}, PowerSeries.coeff (d.val a.val) (c a.val)
      exact (Fintype.prod_fiberwise part _).symm
    _ = ∑ D : FiberAllocation label n,
        ∑ g : ∀ b, TotalAllocation {a // part a = b} (D.val b),
        ∏ b, ∏ a : {a // part a = b}, PowerSeries.coeff ((g b).val a) (c a.val) :=
      Fintype.sum_sigma' (ι := FiberAllocation label n)
        (α := fun D => ∀ b, TotalAllocation {a // part a = b} (D.val b)) (M := R) (fun _ g =>
        ∏ b, ∏ a : {a // part a = b}, PowerSeries.coeff ((g b).val a) (c a.val))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro D _
      let weight (b : B) (d : TotalAllocation {a // part a = b} (D.val b)) : R :=
        ∏ a : {a // part a = b}, PowerSeries.coeff (d.val a) (c a.val)
      calc
        _ = ∏ b, ∑ d : TotalAllocation {a // part a = b} (D.val b), weight b d :=
          (Fintype.prod_sum weight).symm
        _ = _ := by
          apply Finset.prod_congr rfl
          intro b _
          exact (coeff_prod_eq_sum_allocations
            (fun a : {a // part a = b} => c a.val) (D.val b)).symm

section Marking

variable {J : Type*} [Fintype J]

/-- Point only the designated rows. -/
def pointedFactors (mark : J → A) (c : A → PowerSeries ℕ) (a : A) : PowerSeries ℕ := by
  classical
  exact if a ∈ Set.range mark then PowerSeries.X * PowerSeries.derivative ℕ (c a) else c a

/-- An injective list of marks counts a single point on each marked row.
Absorb its multiplicity into the coefficient of that row. -/
theorem prod_coeff_pointedFactors (mark : J → A) (hmark : Function.Injective mark)
    (c : A → PowerSeries ℕ) (d : A → ℕ) :
    (∏ a, PowerSeries.coeff (d a) (pointedFactors mark c a)) =
      (∏ j, d (mark j)) * ∏ a, PowerSeries.coeff (d a) (c a) := by
  classical
  have hpoint (f : PowerSeries ℕ) (n : ℕ) :
      PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative ℕ f) =
        n * PowerSeries.coeff n f := by
    cases n with
    | zero => simp
    | succ n =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        exact Nat.mul_comm _ _
  have hrow (a : A) :
      PowerSeries.coeff (d a) (pointedFactors mark c a) =
        (if a ∈ Set.range mark then d a else 1) * PowerSeries.coeff (d a) (c a) := by
    by_cases h : a ∈ Set.range mark
    · simp [pointedFactors, h, hpoint]
    · simp [pointedFactors, h]
  have hmarked :
      (∏ a, if a ∈ Set.range mark then d a else 1) = ∏ j, d (mark j) := by
    calc
      _ = ∏ a ∈ Finset.univ.filter (fun a => a ∈ Set.range mark), d a :=
        (Finset.prod_filter (s := Finset.univ) (fun a => a ∈ Set.range mark) d).symm
      _ = ∏ a : Set.range mark, d a.val :=
        Finset.prod_subtype _ (fun a => by simp) d
      _ = _ :=
        (Fintype.prod_equiv (Equiv.ofInjective mark hmark) _ _ (fun _ => rfl)).symm
  simp only [hrow, Finset.prod_mul_distrib, hmarked]

end Marking

end
end GinibreProducts.Series.GradedFiniteProducts
