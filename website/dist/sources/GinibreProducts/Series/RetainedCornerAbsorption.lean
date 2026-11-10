import GinibreProducts.Series.FiberAllocations
import GinibreProducts.Series.ChainCriticalMass
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Group the two correlated side coefficients of each edge without merging
its two side coordinates, even when the edge borders the same face twice. -/

set_option autoImplicit false
open scoped BigOperators
universe u

namespace GinibreProducts.Series.GradedFiniteProducts
noncomputable section
attribute [local instance] Classical.propDecidable

variable {A Mark Edge Face : Type*} [Fintype A] [Fintype Mark] [Fintype Edge]
    [DecidableEq Face]

private def pairedType (G : Mark ⊕ (Edge × Bool) → Type u) : Mark ⊕ Edge → Type u
  | .inl r => G (.inl r)
  | .inr e => G (.inr (e, false)) × G (.inr (e, true))

private def pairCoordinates (G : Mark ⊕ (Edge × Bool) → Type u) :
    ((p : Mark ⊕ (Edge × Bool)) → G p) ≃ ((q : Mark ⊕ Edge) → pairedType G q) :=
  (Equiv.sumPiEquivProdPi G).trans <|
    (Equiv.prodCongr (Equiv.refl _) <|
      (Equiv.piCongrLeft' (fun p => G (.inr p)) (Equiv.sigmaEquivProd Edge Bool).symm).trans <|
        (Equiv.piCurry (fun e b => G (.inr (e, b)))).trans <|
          Equiv.piCongrRight (fun e =>
            (Equiv.piCongrLeft' (fun b => G (.inr (e, b))) finTwoEquiv.symm).trans
              (piFinTwoEquiv (fun i => G (.inr (e, finTwoEquiv i)))))).trans
      (Equiv.sumPiEquivProdPi (pairedType G)).symm

private instance (G : Mark ⊕ (Edge × Bool) → Type u) [∀ p, Fintype (G p)]
    (q : Mark ⊕ Edge) : Fintype (pairedType G q) := by
  cases q <;> unfold pairedType <;> infer_instance

variable {R : Type*} [CommSemiring R]

/-- Product of the original row weights allocated within one coarse part. -/
private def partAllocationWeight (part : A → Mark ⊕ (Edge × Bool)) (w : A → ℕ → R)
    (p : Mark ⊕ (Edge × Bool)) {m : ℕ} (g : TotalAllocation {a // part a = p} m) : R :=
  ∏ a : {a // part a = p}, w a.val (g.val a)

/-- Regroup original face allocations into marked corners and chain sides.
The two internal side degrees are evaluated by a single edge kernel. -/
private theorem sum_fiberAllocations_group_pairs
    (part : A → Mark ⊕ (Edge × Bool)) (label : Mark ⊕ (Edge × Bool) → Face)
    (n : Face → ℕ) (w : A → ℕ → R) (kernel : Edge → ℕ → ℕ → R)
    (internal : Edge × Bool → A) (hinternal : ∀ p, part (internal p) = .inr p) :
    (∑ d : FiberAllocation (label ∘ part) n,
      (∏ a, w a (d.val a)) *
        ∏ e, kernel e (d.val (internal (e, false))) (d.val (internal (e, true)))) =
      ∑ D : FiberAllocation label n,
        (∏ r : Mark, ∑ g : TotalAllocation {a // part a = .inl r} (D.val (.inl r)),
          partAllocationWeight part w (.inl r) g) *
        ∏ e : Edge,
          ∑ g₀ : TotalAllocation {a // part a = .inr (e, false)} (D.val (.inr (e, false))),
          ∑ g₁ : TotalAllocation {a // part a = .inr (e, true)} (D.val (.inr (e, true))),
            partAllocationWeight part w (.inr (e, false)) g₀ *
              partAllocationWeight part w (.inr (e, true)) g₁ *
              kernel e (g₀.val ⟨internal (e, false), hinternal (e, false)⟩)
                (g₁.val ⟨internal (e, true), hinternal (e, true)⟩) := by
  classical
  let B := Mark ⊕ (Edge × Bool)
  let G (D : FiberAllocation label n) (p : B) :=
    TotalAllocation {a // part a = p} (D.val p)
  let allParts (D : FiberAllocation label n) (g : ∀ p, G D p) : R :=
    (∏ p, partAllocationWeight part w p (g p)) *
      ∏ e, kernel e ((g (.inr (e, false))).val ⟨internal (e, false), hinternal (e, false)⟩)
        ((g (.inr (e, true))).val ⟨internal (e, true), hinternal (e, true)⟩)
  calc
    _ = ∑ x : (Σ D : FiberAllocation label n, ∀ p, G D p), allParts x.1 x.2 := by
      apply Fintype.sum_equiv (fiberAllocationEquiv part label n)
      intro d
      unfold allParts
      have hf :
          (∏ a, w a (d.val a)) =
            ∏ p : B, ∏ a : {a // part a = p}, w a.val (d.val a.val) :=
        (Fintype.prod_fiberwise part (fun a => w a (d.val a))).symm
      rw [hf]
      rfl
    _ = ∑ D : FiberAllocation label n, ∑ g : ∀ p, G D p, allParts D g :=
      Fintype.sum_sigma' allParts
    _ = _ := by
      apply Finset.sum_congr rfl
      intro D _
      let grouped : ∀ q : Mark ⊕ Edge, pairedType (G D) q → R
        | .inl r, g => partAllocationWeight part w (.inl r) g
        | .inr e, (g₀, g₁) =>
          partAllocationWeight part w (.inr (e, false)) g₀ *
            partAllocationWeight part w (.inr (e, true)) g₁ *
            kernel e (g₀.val ⟨internal (e, false), hinternal (e, false)⟩)
              (g₁.val ⟨internal (e, true), hinternal (e, true)⟩)
      calc
        _ = ∑ g : (∀ q : Mark ⊕ Edge, pairedType (G D) q), ∏ q, grouped q (g q) := by
          apply Fintype.sum_equiv (pairCoordinates (G D))
          intro g
          unfold allParts
          rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_sum_type]
          simp only [Fintype.prod_bool, Finset.prod_mul_distrib]
          change _ =
            (∏ r : Mark, partAllocationWeight part w (.inl r) (g (.inl r))) *
              ∏ e : Edge,
                partAllocationWeight part w (.inr (e, false)) (g (.inr (e, false))) *
                  partAllocationWeight part w (.inr (e, true)) (g (.inr (e, true))) *
                  kernel e ((g (.inr (e, false))).val ⟨internal (e, false), hinternal (e, false)⟩)
                    ((g (.inr (e, true))).val ⟨internal (e, true), hinternal (e, true)⟩)
          simp only [Finset.prod_mul_distrib]
          ac_rfl
        _ = ∏ q : Mark ⊕ Edge, ∑ g, grouped q g := (Fintype.prod_sum grouped).symm
        _ = _ := by
          rw [Fintype.prod_sum_type]
          refine congrArg (fun a => (∏ r : Mark, ∑ g : G D (.inl r),
            partAllocationWeight part w (.inl r) g) * a) ?_
          apply Finset.prod_congr rfl
          intro e _
          exact Fintype.sum_prod_type (fun g : G D (.inr (e, false)) × G D (.inr (e, true)) =>
            grouped (.inr e) g)

end
end GinibreProducts.Series.GradedFiniteProducts

/-! Absorb each unmarked corner into its following side coefficient. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Series.GradedFiniteProducts
noncomputable section
attribute [local instance] Classical.propDecidable

variable {Mark Edge Face : Type*} [Fintype Mark]

local notation "Side" => Edge × Bool

/-- A retained corner is a separate part exactly when it bears a mark. -/
def retainedCornerPart (marks : Mark → Side) (p : Side) : Mark ⊕ Side :=
  if hp : p ∈ Set.range marks then .inl (Classical.choose hp) else .inr p

def retainedAllocationPart (marks : Mark → Side) : Side ⊕ Side → Mark ⊕ Side :=
  Sum.elim (retainedCornerPart marks) Sum.inr

@[simp] theorem retainedAllocationPart_internal (marks : Mark → Side) (p : Side) :
    retainedAllocationPart marks (.inr p) = .inr p := rfl

def retainedAllocationLabel (marks : Mark → Side) (face : Side → Face) :
    Mark ⊕ Side → Face :=
  Sum.elim (face ∘ marks) face

theorem retainedAllocationPart_label (marks : Mark → Side) (face : Side → Face) :
    retainedAllocationLabel marks face ∘ retainedAllocationPart marks =
      Sum.elim face face := by
  funext a
  rcases a with p | p
  · change retainedAllocationLabel marks face (retainedCornerPart marks p) = face p
    unfold retainedCornerPart
    split_ifs with hp
    · exact congrArg face (Classical.choose_spec hp)
    · rfl
  · rfl

private theorem retainedCornerPart_inl_iff (marks : Mark → Side)
    (hinj : Function.Injective marks) (p : Side) (r : Mark) :
    retainedCornerPart marks p = .inl r ↔ p = marks r := by
  classical
  unfold retainedCornerPart
  split_ifs with hp
  · have h := Classical.choose_spec hp
    constructor
    · intro he
      exact h.symm.trans (congrArg marks (Sum.inl.inj he))
    · intro he
      exact congrArg Sum.inl (hinj (h.trans he))
  · constructor
    · simp
    · intro he
      exact (hp ⟨r, he.symm⟩).elim

private theorem retainedCornerPart_inr_iff (marks : Mark → Side) (p q : Side) :
    retainedCornerPart marks p = .inr q ↔ p = q ∧ q ∉ Set.range marks := by
  classical
  unfold retainedCornerPart
  split_ifs with hp
  · constructor
    · intro h
      cases h
    · rintro ⟨rfl, h⟩
      exact (h hp).elim
  · constructor
    · intro h
      have hpq := Sum.inr.inj h
      exact ⟨hpq, hpq ▸ hp⟩
    · rintro ⟨rfl, _⟩
      rfl

private def markedRow (marks : Mark → Side) (hinj : Function.Injective marks) (r : Mark) :
    {a : Side ⊕ Side // retainedAllocationPart marks a = .inl r} :=
  ⟨.inl (marks r), (retainedCornerPart_inl_iff marks hinj _ _).2 rfl⟩

private theorem markedRow_unique (marks : Mark → Side) (hinj : Function.Injective marks)
    (r : Mark) (a : {a : Side ⊕ Side // retainedAllocationPart marks a = .inl r}) :
    a = markedRow marks hinj r := by
  rcases a with ⟨p, hp⟩
  rcases p with p | p
  · exact Subtype.ext (congrArg Sum.inl ((retainedCornerPart_inl_iff marks hinj p r).1 hp))
  · cases hp

private def internalRow (marks : Mark → Side) (p : Side) :
    {a : Side ⊕ Side // retainedAllocationPart marks a = .inr p} :=
  ⟨.inr p, retainedAllocationPart_internal marks p⟩

private def unmarkedRow (marks : Mark → Side) (p : Side) (hp : p ∉ Set.range marks) :
    {a : Side ⊕ Side // retainedAllocationPart marks a = .inr p} :=
  ⟨.inl p, (retainedCornerPart_inr_iff marks p p).2 ⟨rfl, hp⟩⟩

private theorem internalRow_ne_unmarkedRow (marks : Mark → Side) (p : Side)
    (hp : p ∉ Set.range marks) : internalRow marks p ≠ unmarkedRow marks p hp := by
  intro h
  have hrow : (Sum.inr p : Side ⊕ Side) = Sum.inl p := congrArg (fun a => a.val) h
  cases hrow

private theorem sideRow_cases (marks : Mark → Side) (p : Side)
    (a : {a : Side ⊕ Side // retainedAllocationPart marks a = .inr p}) :
    a = internalRow marks p ∨ ∃ hp : p ∉ Set.range marks, a = unmarkedRow marks p hp := by
  rcases a with ⟨q, hq⟩
  rcases q with q | q
  · obtain ⟨hpq, hp⟩ := (retainedCornerPart_inr_iff marks q p).1 hq
    exact .inr ⟨hp, Subtype.ext (congrArg Sum.inl hpq)⟩
  · exact .inl (Subtype.ext (congrArg Sum.inr (Sum.inr.inj hq)))

private def sideRowsBool (marks : Mark → Side) (p : Side) (hp : p ∉ Set.range marks) :
    Bool ≃ {a : Side ⊕ Side // retainedAllocationPart marks a = .inr p} where
  toFun b := if b then unmarkedRow marks p hp else internalRow marks p
  invFun a := decide (a = unmarkedRow marks p hp)
  left_inv b := by
    cases b <;> simp [internalRow_ne_unmarkedRow]
  right_inv a := by
    rcases sideRow_cases marks p a with h | ⟨hq, h⟩
    · subst a
      simp [internalRow_ne_unmarkedRow]
    · subst a
      simp

variable [Fintype Edge]

private theorem singleton_univ {α : Type*} [Fintype α] [DecidableEq α]
    (a₀ : α) (h : ∀ a : α, a = a₀) : (Finset.univ : Finset α) = {a₀} := by
  ext a
  simp [h a]

variable {R : Type*} [CommSemiring R]
open PowerSeries

private def cornerRowWeight (c : Side → PowerSeries R) : (Side ⊕ Side) → ℕ → R
  | .inl p, j => coeff j (c p)
  | .inr _, _ => 1

/-- A marked side carries only its chain. Its corner stays a separate factor. -/
def absorbedCorner (marks : Mark → Side) (c : Side → PowerSeries R) (p : Side) :
    PowerSeries R :=
  if p ∈ Set.range marks then 1 else c p

private theorem markedPartWeight_eq (marks : Mark → Side) (hinj : Function.Injective marks)
    (c : Side → PowerSeries R) (r : Mark) (m : ℕ) :
    (∑ g : TotalAllocation {a : Side ⊕ Side // retainedAllocationPart marks a = .inl r} m,
      partAllocationWeight (retainedAllocationPart marks) (cornerRowWeight c) (.inl r) g) =
      coeff m (c (marks r)) := by
  classical
  let row := {a : Side ⊕ Side // retainedAllocationPart marks a = .inl r}
  let factor : row → PowerSeries R := fun _ => c (marks r)
  calc
    _ = ∑ g : TotalAllocation row m, ∏ a : row, coeff (g.val a) (factor a) := by
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.prod_congr rfl
      intro a _
      rw [markedRow_unique marks hinj r a]
      rfl
    _ = coeff m (∏ a : row, factor a) := (coeff_prod_eq_sum_allocations factor m).symm
    _ = _ := by rw [singleton_univ (markedRow marks hinj r) (markedRow_unique marks hinj r),
        Finset.prod_singleton]

private theorem sidePartWeight_eq (marks : Mark → Side) (c : Side → PowerSeries R)
    (p : Side) (m : ℕ) (H : ℕ → R) :
    (∑ g : TotalAllocation {a : Side ⊕ Side // retainedAllocationPart marks a = .inr p} m,
      partAllocationWeight (retainedAllocationPart marks) (cornerRowWeight c) (.inr p) g *
        H (g.val (internalRow marks p))) =
      ∑ i ∈ Finset.range (m + 1), coeff i (absorbedCorner marks c p) * H (m - i) := by
  classical
  let row := {a : Side ⊕ Side // retainedAllocationPart marks a = .inr p}
  let factor (a : row) : PowerSeries R :=
    match a.val with
    | .inl q => c q
    | .inr _ => PowerSeries.mk H
  have hfactor (a : row) (k : ℕ) :
      coeff k (factor a) =
        cornerRowWeight c a.val k * (if a = internalRow marks p then H k else 1) := by
    rcases sideRow_cases marks p a with h | ⟨hq, h⟩
    · subst a
      simp [factor, internalRow, cornerRowWeight]
    · subst a
      rw [if_neg (internalRow_ne_unmarkedRow marks p hq).symm, mul_one]
      rfl
  have hprod : (∏ a : row, factor a) = absorbedCorner marks c p * PowerSeries.mk H := by
    by_cases hp : p ∈ Set.range marks
    · have h (a : row) : a = internalRow marks p := by
        rcases sideRow_cases marks p a with h | ⟨hq, _⟩
        · exact h
        · exact (hq hp).elim
      rw [singleton_univ (internalRow marks p) h, Finset.prod_singleton]
      simp [factor, internalRow, absorbedCorner, hp]
    · rw [← (sideRowsBool marks p hp).prod_comp, Fintype.prod_bool]
      simp [factor, sideRowsBool, unmarkedRow, internalRow, absorbedCorner, hp]
  calc
    _ = ∑ g : TotalAllocation row m, ∏ a : row, coeff (g.val a) (factor a) := by
      apply Finset.sum_congr rfl
      intro g _
      simp only [hfactor, Finset.prod_mul_distrib, partAllocationWeight]
      congr 1
      symm
      rw [Finset.prod_eq_single (internalRow marks p)]
      · exact if_pos rfl
      · intro a _ ha
        exact if_neg ha
      · simp
    _ = coeff m (∏ a : row, factor a) := (coeff_prod_eq_sum_allocations factor m).symm
    _ = _ := by
      rw [hprod, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [PowerSeries.coeff_mk]

private theorem coeff_mul_range (A B : BivariateSeries R) (x y : ℕ) :
    bivariateCoeff x y (A * B) =
      ∑ i ∈ Finset.range (x + 1), ∑ j ∈ Finset.range (y + 1),
        bivariateCoeff i j A * bivariateCoeff (x - i) (y - j) B := by
  simp only [bivariateCoeff, PowerSeries.coeff_mul, map_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ y

/-- The kernel after attaching its two unmarked corner factors. The factors
are the unit series at a side preceded by a marked corner. -/
def absorbedEdgeKernel (marks : Mark → Side) (c : Side → PowerSeries R)
    (kernel : Edge → BivariateSeries R) (e : Edge) : BivariateSeries R :=
  (bivariateUMap (absorbedCorner marks c (e, false)) *
    bivariateVMap (absorbedCorner marks c (e, true))) * kernel e

private theorem edgePartWeight_eq (marks : Mark → Side) (c : Side → PowerSeries R)
    (kernel : Edge → BivariateSeries R) (e : Edge) (x y : ℕ) :
    (∑ g₀ : TotalAllocation {a : Side ⊕ Side //
        retainedAllocationPart marks a = .inr (e, false)} x,
      ∑ g₁ : TotalAllocation {a : Side ⊕ Side //
        retainedAllocationPart marks a = .inr (e, true)} y,
        partAllocationWeight (retainedAllocationPart marks) (cornerRowWeight c) (.inr (e, false)) g₀ *
          partAllocationWeight (retainedAllocationPart marks) (cornerRowWeight c) (.inr (e, true)) g₁ *
          bivariateCoeff (g₀.val (internalRow marks (e, false)))
            (g₁.val (internalRow marks (e, true))) (kernel e)) =
      bivariateCoeff x y (absorbedEdgeKernel marks c kernel e) := by
  let G (p : Side) (m : ℕ) :=
    TotalAllocation {a : Side ⊕ Side // retainedAllocationPart marks a = .inr p} m
  let w (p : Side) {m : ℕ} (g : G p m) :=
    partAllocationWeight (retainedAllocationPart marks) (cornerRowWeight c) (.inr p) g
  let d (p : Side) {m : ℕ} (g : G p m) := g.val (internalRow marks p)
  let c₀ := absorbedCorner marks c (e, false)
  let c₁ := absorbedCorner marks c (e, true)
  let f (i j : ℕ) := bivariateCoeff i j (kernel e)
  change (∑ g₀ : G (e, false) x, ∑ g₁ : G (e, true) y,
    w (e, false) g₀ * w (e, true) g₁ * f (d (e, false) g₀) (d (e, true) g₁)) = _
  have hright (g₀ : G (e, false) x) :
      (∑ g₁ : G (e, true) y, w (e, true) g₁ * f (d (e, false) g₀) (d (e, true) g₁)) =
        ∑ j ∈ Finset.range (y + 1), coeff j c₁ * f (d (e, false) g₀) (y - j) :=
    sidePartWeight_eq marks c (e, true) y (fun k => f (d (e, false) g₀) k)
  have hleft (j : ℕ) :
      (∑ g₀ : G (e, false) x, w (e, false) g₀ * f (d (e, false) g₀) (y - j)) =
        ∑ i ∈ Finset.range (x + 1), coeff i c₀ * f (x - i) (y - j) :=
    sidePartWeight_eq marks c (e, false) x (fun k => f k (y - j))
  simp_rw [mul_assoc, ← Finset.mul_sum, hright, Finset.mul_sum, Finset.sum_comm (s := Finset.univ)]
  unfold absorbedEdgeKernel
  rw [coeff_mul_range, Finset.sum_comm (s := Finset.range (x + 1))]
  simp only [bivariateCoeff_uMap_mul_vMap]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [← mul_left_comm (coeff j c₁), ← Finset.mul_sum, hleft, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = coeff i c₀ * coeff j c₁ * f (x - i) (y - j)
  ac_rfl

/-- The exact face coefficient sum after moving every unmarked corner into
its own side variable and keeping each marked corner separate. -/
theorem sum_absorb_retainedCorners [DecidableEq Face] (marks : Mark → Side)
    (hinj : Function.Injective marks)
    (face : Side → Face) (n : Face → ℕ) (c : Side → PowerSeries R)
    (kernel : Edge → BivariateSeries R) :
    (∑ g : FiberAllocation (Sum.elim face face) n,
      (∏ p : Side, coeff (g.val (.inl p)) (c p)) *
        ∏ e : Edge, bivariateCoeff (g.val (.inr (e, false))) (g.val (.inr (e, true))) (kernel e)) =
      ∑ D : FiberAllocation (retainedAllocationLabel marks face) n,
        (∏ r : Mark, coeff (D.val (.inl r)) (c (marks r))) *
          ∏ e : Edge, bivariateCoeff (D.val (.inr (e, false))) (D.val (.inr (e, true)))
            (absorbedEdgeKernel marks c kernel e) := by
  classical
  have h := sum_fiberAllocations_group_pairs (retainedAllocationPart marks)
    (retainedAllocationLabel marks face) n (cornerRowWeight c)
    (fun e x y => bivariateCoeff x y (kernel e)) Sum.inr (retainedAllocationPart_internal marks)
  rw [retainedAllocationPart_label] at h
  simp only [Fintype.prod_sum_type, cornerRowWeight, Finset.prod_const_one, mul_one] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro D _
  refine congrArg₂ (· * ·) ?_ ?_
  · apply Finset.prod_congr rfl
    intro r _
    exact markedPartWeight_eq marks hinj c r _
  · apply Finset.prod_congr rfl
    intro e _
    exact edgePartWeight_eq marks c kernel e _ _

end
end GinibreProducts.Series.GradedFiniteProducts
