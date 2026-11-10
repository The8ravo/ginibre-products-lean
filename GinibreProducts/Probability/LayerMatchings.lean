import GinibreProducts.Probability.WickQuotient
import GinibreProducts.Probability.TraceSlotLayers
import GinibreProducts.Tails.AlternatingCycles
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Setoid.Basic

/-! # Independent real matchings in successive matrix layers

This module separates a color-preserving real matching into its layer
matchings.  The two boundary matchings encode the cyclic face continuation
and the turn at the top layer.  The quotient for an abstract layered chain
is the disjoint union of its adjacent alternating components.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Probability.LayerMatchings
noncomputable section
open WickMatching

variable {A H S : Type*}

/-- A fibre of the layer coordinate, indexed by the common slot type. -/
private def layerFiberEquiv (e : S ≃ A × H) (a : A) :
    {t : S // (e t).1 = a} ≃ H where
  toFun t := (e t).2
  invFun h := ⟨e.symm (a, h), congrArg Prod.fst (e.apply_symm_apply (a, h))⟩
  left_inv t := by
    apply Subtype.ext
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext t.property.symm rfl
  right_inv h := congrArg Prod.snd (e.apply_symm_apply (a, h))

/-- Restrict a colour-compatible matching to each fibre of its layer coordinate. -/
def colorIndependentLayersEquiv (e : S ≃ A × H) :
    {M : PerfectMatching S // WickQuotient.ColorCompatible (fun t => (e t).1) M} ≃
      (A → PerfectMatching H) :=
  (Equiv.subtypeEquivRight (fun _ => forall_congr' (fun _ => eq_comm))).trans
    ((coordinateMatchingEquiv (fun t => (e t).1)).trans
      (Equiv.piCongrRight (fun a => perfectMatchingCongr (layerFiberEquiv e a))))

private theorem colorIndependentLayersEquiv_apply_partner (e : S ≃ A × H)
    (M : {M : PerfectMatching S // WickQuotient.ColorCompatible (fun t => (e t).1) M})
    (a : A) (h : H) :
    (colorIndependentLayersEquiv e M a).partner h =
      (e (M.val.partner (e.symm (a, h)))).2 := rfl

private theorem colorIndependentLayersEquiv_symm_partner (e : S ≃ A × H)
    (F : A → PerfectMatching H) (t : S) :
    ((colorIndependentLayersEquiv e).symm F).val.partner t =
      e.symm ((e t).1, (F (e t).1).partner (e t).2) := rfl

/-- At the upper turn, the two signs of the same factor are joined. -/
def upperBoundaryMatching : PerfectMatching (H × Bool) where
  partner x := (x.1, !x.2)
  involutive x := by cases x with | mk t b => cases b <;> rfl
  no_fixed x := by
    rcases x with ⟨t, b⟩
    intro h
    have hb := congrArg Prod.snd h
    cases b <;> simp at hb

/-- At the lower turn, a minus endpoint continues to the next factor on
its face; a plus endpoint continues backwards. -/
def lowerBoundaryMatching (γ : Equiv.Perm H) : PerfectMatching (H × Bool) where
  partner x := if x.2 then (γ x.1, false) else (γ.symm x.1, true)
  involutive x := by
    rcases x with ⟨t, b⟩
    cases b <;> simp
  no_fixed x := by
    rcases x with ⟨t, b⟩
    intro h
    have hb := congrArg Prod.snd h
    cases b <;> simp_all

@[simp] theorem lowerBoundaryMatching_minus (γ : Equiv.Perm H) (t : H) :
    (lowerBoundaryMatching γ).partner (t, true) = (γ t, false) := rfl

@[simp] theorem lowerBoundaryMatching_plus (γ : Equiv.Perm H) (t : H) :
    (lowerBoundaryMatching γ).partner (t, false) = (γ.symm t, true) := rfl

@[simp] theorem upperBoundaryMatching_plus (t : H) :
    (upperBoundaryMatching : PerfectMatching (H × Bool)).partner (t, false) = (t, true) := rfl

theorem transport_upperBoundaryMatching {T : Type*} (e : H ≃ T) :
    transportMatching (Equiv.prodCongr e (Equiv.refl Bool))
      (upperBoundaryMatching : PerfectMatching (H × Bool)) = upperBoundaryMatching := by
  apply perfectMatching_ext
  rintro ⟨t, b⟩
  cases b <;> simp [transportMatching, upperBoundaryMatching]

theorem transport_lowerBoundaryMatching {T : Type*} (e : H ≃ T) (γ : Equiv.Perm H) :
    transportMatching (Equiv.prodCongr e (Equiv.refl Bool)) (lowerBoundaryMatching γ) =
      lowerBoundaryMatching ((e.symm.trans γ).trans e) := by
  apply perfectMatching_ext
  rintro ⟨t, b⟩
  cases b <;> simp [transportMatching, lowerBoundaryMatching]

/-- Insert the independent matrix-layer matchings between the prescribed
cyclic lower boundary and the upper turn matching. -/
def matchingChain {K : ℕ} (γ : Equiv.Perm H)
    (η : Fin K → PerfectMatching (H × Bool)) :
    Fin (K + 2) → PerfectMatching (H × Bool) :=
  Fin.cons (lowerBoundaryMatching γ) (Fin.snoc η upperBoundaryMatching)

@[simp] theorem matchingChain_zero {K : ℕ} (γ : Equiv.Perm H)
    (η : Fin K → PerfectMatching (H × Bool)) :
    matchingChain γ η 0 = lowerBoundaryMatching γ := rfl

@[simp] theorem matchingChain_last {K : ℕ} (γ : Equiv.Perm H)
    (η : Fin K → PerfectMatching (H × Bool)) :
    matchingChain γ η (Fin.last (K + 1)) = upperBoundaryMatching := by
  simp [matchingChain, Fin.cons_last]

@[simp] theorem matchingChain_middle {K : ℕ} (γ : Equiv.Perm H)
    (η : Fin K → PerfectMatching (H × Bool)) (a : Fin K) :
    matchingChain γ η a.succ.castSucc = η a := by
  simp [matchingChain, Fin.castSucc_succ]

/-- Factors are labelled face by face before any matrix layer is chosen. -/
abbrev TraceFactors {s : ℕ} (n : Fin s → ℕ) := Σ j : Fin s, Fin (n j)

def factorNext {s : ℕ} (n : Fin s → ℕ) : Equiv.Perm (TraceFactors n) :=
  Equiv.sigmaCongrRight (fun j => finRotate (n j))

theorem card_traceFactors {s : ℕ} (n : Fin s → ℕ) :
    Fintype.card (TraceFactors n) = ∑ j, n j := by
  simp only [TraceFactors, Fintype.card_sigma, Fintype.card_fin]

def traceFactorLabelsEquiv {s : ℕ} (n : Fin s → ℕ) :
    TraceFactors n ≃ Fin (∑ j, n j) :=
  (Fintype.equivFin (TraceFactors n)).trans (finCongr (card_traceFactors n))

/-- The explicit word-position equivalence preserves the color constraint
of the original Gaussian Wick expansion. -/
def actualColorProductEquiv {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    {M : PerfectMatching (TraceExpansion.MixedTraceSlots K n) //
      WickQuotient.traceColorCompatible K n M} ≃
    {M : PerfectMatching (TraceExpansion.MixedTraceSlots K n) //
      WickQuotient.ColorCompatible (fun t => (TraceExpansion.traceSlotLayersEquiv K n t).1) M} :=
  Equiv.subtypeEquivRight (fun _ => by
    simp only [WickQuotient.traceColorCompatible, WickQuotient.ColorCompatible,
      TraceExpansion.traceSlotLayersEquiv_color])

/-- The actual color-compatible real Wick matching is equivalent to one
independently chosen perfect matching on the signed factors in each layer. -/
def actualLayerMatchingsEquiv {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    {M : PerfectMatching (TraceExpansion.MixedTraceSlots K n) //
      WickQuotient.traceColorCompatible K n M} ≃
      (Fin K → PerfectMatching (TraceFactors n × Bool)) :=
  (actualColorProductEquiv K n).trans
    (colorIndependentLayersEquiv (TraceExpansion.traceSlotLayersEquiv K n))

def actualMatchingChain {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : {M : PerfectMatching (TraceExpansion.MixedTraceSlots K n) //
      WickQuotient.traceColorCompatible K n M}) :
    Fin (K + 2) → PerfectMatching (TraceFactors n × Bool) :=
  matchingChain (factorNext n) (actualLayerMatchingsEquiv K n M)

theorem actualLayerMatching_partner {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : {M : PerfectMatching (TraceExpansion.MixedTraceSlots K n) //
      WickQuotient.traceColorCompatible K n M})
    (a : Fin K) (h : TraceFactors n × Bool) :
    M.val.partner ((TraceExpansion.traceSlotLayersEquiv K n).symm (a, h)) =
      (TraceExpansion.traceSlotLayersEquiv K n).symm
        (a, (actualLayerMatchingsEquiv K n M a).partner h) := by
  apply (TraceExpansion.traceSlotLayersEquiv K n).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · have hc := M.property ((TraceExpansion.traceSlotLayersEquiv K n).symm (a, h))
    rw [← TraceExpansion.traceSlotLayersEquiv_color,
      ← TraceExpansion.traceSlotLayersEquiv_color, Equiv.apply_symm_apply] at hc
    exact hc.symm
  · rfl

def signedFactorLabelsEquiv {s : ℕ} (n : Fin s → ℕ) :
    (TraceFactors n × Bool) ≃ (Fin (∑ j, n j) × Bool) :=
  Equiv.prodCongr (traceFactorLabelsEquiv n) (Equiv.refl Bool)

/-- The per-layer matching equivalence on exactly `2p` endpoints, indexed
by `Fin p × Bool`, where `p` is the sum of the trace powers. -/
def actualFiniteLayerMatchingsEquiv {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    {M : PerfectMatching (TraceExpansion.MixedTraceSlots K n) //
      WickQuotient.traceColorCompatible K n M} ≃
      (Fin K → PerfectMatching (Fin (∑ j, n j) × Bool)) :=
  (actualLayerMatchingsEquiv K n).trans
    (Equiv.piCongrRight (fun _ => perfectMatchingCongr (signedFactorLabelsEquiv n)))

def finiteFactorNext {s : ℕ} (n : Fin s → ℕ) : Equiv.Perm (Fin (∑ j, n j)) :=
  ((traceFactorLabelsEquiv n).symm.trans (factorNext n)).trans (traceFactorLabelsEquiv n)

def actualFiniteMatchingChain {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : {M : PerfectMatching (TraceExpansion.MixedTraceSlots K n) //
      WickQuotient.traceColorCompatible K n M})
    (a : Fin (K + 2)) : PerfectMatching (Fin (∑ j, n j) × Bool) :=
  transportMatching (signedFactorLabelsEquiv n) (actualMatchingChain K n M a)

@[simp] theorem actualFiniteMatchingChain_middle {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : {M : PerfectMatching (TraceExpansion.MixedTraceSlots K n) //
      WickQuotient.traceColorCompatible K n M}) (a : Fin K) :
    actualFiniteMatchingChain K n M a.succ.castSucc =
      actualFiniteLayerMatchingsEquiv K n M a := by
  simp only [actualFiniteMatchingChain, actualMatchingChain, matchingChain_middle]
  rfl

theorem actualFiniteMatchingChain_eq {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : {M : PerfectMatching (TraceExpansion.MixedTraceSlots K n) //
      WickQuotient.traceColorCompatible K n M}) :
    actualFiniteMatchingChain K n M =
      matchingChain (finiteFactorNext n) (actualFiniteLayerMatchingsEquiv K n M) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [actualFiniteMatchingChain, actualMatchingChain, matchingChain_zero,
      signedFactorLabelsEquiv, finiteFactorNext, transport_lowerBoundaryMatching]
  · refine Fin.lastCases ?_ (fun a => ?_) j
    · simp only [Fin.succ_last, actualFiniteMatchingChain, actualMatchingChain,
        matchingChain_last, signedFactorLabelsEquiv, transport_upperBoundaryMatching]
    · simp only [Fin.succ_castSucc, actualFiniteMatchingChain_middle, matchingChain_middle]

namespace LayerQuotient

variable {K : ℕ} (η : Fin (K + 2) → PerfectMatching H)

def Step (u v : Fin (K + 1) × H) : Prop :=
  u.1 = v.1 ∧ Tails.AlternatingStep (η u.1.castSucc) (η u.1.succ) u.2 v.2

def endpointSetoid : Setoid (Fin (K + 1) × H) := Relation.EqvGen.setoid (Step η)

abbrev Vertex := Quotient (endpointSetoid η)

/-- The generated endpoint relation is the kernel of the adjacent-component map. -/
def vertexEquiv : Vertex η ≃
    (Σ a : Fin (K + 1), Tails.AlternatingComponent (η a.castSucc) (η a.succ)) := by
  let component (u : Fin (K + 1) × H) :
      Σ a : Fin (K + 1), Tails.AlternatingComponent (η a.castSucc) (η a.succ) :=
    ⟨u.1, Quotient.mk _ u.2⟩
  have hle : endpointSetoid η ≤ Setoid.ker component := by
    apply Setoid.eqvGen_le
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨hab, hxy⟩
    cases hab
    exact congrArg (Sigma.mk a) (Quotient.sound (Relation.EqvGen.rel _ _ hxy))
  have hker : ∀ u v, (endpointSetoid η).r u v ↔ (Setoid.ker component).r u v := by
    rintro ⟨a, x⟩ ⟨b, y⟩
    refine ⟨Setoid.le_def.mp hle, ?_⟩
    intro h
    have hab : a = b := congrArg Sigma.fst h
    cases hab
    have hxy : Tails.AlternatingRelated (η a.castSucc) (η a.succ) x y := by
      apply @Quotient.exact H (Tails.alternatingSetoid (η a.castSucc) (η a.succ)) x y
      exact sigma_mk_injective (β := fun i : Fin (K + 1) =>
        Tails.AlternatingComponent (η i.castSucc) (η i.succ)) h
    let lift : Quot (Tails.AlternatingStep (η a.castSucc) (η a.succ)) → Quot (Step η) :=
      Quot.map (fun z => (a, z)) (fun {_ _} hz => ⟨rfl, hz⟩)
    exact Quot.eqvGen_exact (congrArg lift (Quot.eqvGen_sound hxy))
  have hsurj : Function.Surjective component := by
    rintro ⟨a, q⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨(a, x), rfl⟩
  exact (Quotient.congrRight hker).trans (Setoid.quotientKerEquivOfSurjective component hsurj)

theorem vertexCount_eq [Finite H] :
    Nat.card (Vertex η) =
      ∑ a : Fin (K + 1), Tails.alternatingCycleCount (η a.castSucc) (η a.succ) := by
  letI (a : Fin (K + 1)) :
      Finite (Tails.AlternatingComponent (η a.castSucc) (η a.succ)) :=
    inferInstanceAs (Finite (Quotient (Tails.alternatingSetoid (η a.castSucc) (η a.succ))))
  rw [Nat.card_congr (vertexEquiv η), Nat.card_sigma]
  rfl

/-- The exact distance/defect identity in integers also covers the tree
and cycle defects, before any nonnegative-defect tail restriction. -/
theorem sum_distance_eq_defect [Fintype H] (p : ℕ) (hcard : Fintype.card H = 2 * p) :
    (∑ a : Fin (K + 1),
      ((p - Tails.alternatingCycleCount (η a.castSucc) (η a.succ) : ℕ) : ℤ)) =
      (p : ℤ) + ((K * p : ℕ) - (Nat.card (Vertex η) : ℤ)) := by
  have hle (a : Fin (K + 1)) :
      Tails.alternatingCycleCount (η a.castSucc) (η a.succ) ≤ p :=
    Tails.alternatingCycleCount_le_pairs _ _ p hcard
  have hcast (a : Fin (K + 1)) :
      ((p - Tails.alternatingCycleCount (η a.castSucc) (η a.succ) : ℕ) : ℤ) =
        (p : ℤ) - (Tails.alternatingCycleCount (η a.castSucc) (η a.succ) : ℤ) :=
    Nat.cast_sub (hle a)
  simp_rw [hcast]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [vertexCount_eq]
  push_cast
  ring

end LayerQuotient
end
end GinibreProducts.Probability.LayerMatchings
