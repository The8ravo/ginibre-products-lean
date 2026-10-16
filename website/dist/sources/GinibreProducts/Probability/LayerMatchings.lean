import GinibreProducts.Probability.WickQuotient
import GinibreProducts.Probability.TraceSlotLayers
import GinibreProducts.Tails.AlternatingCycles
import Mathlib.Logic.Equiv.Fin.Rotate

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

abbrev PreservesLayer (M : PerfectMatching (A × H)) : Prop :=
  ∀ x, (M.partner x).1 = x.1

/-- Glue the independently chosen matching in each layer. -/
def familyMatching (η : A → PerfectMatching H) : PerfectMatching (A × H) where
  partner x := (x.1, (η x.1).partner x.2)
  involutive x := by
    rcases x with ⟨a, x⟩
    exact congrArg (fun z => (a, z)) ((η a).involutive x)
  no_fixed x := by
    intro h
    exact (η x.1).no_fixed x.2 (congrArg Prod.snd h)

theorem familyMatching_preserves (η : A → PerfectMatching H) :
    PreservesLayer (familyMatching η) := fun _ => rfl

/-- Restrict a layer-preserving matching to a particular layer. -/
def restrictLayer (M : PerfectMatching (A × H)) (hM : PreservesLayer M)
    (a : A) : PerfectMatching H where
  partner x := (M.partner (a, x)).2
  involutive x := by
    have hp : (a, (M.partner (a, x)).2) = M.partner (a, x) :=
      Prod.ext (hM (a, x)).symm rfl
    change (M.partner (a, (M.partner (a, x)).2)).2 = x
    rw [hp, M.involutive]
  no_fixed x := by
    intro hx
    exact M.no_fixed (a, x) (Prod.ext (hM (a, x)) hx)

/-- A genuine restriction/gluing equivalence, with no count identity assumed. -/
def independentLayersEquiv :
    {M : PerfectMatching (A × H) // PreservesLayer M} ≃
      (A → PerfectMatching H) where
  toFun M := restrictLayer M.val M.property
  invFun η := ⟨familyMatching η, familyMatching_preserves η⟩
  left_inv M := by
    apply Subtype.ext
    apply perfectMatching_ext
    rintro ⟨a, x⟩
    exact Prod.ext (M.property (a, x)).symm rfl
  right_inv η := by
    funext a
    apply perfectMatching_ext
    intro x
    rfl

/-- Transport color preservation to the first coordinate of a product. -/
def colorProductMatchingEquiv (e : S ≃ A × H) :
    {M : PerfectMatching S // WickQuotient.ColorCompatible (fun t => (e t).1) M} ≃
      {M : PerfectMatching (A × H) // PreservesLayer M} where
  toFun M := ⟨transportMatching e M.val, by
    intro z
    change (e (M.val.partner (e.symm z))).1 = z.1
    have hc := M.property (e.symm z)
    change (e (e.symm z)).1 = (e (M.val.partner (e.symm z))).1 at hc
    simpa only [e.apply_symm_apply] using hc.symm⟩
  invFun M := ⟨transportMatching e.symm M.val, by
    intro t
    change (e t).1 = (e (e.symm (M.val.partner (e t)))).1
    rw [e.apply_symm_apply, M.property (e t)]⟩
  left_inv M := Subtype.ext (transportMatching_symm_transport e M.val)
  right_inv M := Subtype.ext (transportMatching_transport_symm e M.val)

def colorIndependentLayersEquiv (e : S ≃ A × H) :
    {M : PerfectMatching S // WickQuotient.ColorCompatible (fun t => (e t).1) M} ≃
      (A → PerfectMatching H) :=
  (colorProductMatchingEquiv e).trans independentLayersEquiv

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
      WickQuotient.ColorCompatible (fun t => (TraceExpansion.traceSlotLayersEquiv K n t).1) M} where
  toFun M := ⟨M.val, fun t => by
    simpa only [TraceExpansion.traceSlotLayersEquiv_color] using M.property t⟩
  invFun M := ⟨M.val, fun t => by
    simpa only [TraceExpansion.traceSlotLayersEquiv_color] using M.property t⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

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

@[simp] theorem actualFiniteMatchingChain_lower {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : {M : PerfectMatching (TraceExpansion.MixedTraceSlots K n) //
      WickQuotient.traceColorCompatible K n M}) (t : Fin (∑ j, n j)) :
    (actualFiniteMatchingChain K n M 0).partner (t, true) = (finiteFactorNext n t, false) := by
  simp [actualFiniteMatchingChain, actualMatchingChain, matchingChain_zero,
    transportMatching, signedFactorLabelsEquiv, lowerBoundaryMatching, finiteFactorNext]

@[simp] theorem actualFiniteMatchingChain_upper {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : {M : PerfectMatching (TraceExpansion.MixedTraceSlots K n) //
      WickQuotient.traceColorCompatible K n M}) (t : Fin (∑ j, n j)) :
    (actualFiniteMatchingChain K n M (Fin.last (K + 1))).partner (t, false) = (t, true) := by
  simp [actualFiniteMatchingChain, actualMatchingChain, matchingChain_last,
    transportMatching, signedFactorLabelsEquiv, upperBoundaryMatching]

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

theorem related_iff (u v : Fin (K + 1) × H) :
    (endpointSetoid η).r u v ↔
      u.1 = v.1 ∧ Tails.AlternatingRelated (η u.1.castSucc) (η u.1.succ) u.2 v.2 := by
  constructor
  · intro h
    induction h with
    | rel u v h => exact ⟨h.1, Relation.EqvGen.rel _ _ h.2⟩
    | refl u => exact ⟨rfl, Relation.EqvGen.refl _⟩
    | symm u v _ ih =>
        rcases u with ⟨a, x⟩
        rcases v with ⟨b, y⟩
        obtain ⟨h, hxy⟩ := ih
        cases h
        exact ⟨rfl, Relation.EqvGen.symm _ _ hxy⟩
    | trans u v w _ _ ih₁ ih₂ =>
        rcases u with ⟨a, x⟩
        rcases v with ⟨b, y⟩
        rcases w with ⟨c, z⟩
        obtain ⟨h₁, hxy⟩ := ih₁
        obtain ⟨h₂, hyz⟩ := ih₂
        cases h₁
        cases h₂
        exact ⟨rfl, Relation.EqvGen.trans _ _ _ hxy hyz⟩
  · rcases u with ⟨a, x⟩
    rcases v with ⟨b, y⟩
    rintro ⟨hab, h⟩
    cases hab
    change Tails.AlternatingRelated (η a.castSucc) (η a.succ) x y at h
    induction h with
    | rel x y h => exact Relation.EqvGen.rel _ _ ⟨rfl, h⟩
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Vertex classes in a layered chain are precisely adjacent alternating
components, with their layer retained. -/
def vertexEquiv : Vertex η ≃
    (Σ a : Fin (K + 1), Tails.AlternatingComponent (η a.castSucc) (η a.succ)) where
  toFun := Quotient.lift
    (fun u => ⟨u.1, Quotient.mk _ u.2⟩)
    (by
      intro u v h
      obtain ⟨hab, hxy⟩ := (related_iff η u v).mp h
      rcases u with ⟨a, x⟩
      rcases v with ⟨b, y⟩
      cases hab
      exact congrArg (Sigma.mk a) (Quotient.sound hxy))
  invFun q :=
    Quotient.lift (fun x => Quotient.mk _ (q.1, x))
      (by intro x y h; exact Quotient.sound ((related_iff η _ _).mpr ⟨rfl, h⟩)) q.2
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ u => rfl
  right_inv q := by
    rcases q with ⟨a, q⟩
    induction q using Quotient.inductionOn with
    | _ x => rfl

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
