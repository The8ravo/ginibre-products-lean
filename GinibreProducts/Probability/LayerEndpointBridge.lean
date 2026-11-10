import GinibreProducts.Probability.WickQuotient
import GinibreProducts.Probability.TraceSlotLayers
import GinibreProducts.Tails.AlternatingCycles
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Setoid.Basic
import GinibreProducts.Ribbon.TraceVertexEquiv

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
    {t : S // (e t).1 = a} ≃ H := by
  letI : Unique {b : A // b = a} := ⟨⟨⟨a, rfl⟩⟩, fun b => Subtype.ext b.property⟩
  exact (e.subtypeEquivOfSubtype (p := fun b => b.1 = a)).trans
    ((@Equiv.prodSubtypeFstEquivSubtypeProd A H (fun b => b = a)).trans
      (Equiv.uniqueProd H {b : A // b = a}))

/-- Restrict a colour-compatible matching to each fibre of its layer coordinate. -/
def colorIndependentLayersEquiv (e : S ≃ A × H) :
    {M : PerfectMatching S // WickQuotient.ColorCompatible (fun t => (e t).1) M} ≃
      (A → PerfectMatching H) :=
  (Equiv.subtypeEquivRight (fun _ => forall_congr' (fun _ => eq_comm))).trans
    ((coordinateMatchingEquiv (fun t => (e t).1)).trans
      (Equiv.piCongrRight (fun a => perfectMatchingCongr (layerFiberEquiv e a))))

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

def actualFiniteMatchingChain {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : {M : PerfectMatching (TraceExpansion.MixedTraceSlots K n) //
      WickQuotient.traceColorCompatible K n M})
    (a : Fin (K + 2)) : PerfectMatching (Fin (∑ j, n j) × Bool) :=
  transportMatching (signedFactorLabelsEquiv n) (actualMatchingChain K n M a)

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
  have hcast (a : Fin (K + 1)) :
      ((p - Tails.alternatingCycleCount (η a.castSucc) (η a.succ) : ℕ) : ℤ) = _ :=
    Nat.cast_sub (Tails.alternatingCycleCount_le_pairs _ _ p hcard)
  simp_rw [hcast]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [vertexCount_eq]
  push_cast
  ring

end LayerQuotient
end
end GinibreProducts.Probability.LayerMatchings

/-! In layer coordinates, crossing a Wick strip changes the matching endpoint,
and crossing a polygon corner changes coordinates only at the two turns. -/

namespace GinibreProducts.Probability.LayerMatchings
noncomputable section
open TraceExpansion Ribbon

section Flags
variable {s : ℕ} (k : ℕ) (n : Fin s → ℕ)

private abbrev H := TraceFactors n × Bool
private abbrev Slot := MixedTraceSlots (k + 1) n
private abbrev Flag := Slot k n × Bool
private abbrev LayerFlag := Fin (k + 2) × H n

private abbrev slot (a : Fin (k + 1)) (h : H n) : Slot k n :=
  (traceSlotLayersEquiv (k + 1) n).symm (a, h)

private abbrev row (a : Fin (k + 1)) (h : H n) : Flag k n := (slot k n a h, h.2)
private abbrev col (a : Fin (k + 1)) (h : H n) : Flag k n := (slot k n a h, !h.2)

private theorem rowFlag_slot (a : Fin (k + 1)) (h : H n) :
    rowFlag (k + 1) n (slot k n a h) = row k n a h := by
  rcases h with ⟨⟨j, q⟩, b⟩
  simp [rowFlag, traceTranspose]

private theorem colFlag_slot (a : Fin (k + 1)) (h : H n) :
    colFlag (k + 1) n (slot k n a h) = col k n a h := by
  rcases h with ⟨⟨j, q⟩, b⟩
  simp [colFlag, traceTranspose]

/-- Test the cyclic successor using the ordinary index on a face. -/
private theorem traceNext_of_val {j : Fin s}
    (a b : Fin (traceLetters (k + 1) (n j)).length)
    (h : (a.val + 1) % (traceLetters (k + 1) (n j)).length = b.val) :
    traceNext (k + 1) n (toLex ⟨j, a⟩) = toLex ⟨j, b⟩ := by
  letI := a.neZero
  rw [traceNext_apply]
  apply congrArg (fun i => (toLex ⟨j, i⟩ : Slot k n))
  exact Fin.ext (by simpa only [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod] using h)

private theorem traceNext_of_succ {j : Fin s}
    (a b : Fin (traceLetters (k + 1) (n j)).length) (h : a.val + 1 = b.val) :
    traceNext (k + 1) n (toLex ⟨j, a⟩) = toLex ⟨j, b⟩ :=
  traceNext_of_val k n a b (by rw [h, Nat.mod_eq_of_lt b.isLt])

private theorem next_inside (a : Fin k) (t : TraceFactors n) :
    traceNext (k + 1) n (slot k n a.castSucc (t, false)) =
      slot k n a.succ (t, false) ∧
    traceNext (k + 1) n (slot k n a.succ (t, true)) =
      slot k n a.castSucc (t, true) := by
  rcases t with ⟨j, q⟩
  constructor
  · refine traceNext_of_succ k n
      (traceBlockSlotEquiv (k + 1) (n j) (q, a.castSucc, false))
      (traceBlockSlotEquiv (k + 1) (n j) (q, a.succ, false)) ?_
    simp [traceBlockSlotEquiv_val, Nat.add_assoc]
  · refine traceNext_of_succ k n
      (traceBlockSlotEquiv (k + 1) (n j) (q, a.succ, true))
      (traceBlockSlotEquiv (k + 1) (n j) (q, a.castSucc, true)) ?_
    simp [traceBlockSlotEquiv_val]
    omega

private theorem next_top (t : TraceFactors n) :
    traceNext (k + 1) n (slot k n (Fin.last k) (t, false)) =
      slot k n (Fin.last k) (t, true) := by
  rcases t with ⟨j, q⟩
  refine traceNext_of_succ k n
    (traceBlockSlotEquiv (k + 1) (n j) (q, Fin.last k, false))
    (traceBlockSlotEquiv (k + 1) (n j) (q, Fin.last k, true)) ?_
  simp [traceBlockSlotEquiv_val]
  omega

private theorem next_bottom (t : TraceFactors n) :
    traceNext (k + 1) n (slot k n 0 (t, true)) =
      slot k n 0 (factorNext n t, false) := by
  rcases t with ⟨j, q⟩
  refine traceNext_of_val k n
    (traceBlockSlotEquiv (k + 1) (n j) (q, 0, true))
    (traceBlockSlotEquiv (k + 1) (n j) (finRotate (n j) q, 0, false)) ?_
  letI := q.neZero
  simp only [traceBlockSlotEquiv_val, Fin.val_zero, Nat.sub_zero, if_true,
    Bool.false_eq_true, if_false, add_zero, length_traceLetters, finRotate_apply,
    Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rw [show 2 * (k + 1) * q.val + (2 * (k + 1) - 1) + 1 =
    2 * (k + 1) * (q.val + 1) by
      rw [Nat.mul_add (2 * (k + 1)) q.val 1, Nat.mul_one]
      omega, Nat.mul_mod_mul_left]

variable
  (M : {M : PerfectMatching (Slot k n) // WickQuotient.traceColorCompatible (k + 1) n M})

private abbrev flagSetoid := (traceFlagMap (k + 1) n M.val).vertexSetoid
private abbrev layerSetoid := LayerQuotient.endpointSetoid (actualMatchingChain (k + 1) n M)
private abbrev layerPartner (a : Fin (k + 1)) (h : H n) : H n :=
  (actualLayerMatchingsEquiv (k + 1) n M a).partner h

private theorem adjacent (t : Slot k n) :
    (flagSetoid k n M).r (t, true) (traceNext (k + 1) n t, false) := by
  simpa only [traceFlagMap_r1, SignedPairing.around_end] using
    (traceFlagMap (k + 1) n M.val).vertex_r1 (t, true)

private theorem around_inside (a : Fin k) (h : H n) :
    (flagSetoid k n M).r (col k n a.castSucc h) (row k n a.succ h) := by
  rcases h with ⟨t, b⟩
  cases b
  · simpa only [row, col, Bool.not_false, (next_inside k n a t).1] using adjacent k n M (slot k n a.castSucc (t, false))
  · exact (flagSetoid k n M).symm (by
      simpa only [row, col, Bool.not_true, (next_inside k n a t).2] using adjacent k n M (slot k n a.succ (t, true)))

private theorem around_top (t : TraceFactors n) :
    (flagSetoid k n M).r (col k n (Fin.last k) (t, false)) (col k n (Fin.last k) (t, true)) := by
  simpa only [col, Bool.not_false, Bool.not_true, next_top] using adjacent k n M (slot k n (Fin.last k) (t, false))

private theorem around_bottom (t : TraceFactors n) :
    (flagSetoid k n M).r (row k n 0 (t, true)) (row k n 0 (factorNext n t, false)) := by
  simpa only [next_bottom] using adjacent k n M (slot k n 0 (t, true))

private def project (f : Flag k n) : LayerFlag k n :=
  let (a, h) := traceSlotLayersEquiv (k + 1) n f.1
  (if f.2 = h.2 then a.castSucc else a.succ, h)

@[simp] private theorem project_row (a : Fin (k + 1)) (h : H n) :
    project k n (row k n a h) = (a.castSucc, h) := by simp [project]

@[simp] private theorem project_col (a : Fin (k + 1)) (h : H n) :
    project k n (col k n a h) = (a.succ, h) := by
  rcases h with ⟨t, b⟩
  cases b <;> simp [project]

private def chooseFlag (x : LayerFlag k n) : Flag k n :=
  Fin.cases (row k n 0 x.2) (fun a => col k n a x.2) x.1

@[simp] private theorem chooseFlag_zero (h : H n) :
    chooseFlag k n (0, h) = row k n 0 h := rfl

@[simp] private theorem chooseFlag_succ (a : Fin (k + 1)) (h : H n) :
    chooseFlag k n (a.succ, h) = col k n a h := by simp [chooseFlag]

private theorem chooseFlag_row (a : Fin (k + 1)) (h : H n) :
    (flagSetoid k n M).r (chooseFlag k n (a.castSucc, h)) (row k n a h) := by
  refine Fin.cases ?_ (fun b => ?_) a
  · exact (flagSetoid k n M).refl _
  · simpa only [← Fin.succ_castSucc, chooseFlag_succ] using around_inside k n M b h

private theorem row_across (a : Fin (k + 1)) (h : H n) :
    (traceFlagMap (k + 1) n M.val).r2 (row k n a h) =
      row k n a (layerPartner k n M a h) := by
  rw [← rowFlag_slot, traceFlagMap_r2, rowFlag_across, actualLayerMatching_partner, rowFlag_slot]

private theorem col_across (a : Fin (k + 1)) (h : H n) :
    (traceFlagMap (k + 1) n M.val).r2 (col k n a h) =
      col k n a (layerPartner k n M a h) := by
  rw [← colFlag_slot, traceFlagMap_r2, colFlag_across, actualLayerMatching_partner, colFlag_slot]

private theorem layer_left (a : Fin (k + 2)) (h : H n) :
    (layerSetoid k n M).r (a, h)
      (a, ((actualMatchingChain (k + 1) n M) a.castSucc).partner h) :=
  Relation.EqvGen.rel _ _ ⟨rfl, Or.inl rfl⟩

private theorem layer_right (a : Fin (k + 2)) (h : H n) :
    (layerSetoid k n M).r (a, h)
      (a, ((actualMatchingChain (k + 1) n M) a.succ).partner h) :=
  Relation.EqvGen.rel _ _ ⟨rfl, Or.inr rfl⟩

private theorem project_adjacent (t : Slot k n) :
    (layerSetoid k n M).r (project k n (t, true))
      (project k n (traceNext (k + 1) n t, false)) := by
  obtain ⟨⟨a, ⟨u, b⟩⟩, rfl⟩ := (traceSlotLayersEquiv (k + 1) n).symm.surjective t
  cases b
  · refine Fin.lastCases ?_ (fun i => ?_) a
    · rw [next_top]
      change (layerSetoid k n M).r (project k n (col k n (Fin.last k) (u, false)))
        (project k n (col k n (Fin.last k) (u, true)))
      simpa only [project_col, Fin.succ_last, actualMatchingChain, matchingChain_last,
        upperBoundaryMatching_plus] using layer_right k n M (Fin.last (k + 1)) (u, false)
    · rw [(next_inside k n i u).1]
      change (layerSetoid k n M).r (project k n (col k n i.castSucc (u, false)))
        (project k n (row k n i.succ (u, false)))
      rw [project_col, project_row, Fin.succ_castSucc]
  · refine Fin.cases ?_ (fun i => ?_) a
    · rw [next_bottom]
      change (layerSetoid k n M).r (project k n (row k n 0 (u, true)))
        (project k n (row k n 0 (factorNext n u, false)))
      simpa only [project_row, Fin.castSucc_zero, actualMatchingChain, matchingChain_zero,
        lowerBoundaryMatching_minus] using layer_left k n M 0 (u, true)
    · rw [(next_inside k n i u).2]
      change (layerSetoid k n M).r (project k n (row k n i.succ (u, true)))
        (project k n (col k n i.castSucc (u, true)))
      rw [project_row, project_col, Fin.succ_castSucc]

private theorem project_respects :
    flagSetoid k n M ≤ Setoid.comap (project k n) (layerSetoid k n M) := by
  apply Setoid.eqvGen_le
  intro f g h
  change (layerSetoid k n M).r (project k n f) (project k n g)
  rcases h with rfl | rfl
  · rcases f with ⟨t, b⟩
    cases b
    · simpa only [traceFlagMap_r1, SignedPairing.around_start, Equiv.apply_symm_apply] using
        (layerSetoid k n M).symm (project_adjacent k n M ((traceNext (k + 1) n).symm t))
    · exact project_adjacent k n M t
  · obtain ⟨⟨a, h⟩, ht⟩ := (traceSlotLayersEquiv (k + 1) n).symm.surjective f.1
    rcases flag_eq_row_or_col (k + 1) n f with hf | hf
    · rw [hf, ← ht, rowFlag_slot, row_across]
      simpa only [project_row, Fin.succ_castSucc, actualMatchingChain, matchingChain_middle]
        using layer_right k n M a.castSucc h
    · rw [hf, ← ht, colFlag_slot, col_across]
      simpa only [project_col, actualMatchingChain, matchingChain_middle]
        using layer_left k n M a.succ h

private theorem chooseFlag_respects :
    layerSetoid k n M ≤ Setoid.comap (chooseFlag k n) (flagSetoid k n M) := by
  apply Setoid.eqvGen_le
  rintro ⟨a, h⟩ ⟨b, g⟩ ⟨hab, he⟩
  cases hab
  change (flagSetoid k n M).r (chooseFlag k n (a, h)) (chooseFlag k n (a, g))
  rcases he with hleft | hright
  · change (actualMatchingChain (k + 1) n M a.castSucc).partner h = g at hleft
    subst g
    refine Fin.cases ?_ (fun i => ?_) a
    · rcases h with ⟨t, b⟩
      cases b
      · simpa only [Fin.castSucc_zero, actualMatchingChain, matchingChain_zero,
          lowerBoundaryMatching_plus, chooseFlag_zero, Equiv.apply_symm_apply] using
          (flagSetoid k n M).symm (around_bottom k n M ((factorNext n).symm t))
      · exact around_bottom k n M t
    · simpa only [matchingChain_middle, actualMatchingChain, chooseFlag_succ, col_across] using
        (traceFlagMap (k + 1) n M.val).vertex_r2 (col k n i h)
  · change (actualMatchingChain (k + 1) n M a.succ).partner h = g at hright
    subst g
    refine Fin.lastCases ?_ (fun i => ?_) a
    · have hlast (g : H n) : chooseFlag k n (Fin.last (k + 1), g) =
          col k n (Fin.last k) g := by
        simpa only [Fin.succ_last] using chooseFlag_succ k n (Fin.last k) g
      rcases h with ⟨t, b⟩
      cases b
      · simpa only [Fin.succ_last, actualMatchingChain, matchingChain_last, upperBoundaryMatching_plus,
          hlast] using around_top k n M t
      · simpa only [Fin.succ_last, actualMatchingChain, matchingChain_last, upperBoundaryMatching,
          Bool.not_true, hlast] using (flagSetoid k n M).symm (around_top k n M t)
    · have hacross := (traceFlagMap (k + 1) n M.val).vertex_r2 (row k n i h)
      rw [row_across] at hacross
      simpa only [Fin.succ_castSucc, actualMatchingChain, matchingChain_middle] using
        (flagSetoid k n M).trans (chooseFlag_row k n M i h) ((flagSetoid k n M).trans
          hacross ((flagSetoid k n M).symm (chooseFlag_row k n M i (layerPartner k n M i h))))

private def layerFlagVertexEquiv : Quotient (layerSetoid k n M) ≃ Quotient (flagSetoid k n M) where
  toFun := Quotient.map (chooseFlag k n) (fun {_ _} h => chooseFlag_respects k n M h)
  invFun := Quotient.map (project k n) (fun {_ _} h => project_respects k n M h)
  left_inv q := Quotient.inductionOn q fun ⟨a, h⟩ => by
    change Quotient.mk _ (project k n (chooseFlag k n (a, h))) = Quotient.mk _ (a, h)
    refine Fin.cases ?_ (fun i => ?_) a
    · simp
    · simp
  right_inv q := Quotient.inductionOn q fun f => by
    apply Quotient.sound
    change (flagSetoid k n M).r (chooseFlag k n (project k n f)) f
    obtain ⟨⟨a, h⟩, ht⟩ := (traceSlotLayersEquiv (k + 1) n).symm.surjective f.1
    rcases flag_eq_row_or_col (k + 1) n f with hf | hf
    · rw [hf, ← ht, rowFlag_slot, project_row]
      exact chooseFlag_row k n M a h
    · rw [hf, ← ht, colFlag_slot, project_col, chooseFlag_succ]


end Flags

section ExactCounts
variable {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
  (M : {M : PerfectMatching (MixedTraceSlots K n) // WickQuotient.traceColorCompatible K n M})

/-- Layer vertices and actual trace vertices have the same flags modulo gluing. -/
def actualLayerVertexEquiv (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    LayerQuotient.Vertex (actualMatchingChain K n M) ≃
      Quotient (WickQuotient.traceEndpointSetoid K n M.val) := by
  cases K with
  | zero => omega
  | succ k =>
    exact (layerFlagVertexEquiv k n M).trans
      (traceFlagVertexEquiv (k + 1) n M.val (traceWordLength_pos_of_pos (k + 1) n hK hn))


/-- The color-index vertices of the actual Wick gluing are exactly the
alternating components of successive independent layer matchings. -/
theorem traceVertexCount_eq_alternating_sum (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    WickQuotient.traceVertexCount K n M.val =
      ∑ a : Fin (K + 1), Tails.alternatingCycleCount
        (actualMatchingChain K n M a.castSucc) (actualMatchingChain K n M a.succ) := by
  unfold WickQuotient.traceVertexCount
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (actualLayerVertexEquiv K n M hK hn),
    LayerQuotient.vertexCount_eq]

/-- The matching-distance identity for the actual Ginibre trace polygons.
Its right side is `p + h`, with `h = E - V` and the actual edge count `E=Kp`. -/
theorem actual_sum_distance_eq_defect (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (∑ a : Fin (K + 1),
      (((∑ j, n j) - Tails.alternatingCycleCount
        (actualMatchingChain K n M a.castSucc)
        (actualMatchingChain K n M a.succ) : ℕ) : ℤ)) =
      (∑ j, n j : ℕ) +
        ((K * ∑ j, n j : ℕ) - (WickQuotient.traceVertexCount K n M.val : ℤ)) := by
  have hcard : Fintype.card (TraceFactors n × Bool) = 2 * ∑ j, n j := by
    simp only [Fintype.card_prod, card_traceFactors, Fintype.card_bool]
    exact Nat.mul_comm _ _
  simpa only [LayerQuotient.vertexCount_eq, ← traceVertexCount_eq_alternating_sum K n M hK hn] using
    LayerQuotient.sum_distance_eq_defect (actualMatchingChain K n M) (∑ j, n j) hcard

theorem actual_finite_sum_distance_eq_defect (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (∑ a : Fin (K + 1),
      (((∑ j, n j) - Tails.alternatingCycleCount
        (actualFiniteMatchingChain K n M a.castSucc)
        (actualFiniteMatchingChain K n M a.succ) : ℕ) : ℤ)) =
      (∑ j, n j : ℕ) +
        ((K * ∑ j, n j : ℕ) - (WickQuotient.traceVertexCount K n M.val : ℤ)) := by
  simpa only [actualFiniteMatchingChain, Tails.alternatingCycleCount_congr] using
    actual_sum_distance_eq_defect K n M hK hn

/-- Natural-valued form used when the defect is restricted to the
nonnegative range in the tail estimate. -/
theorem actual_finite_sum_distance_eq_add (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (h : ℕ) (hdefect : ((K * ∑ j, n j : ℕ) : ℤ) -
      (WickQuotient.traceVertexCount K n M.val : ℤ) = (h : ℤ)) :
    (∑ a : Fin (K + 1), ((∑ j, n j) - Tails.alternatingCycleCount
      (actualFiniteMatchingChain K n M a.castSucc)
      (actualFiniteMatchingChain K n M a.succ))) = (∑ j, n j) + h := by
  have hd := actual_finite_sum_distance_eq_defect K n M hK hn
  rw [hdefect] at hd
  exact_mod_cast hd

end ExactCounts
end
end GinibreProducts.Probability.LayerMatchings
