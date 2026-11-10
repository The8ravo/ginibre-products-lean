import GinibreProducts.Decorations.PairEndpoints
import GinibreProducts.Decorations.VertexCorners
import GinibreProducts.Ribbon.ActualMarkedVertexMap
import GinibreProducts.Ribbon.FlagIsoDegree
import GinibreProducts.Ribbon.OrientedCorners
import GinibreProducts.Ribbon.VertexPresentationEquiv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The endpoint bound gives one color factor per decreasing dart. An
upper corner cancels one such factor, and a marked monotone corner
provides another inverse color factor. The latter is needed at a
retained bivalent vertex.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations

section

variable {α : Type*} [Fintype α]

/-- Decreasing darts contribute one color factor, canceled at a following
decreasing dart. Only decreasing-to-increasing transitions remain. -/
private def minusPlusCount (sign : α → Bool) (next : α → α) : ℕ :=
  (Finset.univ.filter fun i => sign i = true ∧ sign (next i) ≠ true).card

/-- Transitions and their successor positions are disjoint. -/
private theorem twice_minusPlusCount_le_card (sign : α → Bool) (next : α → α)
    (hinj : Function.Injective next) :
    2 * minusPlusCount sign next ≤ Fintype.card α := by
  classical
  let turns := Finset.univ.filter (fun i => sign i = true ∧ sign (next i) ≠ true)
  have hdisjoint : Disjoint turns (turns.image next) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hnext
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hnext
    exact (Finset.mem_filter.mp hj).2.2 (Finset.mem_filter.mp hi).2.1
  calc
    2 * minusPlusCount sign next = turns.card + (turns.image next).card := by
      change 2 * turns.card = _
      rw [Finset.card_image_of_injective _ hinj, two_mul]
    _ = (turns ∪ turns.image next).card := (Finset.card_union_of_disjoint hdisjoint).symm
    _ ≤ Fintype.card α := by
      simpa only [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ
        (turns ∪ turns.image next))

end

noncomputable section
attribute [local instance] Classical.propDecidable

/-- A monotone corner between consecutive darts is a change of sign. -/
private def markedMixedCount {α : Type} [Fintype α]
    (marked sign : α → Bool) (next : α → α) : ℕ :=
  (Finset.univ.filter fun d => marked d = true ∧ sign d ≠ sign (next d)).card

/-- The local color exponent at a vertex of degree at least two. -/
private theorem local_transition_bound {α : Type} [Fintype α]
    (marked sign : α → Bool) (next : α → α) (hinj : Function.Injective next)
    (hdeg : 2 ≤ Fintype.card α)
    (hmark : Fintype.card α = 2 → ∃ d, marked d = true) :
    (minusPlusCount sign next : ℤ) -
      (markedMixedCount marked sign next : ℤ) ≤ (Fintype.card α : ℤ) - 2 := by
  classical
  have hhalf := twice_minusPlusCount_le_card sign next hinj
  by_cases hthree : 3 ≤ Fintype.card α
  · omega
  have htwo : Fintype.card α = 2 := by omega
  by_cases hzero : minusPlusCount sign next = 0
  · omega
  have hnonempty : (Finset.univ.filter
      (fun d => sign d = true ∧ sign (next d) ≠ true)).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
  obtain ⟨d, hd⟩ := hnonempty
  obtain ⟨hs, ht⟩ := (Finset.mem_filter.mp hd).2
  have hne : d ≠ next d := fun he => ht (he ▸ hs)
  have hcover : ({d, next d} : Finset α) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Finset.card_pair hne, htwo]
  have honly (u : α) : u = d ∨ u = next d := by
    have hu : u ∈ ({d, next d} : Finset α) := hcover ▸ Finset.mem_univ u
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
  have hswap : next (next d) = d := by
    rcases honly (next (next d)) with h | h
    · exact h
    · exact (hne (hinj h).symm).elim
  obtain ⟨m, hm⟩ := hmark htwo
  have hmixed : sign m ≠ sign (next m) := by
    rcases honly m with rfl | rfl
    · rw [hs]
      exact Ne.symm ht
    · rw [hswap, hs]
      exact ht
  have hcancel : 0 < markedMixedCount marked sign next :=
    Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm, hmixed⟩⟩
  omega

variable {Dart : Type} [Fintype Dart] (P : Ribbon.VertexPresentation.Data Dart)
    [Fintype P.RotationOrbit]

local instance (v : P.RotationOrbit) : Fintype (P.DartsAt v) := Subtype.fintype _

private theorem sum_card_dartsAt :
    (∑ v : P.RotationOrbit, Fintype.card (P.DartsAt v)) = Fintype.card Dart := by
  simpa only [Fintype.card_sigma] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv P.dartVertex)

omit [Fintype P.RotationOrbit] in
private theorem card_dart_eq_two_mul_pair_card :
    Fintype.card Dart = 2 * Nat.card P.Pair := by
  letI : Fintype P.Pair := Fintype.ofFinite _
  rw [← Fintype.card_eq_nat_card]
  exact P.card_dart_eq_two_mul_pair

private theorem sum_card_filter_dartsAt (p : Dart → Prop) [DecidablePred p] :
    (∑ v : P.RotationOrbit, ((Finset.univ.filter (fun d : P.DartsAt v => p d.val)).card : ℤ)) =
      ((Finset.univ.filter p).card : ℤ) := by
  rw [← Nat.cast_sum]
  apply congrArg (fun n : ℕ => (n : ℤ))
  simpa only [Finset.sum_boole, Nat.cast_id] using
    (Fintype.sum_fiberwise P.dartVertex (fun d => if p d then (1 : ℕ) else 0))

private theorem retained_global_sign_bound
    (hdeg : ∀ v : P.RotationOrbit, 2 ≤ Fintype.card (P.DartsAt v))
    (marked sign : Dart → Bool)
    (hmark : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 2 →
      ∃ d : P.DartsAt v, marked d.val = true) :
    (minusPlusCount sign P.rotation : ℤ) -
      (markedMixedCount marked sign P.rotation : ℤ) ≤
      (Fintype.card Dart : ℤ) - 2 * (Fintype.card P.RotationOrbit : ℤ) := by
  classical
  calc
    _ = ∑ v : P.RotationOrbit,
      ((minusPlusCount (fun d : P.DartsAt v => sign d.val) (P.vertexRotation v) : ℤ) -
        (markedMixedCount (fun d : P.DartsAt v => marked d.val)
          (fun d => sign d.val) (P.vertexRotation v) : ℤ)) := by
      simp only [Finset.sum_sub_distrib, minusPlusCount, markedMixedCount,
        Ribbon.VertexPresentation.Data.vertexRotation_val]
      rw [sum_card_filter_dartsAt P (fun d => sign d = true ∧ sign (P.rotation d) ≠ true),
        sum_card_filter_dartsAt P (fun d => marked d = true ∧ sign d ≠ sign (P.rotation d))]
    _ ≤ ∑ v : P.RotationOrbit, ((Fintype.card (P.DartsAt v) : ℤ) - 2) := by
      exact Finset.sum_le_sum fun v _ => local_transition_bound
        (fun d : P.DartsAt v => marked d.val) (fun d => sign d.val) (P.vertexRotation v)
        (P.vertexRotation v).injective (hdeg v) (hmark v)
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_card_dartsAt P]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

omit [Fintype P.RotationOrbit] in
/-- An extra inverse color factor appears at each marked
monotone corner. -/
def retainedGraphSignEnvelope (K : ℕ) (marked sign : Dart → Bool) : ℝ :=
  ((K : ℝ) + 1) ^ (-(Nat.card P.Pair : ℤ)) *
    (∏ d : Dart, if sign d then (K : ℝ) + 1 else 1) *
    (∏ d : Dart, if sign d = true ∧ sign (P.rotation d) = true
      then ((K : ℝ) + 1)⁻¹ else 1) *
    ∏ d : Dart, if marked d = true ∧ sign d ≠ sign (P.rotation d)
      then ((K : ℝ) + 1)⁻¹ else 1

omit [Fintype P.RotationOrbit] in
private theorem retainedGraphSignEnvelope_eq_zpow (K : ℕ) (marked sign : Dart → Bool) :
    retainedGraphSignEnvelope P K marked sign =
      ((K : ℝ) + 1) ^ (-(Nat.card P.Pair : ℤ) + (minusPlusCount sign P.rotation : ℤ) -
        (markedMixedCount marked sign P.rotation : ℤ)) := by
  classical
  let b : ℝ := (K : ℝ) + 1
  have hb : b ≠ 0 := by dsimp [b]; positivity
  have hcancel : (∏ d : Dart, if sign d then b else 1) *
      (∏ d : Dart, if sign d = true ∧ sign (P.rotation d) = true then b⁻¹ else 1) =
      ∏ d : Dart, if sign d = true ∧ sign (P.rotation d) ≠ true then b else 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro d _
    cases hd : sign d <;> cases hr : sign (P.rotation d) <;> simp [*]
  change b ^ (-(Nat.card P.Pair : ℤ)) * _ * _ * _ = _
  rw [mul_assoc (b ^ (-(Nat.card P.Pair : ℤ))), hcancel]
  simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  change b ^ (-(Nat.card P.Pair : ℤ)) * b ^ minusPlusCount sign P.rotation *
    (b⁻¹) ^ markedMixedCount marked sign P.rotation = _
  simp only [inv_pow, ← zpow_natCast b, ← zpow_neg, ← zpow_add₀ hb, sub_eq_add_neg]
  rfl

omit [Fintype P.RotationOrbit] in
theorem retainedGraphSignEnvelope_nonneg (K : ℕ) (marked sign : Dart → Bool) :
    0 ≤ retainedGraphSignEnvelope P K marked sign := by
  rw [retainedGraphSignEnvelope_eq_zpow]
  exact zpow_nonneg (by positivity) _

theorem retainedGraphSignEnvelope_le (K : ℕ) (marked sign : Dart → Bool)
    (hdeg : ∀ v : P.RotationOrbit, 2 ≤ Fintype.card (P.DartsAt v))
    (hmark : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 2 →
      ∃ d : P.DartsAt v, marked d.val = true) :
    retainedGraphSignEnvelope P K marked sign ≤
      ((K : ℝ) + 1) ^ ((Nat.card P.Pair : ℤ) - 2 * (Fintype.card P.RotationOrbit : ℤ)) := by
  rw [retainedGraphSignEnvelope_eq_zpow]
  apply zpow_le_zpow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg K))
  have hcount := retained_global_sign_bound P hdeg marked sign hmark
  have hhand : (Fintype.card Dart : ℤ) = 2 * (Nat.card P.Pair : ℤ) := by
    exact_mod_cast card_dart_eq_two_mul_pair_card P
  omega

/-- The uniform factor left after summing all vertex colors and endpoint signs. -/
theorem summed_retainedGraphSignEnvelope_le [DecidableEq Dart] (K : ℕ) (marked : Dart → Bool)
    (hdeg : ∀ v : P.RotationOrbit, 2 ≤ Fintype.card (P.DartsAt v))
    (hmark : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 2 →
      ∃ d : P.DartsAt v, marked d.val = true) :
    (∑ _ : P.RotationOrbit → Fin (K + 1), ∑ sign : Dart → Bool,
      retainedGraphSignEnvelope P K marked sign) ≤
      (4 : ℝ) ^ Nat.card P.Pair *
        ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit) := by
  classical
  have hcard : (∑ v : P.RotationOrbit, Fintype.card (P.DartsAt v)) =
      2 * Nat.card P.Pair := (sum_card_dartsAt P).trans (card_dart_eq_two_mul_pair_card P)
  have htwo : ∑ _v : P.RotationOrbit, (2 : ℕ) ≤
      ∑ v : P.RotationOrbit, Fintype.card (P.DartsAt v) :=
    Finset.sum_le_sum fun v _ => hdeg v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard] at htwo
  have hVE : Fintype.card P.RotationOrbit ≤ Nat.card P.Pair := by omega
  have hcolors : Fintype.card (P.RotationOrbit → Fin (K + 1)) =
      (K + 1) ^ Fintype.card P.RotationOrbit := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hsigns : (Fintype.card (Dart → Bool) : ℝ) = (4 : ℝ) ^ Nat.card P.Pair := by
    rw [Fintype.card_fun, Fintype.card_bool, card_dart_eq_two_mul_pair_card P,
      pow_mul]
    norm_num
  calc
    _ ≤ ∑ _ : P.RotationOrbit → Fin (K + 1), ∑ _ : Dart → Bool,
        ((K : ℝ) + 1) ^ ((Nat.card P.Pair : ℤ) - 2 * (Fintype.card P.RotationOrbit : ℤ)) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun sign _ =>
        retainedGraphSignEnvelope_le P K marked sign hdeg hmark
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcolors, hsigns,
        Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have hpow :
          ((K : ℝ) + 1) ^ Fintype.card P.RotationOrbit *
            ((K : ℝ) + 1) ^
              ((Nat.card P.Pair : ℤ) - 2 * (Fintype.card P.RotationOrbit : ℤ)) =
          ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit) := by
        rw [← zpow_natCast ((K : ℝ) + 1) (Fintype.card P.RotationOrbit),
          ← zpow_add₀ (by positivity : (K : ℝ) + 1 ≠ 0),
          ← zpow_natCast, Nat.cast_sub hVE]
        congr 1
        ring
      rw [← mul_assoc, mul_comm (((K : ℝ) + 1) ^ Fintype.card P.RotationOrbit), mul_assoc, hpow]

/-- The endpoint envelope after removing its common inverse color factor. -/
def endpointSignEnvelope (K : ℕ) (decreasing : Bool) : ℝ :=
  if decreasing then (K : ℝ) + 1 else 1

/-- The marked corner envelope includes the monotone-corner gain. -/
def markedCornerSignEnvelope (K : ℕ) (marked a b : Bool) : ℝ :=
  (if a = true ∧ b = true then ((K : ℝ) + 1)⁻¹ else 1) *
    if marked = true ∧ a ≠ b then ((K : ℝ) + 1)⁻¹ else 1

omit [Fintype P.RotationOrbit] in
/-- The factors from separate edge and corner coefficient bounds give the
same numerical graph envelope. -/
theorem retainedGraphSignEnvelope_eq_endpoint_corner_prod [Fintype P.Pair]
    (K : ℕ) (marked sign : Dart → Bool) :
    retainedGraphSignEnvelope P K marked sign =
      (∏ e : P.Pair, ((K : ℝ) + 1)⁻¹ *
        (endpointSignEnvelope K (sign (P.pairEndpoint e false)) *
          endpointSignEnvelope K (sign (P.pairEndpoint e true)))) *
        ∏ d : Dart, markedCornerSignEnvelope K (marked d) (sign d) (sign (P.rotation d)) := by
  have he :
      (∏ e : P.Pair, endpointSignEnvelope K (sign (P.pairEndpoint e false)) *
        endpointSignEnvelope K (sign (P.pairEndpoint e true))) =
        ∏ d : Dart, endpointSignEnvelope K (sign d) :=
    (P.prod_darts_eq_prod_pair_endpoints (fun d => endpointSignEnvelope K (sign d))).symm
  unfold retainedGraphSignEnvelope
  simp only [markedCornerSignEnvelope, Finset.prod_mul_distrib]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card, inv_pow,
    zpow_neg, zpow_natCast]
  have he' :
      (∏ e : P.Pair, endpointSignEnvelope K (sign (P.pairEndpoint e false))) *
        (∏ e : P.Pair, endpointSignEnvelope K (sign (P.pairEndpoint e true))) =
        ∏ d : Dart, endpointSignEnvelope K (sign d) := by
    rw [← Finset.prod_mul_distrib]
    exact he
  rw [he']
  simp only [endpointSignEnvelope]
  ring

end
end GinibreProducts.Decorations

namespace GinibreProducts.Ribbon.VertexPresentation.Data
noncomputable section

variable {Dart : Type} (P : VertexPresentation.Data Dart)

theorem dartVertex_cornerDart (f : P.Flag) :
    P.dartVertex (P.cornerDart f) =
      P.vertexEquiv (Quotient.mk P.flagMap.vertexSetoid f) := by
  rcases f with ⟨d, b⟩
  rw [P.vertexEquiv_mk]
  change P.dartVertex (P.cornerDart (d, b)) = P.dartVertex d
  cases b
  · rw [P.cornerDart_false, P.dartVertex_rotation_symm]
  · rfl

/-- The unordered pair of outward signs is independent of the choice of
starting flag for a corner. -/
theorem cornerDart_sign_damping (sign : Dart → Bool) (f : P.Flag) :
    ((sign (P.cornerDart f) = true ∧ sign (P.rotation (P.cornerDart f)) = true) ↔
      (sign f.1 = true ∧ sign (P.flagMap.r1 f).1 = true)) ∧
    ((sign (P.cornerDart f) ≠ sign (P.rotation (P.cornerDart f))) ↔
      (sign f.1 ≠ sign (P.flagMap.r1 f).1)) := by
  rcases f with ⟨d, b⟩
  cases b
  · simp only [cornerDart_false, Equiv.apply_symm_apply, flagMap]
    exact ⟨and_comm, ne_comm⟩
  · exact ⟨Iff.rfl, Iff.rfl⟩

/-- The chosen face flags specify corner occurrences, even at a shared vertex. -/
def markedCornerIndicator {s : ℕ} (marks : Fin s → P.Flag) (d : Dart) : Bool := by
  classical
  exact decide (∃ j, P.cornerDart (marks j) = d)

@[simp] theorem markedCornerIndicator_eq_true {s : ℕ} (marks : Fin s → P.Flag) (d : Dart) :
    P.markedCornerIndicator marks d = true ↔ ∃ j, P.cornerDart (marks j) = d := by
  classical
  simp [markedCornerIndicator]

theorem markedCornerIndicator_startFlag {s : ℕ} {O : FaceOrientation P.flagMap}
    (marks : Fin s → O.StartFlag) (a : O.StartFlag) :
    P.markedCornerIndicator (fun j => (marks j).val) (P.cornerDart a.val) = true ↔
      a ∈ Set.range marks := by
  rw [markedCornerIndicator_eq_true]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, O.cornerStartEquiv.symm.injective (P.cornerEquiv.injective ?_)⟩
    exact hj
  · rintro ⟨j, rfl⟩
    exact ⟨j, rfl⟩

end
end GinibreProducts.Ribbon.VertexPresentation.Data

namespace GinibreProducts.Ribbon.ActualMapClass.RetainedMarkedMap
noncomputable section
attribute [local instance] Classical.propDecidable

open Decorations
variable {E s V : ℕ} (A : RetainedMarkedMap E s V)
local notation "P" => A.map.vertexPresentation
local notation "I" => A.map.vertexPresentationIso

local instance : Fintype (P).RotationOrbit := Fintype.ofFinite _
local instance (v : (P).RotationOrbit) : Fintype ((P).DartsAt v) := Subtype.fintype _

/-- Every retained marked diagram has the color envelope with exponent E-V. -/
theorem summed_retainedColorEnvelope_le (K : ℕ) :
    (∑ _ : (P).RotationOrbit → Fin (K + 1), ∑ sign : A.map.Halfedge → Bool,
      retainedGraphSignEnvelope P K
        ((P).markedCornerIndicator (fun j => (I).equiv (A.marks j))) sign) ≤
      (4 : ℝ) ^ E * ((K : ℝ) + 1) ^ (E - V) := by
  classical
  have hdegree (v : (P).RotationOrbit) :
      Fintype.card ((P).DartsAt v) =
        A.map.toMultigraph.degree ((I).vertexEquiv.symm ((P).vertexEquiv.symm v)) := by
    rw [(P).card_dartsAt_eq_degree, (I).degree_eq, Equiv.apply_symm_apply]
  have hmark (v : (P).RotationOrbit) (hv : Fintype.card ((P).DartsAt v) = 2) :
      ∃ d : (P).DartsAt v,
        (P).markedCornerIndicator (fun j => (I).equiv (A.marks j)) d.val = true := by
    obtain ⟨j, hj⟩ := A.degreeTwoMarked _ ((hdegree v).symm.trans hv)
    refine ⟨⟨(P).cornerDart ((I).equiv (A.marks j)), ?_⟩, ?_⟩
    · rw [(P).dartVertex_cornerDart, ← (I).vertexEquiv_mk, hj,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [(P).markedCornerIndicator_eq_true]
      exact ⟨j, rfl⟩
  have hedge : Nat.card (P).Pair = E := by
    rw [← Nat.card_congr ((I).edgeEquiv.trans (P).edgeEquiv),
      A.map.natCard_edge_eq_edgeCount, A.edgeCount_eq]
  have hvertex : Fintype.card (P).RotationOrbit = V := by
    rw [← Nat.card_eq_fintype_card, A.map.vertexPresentation_card_vertices, A.vertexCount]
  have hdeg (v : (P).RotationOrbit) : 2 ≤ Fintype.card ((P).DartsAt v) := by
    rw [hdegree]
    exact A.minDegree _
  simpa only [hedge, hvertex] using
    summed_retainedGraphSignEnvelope_le P K
      ((P).markedCornerIndicator (fun j => (I).equiv (A.marks j)))
      hdeg hmark

end
end GinibreProducts.Ribbon.ActualMapClass.RetainedMarkedMap
