import GinibreProducts.Limits.LiteralFixedGraphLimit
import GinibreProducts.Estimates.GraphIntegralContinuity
import GinibreProducts.Main.ProfileComparison

/-!
# Matched-power comparison for an actual fixed literal graph

The common profile is the actual singular graph integral.  Its continuity
and the proved integer-floor error turn the full-window graph limit into
the comparison and bounds needed before summing a finite defect sector.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter

namespace GinibreProducts.Limits
noncomputable section

open Estimates Decorations UniformAssembly ProfileComparison

variable {Dart : Type} [Fintype Dart]
  (P : Ribbon.VertexPresentation.Data Dart)
  [Fintype P.RotationOrbit] [Fintype P.Pair] [DecidableEq P.Pair]
  [Fintype (P.flagMap).Corner] (cornerOwner : P.Pair × Bool ≃ Dart)

local instance literalComparisonDartsFintype (v : P.RotationOrbit) :
    Fintype (P.DartsAt v) := by classical exact Subtype.fintype _

/-- The universal profile attached to the actual labelled side incidence. -/
def literalTrivalentGraphProfile {s : ℕ} (h : ℕ) (d : Fin s → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) (x : Fin s → ℝ) : ℝ :=
  (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)) * graphIntegral d S x
omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.flagMap.Corner] [DecidableEq P.Pair] in

theorem continuousOn_literalTrivalentGraphProfile {s h : ℕ} (d : Fin s → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) :
    ContinuousOn (literalTrivalentGraphProfile P h d S) (positiveTimes s) := by
  change ContinuousOn
    (fun x => (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)) * graphIntegral d S x)
    {x : Fin s → ℝ | ∀ j, 0 < x j}
  exact (continuousOn_graphIntegral d S).const_mul
    ((8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)))

/-- The literal fixed graph converges on the actual trace-power window to
its explicit integral profile. -/
theorem literalFullGraphSector_trivalent_profile_limit {K : ℕ → ℕ}
    (hK : sublinearFactors K) {s h : ℕ} (hh : 0 < h)
    (hE : Fintype.card P.Pair = 3 * h) (hV : Fintype.card P.RotationOrbit = 2 * h)
    (hcard : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 3)
    (hrot : ∀ z : Dart, P.rotation z ≠ z ∧ P.rotation (P.rotation z) ≠ z)
    (d : Fin s → ℕ) (S : SideIncidence (Edge := P.Pair) d)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => (N : ℝ) ^ (-(h : ℝ)) *
        literalFullGraphSector P cornerOwner (K N) d n S)
      (fun N n => literalTrivalentGraphProfile P h d S (normalizedPowers N (K N) n)) := by
  intro δ hδ
  filter_upwards [literalFullGraphSector_trivalent_limit P cornerOwner hK hh hE hV
    hcard hrot d S ε M hε hεM δ hδ] with N hN
  intro n hn
  exact hN n (fun f => (hn f).2)

/-- At one factor, matched integer powers converge to the same actual
profile evaluated at their own normalized times. -/
theorem literalFullGraphSector_trivalent_matched_profile_limit {K : ℕ → ℕ}
    (hK : sublinearFactors K) {s h : ℕ} (hh : 0 < h)
    (hE : Fintype.card P.Pair = 3 * h) (hV : Fintype.card P.RotationOrbit = 2 * h)
    (hcard : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 3)
    (hrot : ∀ z : Dart, P.rotation z ≠ z ∧ P.rotation (P.rotation z) ≠ z)
    (d : Fin s → ℕ) (S : SideIncidence (Edge := P.Pair) d)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => (N : ℝ) ^ (-(h : ℝ)) *
        literalFullGraphSector P cornerOwner 1 d (matchedPowers (K N) n) S)
      (fun N n => literalTrivalentGraphProfile P h d S
        (normalizedPowers N 1 (matchedPowers (K N) n))) := by
  have hOne := literalFullGraphSector_trivalent_profile_limit P cornerOwner
    sublinearFactors_one hh hE hV hcard hrot d S
    (half_pos hε) (show ε / 2 ≤ M + 1 by linarith)
  intro δ hδ
  filter_upwards [hOne δ hδ, matchedPowers_eventually_powerWindow hK hε]
    with N hN hwindow
  intro n hn
  exact hN _ (hwindow n hn)

/-- The complete actual finite regular-edge expansion has the same value
asymptotically at the matched one-factor powers. -/
theorem literalFullGraphSector_trivalent_matched_uniformlyCloseOn {K : ℕ → ℕ}
    (hK : sublinearFactors K) {s h : ℕ} (hh : 0 < h)
    (hE : Fintype.card P.Pair = 3 * h) (hV : Fintype.card P.RotationOrbit = 2 * h)
    (hcard : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 3)
    (hrot : ∀ z : Dart, P.rotation z ≠ z ∧ P.rotation (P.rotation z) ≠ z)
    (d : Fin s → ℕ) (S : SideIncidence (Edge := P.Pair) d)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => (N : ℝ) ^ (-(h : ℝ)) *
        literalFullGraphSector P cornerOwner (K N) d n S)
      (fun N n => (N : ℝ) ^ (-(h : ℝ)) *
        literalFullGraphSector P cornerOwner 1 d (matchedPowers (K N) n) S) := by
  have hProfile := profile_matched_uniformlyCloseOn hK (r := s) (M := M)
    (P := literalTrivalentGraphProfile P h d S) hε
    ((continuousOn_literalTrivalentGraphProfile P (h := h) d S).mono
      (timeBox_subset_positiveTimes (half_pos hε)))
  exact ((literalFullGraphSector_trivalent_profile_limit P cornerOwner hK hh hE hV
    hcard hrot d S hε hεM).trans hProfile).trans
      (literalFullGraphSector_trivalent_matched_profile_limit P cornerOwner hK hh hE hV
        hcard hrot d S hε hεM).symm

/-- The actual normalized fixed-graph contribution is bounded uniformly on
the full moving compact window. -/
theorem literalFullGraphSector_trivalent_eventuallyBoundedOn {K : ℕ → ℕ}
    (hK : sublinearFactors K) {s h : ℕ} (hh : 0 < h)
    (hE : Fintype.card P.Pair = 3 * h) (hV : Fintype.card P.RotationOrbit = 2 * h)
    (hcard : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 3)
    (hrot : ∀ z : Dart, P.rotation z ≠ z ∧ P.rotation (P.rotation z) ≠ z)
    (d : Fin s → ℕ) (S : SideIncidence (Edge := P.Pair) d)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => (N : ℝ) ^ (-(h : ℝ)) *
        literalFullGraphSector P cornerOwner (K N) d n S) := by
  apply (literalFullGraphSector_trivalent_profile_limit P cornerOwner hK hh hE hV
    hcard hrot d S hε hεM).eventuallyBoundedOn
  exact profile_eventuallyBoundedOn
    ((continuousOn_literalTrivalentGraphProfile P (h := h) d S).mono
      (timeBox_subset_positiveTimes hε))

/-- The same bound holds for the one-factor contribution at matched powers. -/
theorem literalFullGraphSector_trivalent_matched_eventuallyBoundedOn {K : ℕ → ℕ}
    (hK : sublinearFactors K) {s h : ℕ} (hh : 0 < h)
    (hE : Fintype.card P.Pair = 3 * h) (hV : Fintype.card P.RotationOrbit = 2 * h)
    (hcard : ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) = 3)
    (hrot : ∀ z : Dart, P.rotation z ≠ z ∧ P.rotation (P.rotation z) ≠ z)
    (d : Fin s → ℕ) (S : SideIncidence (Edge := P.Pair) d)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => (N : ℝ) ^ (-(h : ℝ)) *
        literalFullGraphSector P cornerOwner 1 d (matchedPowers (K N) n) S) := by
  apply (literalFullGraphSector_trivalent_matched_uniformlyCloseOn P cornerOwner hK hh hE hV
    hcard hrot d S hε hεM).symm.eventuallyBoundedOn
  exact literalFullGraphSector_trivalent_eventuallyBoundedOn P cornerOwner hK hh hE hV
    hcard hrot d S hε hεM

/-- A strict reduced-graph deficit gives both matched-power comparison and
the two uniform bounds directly, since both actual graph arrays tend to zero. -/
theorem literalFullGraphSector_strict_deficit_matched_bounds {K : ℕ → ℕ}
    (hK : sublinearFactors K) {s : ℕ} (d : Fin s → ℕ)
    (S : SideIncidence (Edge := P.Pair) d) (hE : 0 < Fintype.card P.Pair)
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v))
    (hDef : Fintype.card P.Pair < 3 * (Nat.card P.Pair - Fintype.card P.RotationOrbit))
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => (N : ℝ) ^ (-((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℝ)) *
        literalFullGraphSector P cornerOwner (K N) d n S)
      (fun N n => (N : ℝ) ^ (-((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℝ)) *
        literalFullGraphSector P cornerOwner 1 d (matchedPowers (K N) n) S) ∧
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => (N : ℝ) ^ (-((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℝ)) *
        literalFullGraphSector P cornerOwner (K N) d n S) ∧
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => (N : ℝ) ^ (-((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℝ)) *
        literalFullGraphSector P cornerOwner 1 d (matchedPowers (K N) n) S) := by
  have hKzero : UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => (N : ℝ) ^ (-((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℝ)) *
        literalFullGraphSector P cornerOwner (K N) d n S)
      (fun _ _ => 0) := by
    intro δ hδ
    filter_upwards [literalFullGraphSector_strict_deficit_limit P cornerOwner hK d S hE
      hdeg hDef (hε.trans_le hεM).le δ hδ] with N hN
    intro n hn
    exact hN n (fun f => (hn f).2.2)
  have hOnezero : UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => (N : ℝ) ^ (-((Nat.card P.Pair - Fintype.card P.RotationOrbit : ℕ) : ℝ)) *
        literalFullGraphSector P cornerOwner 1 d (matchedPowers (K N) n) S)
      (fun _ _ => 0) := by
    intro δ hδ
    filter_upwards [literalFullGraphSector_strict_deficit_limit P cornerOwner
      sublinearFactors_one d S hE hdeg hDef (show 0 ≤ M + 1 by linarith) δ hδ,
      matchedPowers_eventually_powerWindow hK hε] with N hN hwindow
    intro n hn
    exact hN _ (fun f => (hwindow n hn f).2.2)
  have hZeroBound : EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun _ _ => (0 : ℝ)) := by
    refine ⟨0, le_rfl, Filter.Eventually.of_forall ?_⟩
    intro N n hn
    simp
  exact ⟨hKzero.trans hOnezero.symm, hKzero.eventuallyBoundedOn hZeroBound,
    hOnezero.eventuallyBoundedOn hZeroBound⟩

end
end GinibreProducts.Limits
