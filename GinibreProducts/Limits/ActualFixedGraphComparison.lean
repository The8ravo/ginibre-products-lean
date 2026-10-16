import GinibreProducts.Limits.LiteralFixedGraphComparison
import GinibreProducts.Limits.ActualFixedGraphSector
import GinibreProducts.Limits.ReducedGraphDegrees

/-!
# Fixed-defect comparison over genuine reduced map classes

The finite sum uses the actual isomorphism classes, their edge range, and a
presentation above each class.  Handshaking supplies the trivalent case at
the upper edge endpoint.  The supplied charts contain no analytic estimate;
the remaining reconstruction obligation is their coefficient identity.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter

namespace GinibreProducts.Limits.ActualFixedGraphComparison
noncomputable section
attribute [local instance] Classical.propDecidable

open Ribbon Ribbon.ActualMapClass Estimates Tails UniformAssembly
open ActualModerateGraphSum

local instance classFintype (E s V : ℕ) : Fintype (Classes E s V) :=
  Fintype.ofFinite _

local instance rotationFintype {E s V : ℕ} (q : Classes E s V) :
    Fintype (presentation q).RotationOrbit := Fintype.ofFinite _

local instance pairFintype {E s V : ℕ} (q : Classes E s V) :
    Fintype (presentation q).Pair := Fintype.ofFinite _

local instance pairDecidableEq {E s V : ℕ} (q : Classes E s V) :
    DecidableEq (presentation q).Pair := Classical.decEq _

local instance cornerFintype {E s V : ℕ} (q : Classes E s V) :
    Fintype ((presentation q).flagMap).Corner := Fintype.ofFinite _

local instance dartsAtFintype {E s V : ℕ} (q : Classes E s V)
    (v : (presentation q).RotationOrbit) : Fintype ((presentation q).DartsAt v) :=
  Subtype.fintype _

/-- Equality in the genuine reduced-degree bound forces every inherited
cyclic incidence fibre to have exactly three darts. -/
theorem presentation_trivalent {s h E V : ℕ} (q : Classes E s V)
    (hE : E = 3 * h) (hV : V = 2 * h) :
    ∀ v : (presentation q).RotationOrbit,
      Fintype.card ((presentation q).DartsAt v) = 3 := by
  let G := (presentation q).flagMap.toMultigraph
  have hrot : ∀ z : Fin (2 * E),
      (presentation q).rotation z ≠ z ∧
        (presentation q).rotation ((presentation q).rotation z) ≠ z :=
    (ActualMapSurjection.presentationRepresentative q).property.2.2.1
  have hmin : ∀ v, 3 ≤ G.degree v :=
    (presentation q).minDegreeThree_of_rotationMinThree hrot
  have hDefect : Nat.card (presentation q).Pair -
      Fintype.card (presentation q).RotationOrbit = h := by
    rw [presentation_pair_natCard q]
    have hRot : Fintype.card (presentation q).RotationOrbit = V := by
      simpa only [Nat.card_eq_fintype_card] using presentation_rotation_natCard q
    rw [hRot, hE, hV]
    omega
  have htri : ∀ v, G.degree v = 3 := by
    apply (reducedGraph_trivalent_iff (presentation q) hmin).mpr
    rw [hDefect, presentation_pair_natCard q, hE]
  exact (presentation q).trivalent_dartsAt htri

/-- Each actual map class has the comparison and both bounds required by
a fixed positive-defect sector, for any supplied original side charts. -/
theorem class_matched_bounds {K : ℕ → ℕ} (hK : sublinearFactors K)
    {s h E : ℕ} (hh : 0 < h) (hE : h + 1 ≤ E ∧ E ≤ 3 * h)
    (q : Classes E s (E - h))
    (owner : (presentation q).Pair × Bool ≃ Fin (2 * E))
    (d : Fin s → ℕ) (S : SideIncidence (Edge := (presentation q).Pair) d)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => (N : ℝ) ^ (-(h : ℝ)) *
        literalFullGraphSector (presentation q) owner (K N) d n S)
      (fun N n => (N : ℝ) ^ (-(h : ℝ)) *
        literalFullGraphSector (presentation q) owner 1 d (matchedPowers (K N) n) S) ∧
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => (N : ℝ) ^ (-(h : ℝ)) *
        literalFullGraphSector (presentation q) owner (K N) d n S) ∧
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => (N : ℝ) ^ (-(h : ℝ)) *
        literalFullGraphSector (presentation q) owner 1 d (matchedPowers (K N) n) S) := by
  have hPair : Fintype.card (presentation q).Pair = E := by
    simpa only [Nat.card_eq_fintype_card] using presentation_pair_natCard q
  have hRotation : Fintype.card (presentation q).RotationOrbit = E - h := by
    simpa only [Nat.card_eq_fintype_card] using presentation_rotation_natCard q
  have hDefect : Nat.card (presentation q).Pair -
      Fintype.card (presentation q).RotationOrbit = h := by
    rw [presentation_pair_natCard q, hRotation]
    omega
  have hDegree (v : (presentation q).RotationOrbit) :
      3 ≤ Fintype.card ((presentation q).DartsAt v) := by
    simpa only [Nat.card_eq_fintype_card] using presentation_min_degree_natCard q v
  by_cases hTop : E = 3 * h
  · have hV : Fintype.card (presentation q).RotationOrbit = 2 * h := by
      rw [hRotation]
      omega
    have hCard : ∀ v : (presentation q).RotationOrbit,
        Fintype.card ((presentation q).DartsAt v) = 3 := by
      exact presentation_trivalent q hTop (by omega)
    have hRot : ∀ z : Fin (2 * E),
        (presentation q).rotation z ≠ z ∧
          (presentation q).rotation ((presentation q).rotation z) ≠ z :=
      (ActualMapSurjection.presentationRepresentative q).property.2.2.1
    have hEdges : Fintype.card (presentation q).Pair = 3 * h := hPair.trans hTop
    exact ⟨literalFullGraphSector_trivalent_matched_uniformlyCloseOn (presentation q) owner
      hK hh hEdges hV hCard hRot d S hε hεM,
      literalFullGraphSector_trivalent_eventuallyBoundedOn (presentation q) owner
        hK hh hEdges hV hCard hRot d S hε hεM,
      literalFullGraphSector_trivalent_matched_eventuallyBoundedOn (presentation q) owner
        hK hh hEdges hV hCard hRot d S hε hεM⟩
  · have hPairPos : 0 < Fintype.card (presentation q).Pair := by rw [hPair]; omega
    have hStrict : Fintype.card (presentation q).Pair <
        3 * (Nat.card (presentation q).Pair - Fintype.card (presentation q).RotationOrbit) := by
      rw [hDefect, hPair]
      omega
    simpa only [hDefect] using literalFullGraphSector_strict_deficit_matched_bounds
      (presentation q) owner hK d S hPairPos hDegree hStrict hε hεM

private theorem eventuallyBoundedOn_add {I X : Type*} {L : Filter I}
    {W : I → Set X} {f g : I → X → ℝ}
    (hf : EventuallyBoundedOn L W f) (hg : EventuallyBoundedOn L W g) :
    EventuallyBoundedOn L W (fun N n => f N n + g N n) := by
  obtain ⟨B, hB, hb⟩ := hf
  obtain ⟨C, hC, hc⟩ := hg
  refine ⟨B + C, add_nonneg hB hC, ?_⟩
  filter_upwards [hb, hc] with N hN hN'
  intro n hn
  exact (norm_add_le _ _).trans (add_le_add (hN n hn) (hN' n hn))

private theorem eventuallyBoundedOn_finset_sum {I X D : Type*} {L : Filter I}
    {W : I → Set X} (S : Finset D) (a : D → I → X → ℝ)
    (ha : ∀ j ∈ S, EventuallyBoundedOn L W (a j)) :
    EventuallyBoundedOn L W (fun N n => ∑ j ∈ S, a j N n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨0, le_rfl, Filter.Eventually.of_forall ?_⟩
      intro N n hn
      simp
  | @insert j S hj ih =>
      have hhead := ha j (Finset.mem_insert_self j S)
      have hrest := ih (fun k hk => ha k (Finset.mem_insert_of_mem hk))
      simpa only [Finset.sum_insert hj] using eventuallyBoundedOn_add hhead hrest

/-- The same actual fixed-defect sum has the summable moderate majorant;
the regular-edge subsets are merely a finite expansion of its definition. -/
theorem fixedLiteralDefectSector_moderate_le {N K : ℕ}
    (hN : 0 < N) (hK : 0 < K) (s h : ℕ) (hs : 0 < s) (hh : 0 < h)
    (c M : ℝ) (hc : 0 < c) (hM : 0 ≤ M)
    (ha : c * (h : ℝ) ≤ edgeScale N K)
    (n : Fin s → ℕ) (hModerate : h ≤ 6 * ∑ f, n f)
    (hn : ∀ f, (n f : ℝ) ≤ M * edgeScale N K)
    (owner : ∀ E (q : Classes E s (E - h)),
      (presentation q).Pair × Bool ≃ Fin (2 * E))
    (d : ∀ E, Classes E s (E - h) → Fin s → ℕ)
    (S : ∀ E (q : Classes E s (E - h)),
      SideIncidence (Edge := (presentation q).Pair) (d E q)) :
    fixedLiteralDefectSector s h owner d S N K n ≤
      moderateMajorant (actualModerateSectorConstant c (literalSectorConstant s M) s) s h := by
  simpa only [fixedLiteralDefectSector, literalFullGraphSector, Finset.mul_sum] using
    sum_literalActualMap_sectors_le hN hK s h hs hh c M hc hM ha n hModerate hn owner d S

/-- The actual power window supplies the comparison between the scale and
the moderate defect, with one constant depending only on the window. -/
theorem fixedLiteralDefectSector_window_moderate_le {N K : ℕ}
    (hN : 0 < N) (hK : 0 < K) (s h : ℕ) (hs : 0 < s) (hh : 0 < h)
    {ε M : ℝ} (hM : 0 < M) (n : Fin s → ℕ)
    (hn : powerWindow N K ε M n) (hModerate : h ≤ 6 * ∑ f, n f)
    (owner : ∀ E (q : Classes E s (E - h)),
      (presentation q).Pair × Bool ≃ Fin (2 * E))
    (d : ∀ E, Classes E s (E - h) → Fin s → ℕ)
    (S : ∀ E (q : Classes E s (E - h)),
      SideIncidence (Edge := (presentation q).Pair) (d E q)) :
    fixedLiteralDefectSector s h owner d S N K n ≤
      moderateMajorant
        (actualModerateSectorConstant (1 / (6 * (s : ℝ) * M)) (literalSectorConstant s M) s) s h := by
  have ha : 0 < edgeScale N K := edgeScale_pos hN hK
  have hupper (f : Fin s) : (n f : ℝ) ≤ M * edgeScale N K :=
    (div_le_iff₀ ha).mp (hn f).2.2
  exact fixedLiteralDefectSector_moderate_le hN hK s h hs hh
    (1 / (6 * (s : ℝ) * M)) M (by positivity) hM.le
    (moderate_scale_comparison hs hM n hModerate hupper) n hModerate hupper owner d S

/-- Actual finite map-class summation preserves the fixed-defect comparison
and both uniform bounds.  No analytic hypothesis is supplied by the charts. -/
theorem fixedLiteralDefectSector_matched_bounds {K : ℕ → ℕ} (hK : sublinearFactors K)
    (s h : ℕ) (hh : 0 < h)
    (owner : ∀ E (q : Classes E s (E - h)),
      (presentation q).Pair × Bool ≃ Fin (2 * E))
    (d : ∀ E, Classes E s (E - h) → Fin s → ℕ)
    (S : ∀ E (q : Classes E s (E - h)),
      SideIncidence (Edge := (presentation q).Pair) (d E q))
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => fixedLiteralDefectSector s h owner d S N (K N) n)
      (fun N n => fixedLiteralDefectSector s h owner d S N 1 (matchedPowers (K N) n)) ∧
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => fixedLiteralDefectSector s h owner d S N (K N) n) ∧
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => fixedLiteralDefectSector s h owner d S N 1 (matchedPowers (K N) n)) := by
  classical
  have hEach (E : ℕ) (hE : E ∈ Finset.Icc (h + 1) (3 * h))
      (q : Classes E s (E - h)) :=
    class_matched_bounds hK hh (Finset.mem_Icc.mp hE) q (owner E q) (d E q) (S E q) hε hεM
  constructor
  · exact uniformlyCloseOn_finset_sum (Finset.Icc (h + 1) (3 * h))
      (fun E (N : ℕ) n => ∑ q : Classes E s (E - h), (N : ℝ) ^ (-(h : ℝ)) *
        literalFullGraphSector (presentation q) (owner E q) (K N) (d E q) n (S E q))
      (fun E (N : ℕ) n => ∑ q : Classes E s (E - h), (N : ℝ) ^ (-(h : ℝ)) *
        literalFullGraphSector (presentation q) (owner E q) 1 (d E q)
          (matchedPowers (K N) n) (S E q))
      (fun E hE => uniformlyCloseOn_finset_sum Finset.univ _ _
        (fun q _ => (hEach E hE q).1))
  constructor
  · exact eventuallyBoundedOn_finset_sum (Finset.Icc (h + 1) (3 * h)) _
      (fun E hE => eventuallyBoundedOn_finset_sum Finset.univ _
        (fun q _ => (hEach E hE q).2.1))
  · exact eventuallyBoundedOn_finset_sum (Finset.Icc (h + 1) (3 * h)) _
      (fun E hE => eventuallyBoundedOn_finset_sum Finset.univ _
        (fun q _ => (hEach E hE q).2.2))

end
end GinibreProducts.Limits.ActualFixedGraphComparison
