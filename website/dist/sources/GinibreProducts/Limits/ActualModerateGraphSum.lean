import GinibreProducts.Limits.ModerateGraphSector
import GinibreProducts.Tails.ActualModerateSum
import GinibreProducts.Decorations.VertexDegrees

/-!
# The literal moderate sum indexed by actual map classes

Choose one genuine vertex presentation above each actual isomorphism class.
For any supplied retained-corner and face-side charts, the literal finite
coefficient array has the summable moderate majorant. There is no assumed
coefficient envelope. Identifying these charted arrays with the original
matching reconstruction fibers is a separate combinatorial obligation.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits.ActualModerateGraphSum
noncomputable section
attribute [local instance] Classical.propDecidable

open Ribbon Ribbon.ActualMapClass Estimates Decorations Tails

/-- A concrete charted presentation of the indexed actual map class. -/
def presentation {E s V : ℕ} (q : Classes E s V) :
    VertexPresentation.Data (Fin (2 * E)) :=
  (ActualMapSurjection.presentationRepresentative q).val.presentation

/-- An arbitrary finite reduced map is isomorphic, with every supplied
face mark preserved, to the chosen presentation of an actual class. -/
theorem exists_presentation_class {α : Type} [Fintype α] {E s V : ℕ}
    (M : FlagMap α) (marks : Fin s → α)
    (hconnected : M.system.IsConnected) (hvertices : Nat.card M.Vertex = V)
    (hhalfedges : Nat.card M.Halfedge = 2 * E)
    (hdegree : ∀ v, 3 ≤ M.toMultigraph.degree v)
    (hdistinct : ∀ i j : Fin s, i ≠ j → ¬ M.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f : α, ∃ j : Fin s, M.faceSetoid f (marks j)) :
    ∃ q : Classes E s V, ∃ e : FlagIso M (presentation q).flagMap,
      ∀ j : Fin s, e.equiv (marks j) =
        (ActualMapSurjection.presentationRepresentative q).val.marks j := by
  obtain ⟨A, e₀, h₀⟩ := ActualMapSurjection.exists_standardMarkedMap M marks
    hconnected hvertices hhalfedges hdegree hdistinct hexhaustive
  let q : Classes E s V := Quotient.mk (isomorphismSetoid E s V) A
  have hrep : Isomorphic
      (ActualMapProjection.ofPresentation (ActualMapSurjection.presentationRepresentative q)) A :=
    Quotient.exact (ActualMapSurjection.presentationRepresentative_spec q)
  obtain ⟨e₁, h₁⟩ := isomorphic_symm hrep
  refine ⟨q, e₀.trans e₁, ?_⟩
  intro j
  change e₁.equiv (e₀.equiv (marks j)) = _
  rw [h₀ j]
  exact h₁ j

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

theorem presentation_pair_natCard {E s V : ℕ} (q : Classes E s V) :
    Nat.card (presentation q).Pair = E := by
  calc
    Nat.card (presentation q).Pair = Nat.card ((presentation q).flagMap).Edge :=
      (presentation q).card_edge.symm
    _ = (presentation q).flagMap.toMultigraph.edgeCount :=
      (presentation q).flagMap.natCard_edge_eq_edgeCount
    _ = E := PresentationEdgeRange.edgeCount_eq (presentation q)

theorem presentation_pair_card {E s V : ℕ} (q : Classes E s V) :
    Fintype.card (presentation q).Pair = E := by
  simpa only [Nat.card_eq_fintype_card] using presentation_pair_natCard q

theorem presentation_rotation_natCard {E s V : ℕ} (q : Classes E s V) :
    Nat.card (presentation q).RotationOrbit = V := by
  have hn := (ActualMapSurjection.presentationRepresentative q).property.2.1
  change Nat.card (presentation q).RotationOrbit = V at hn
  exact hn

theorem presentation_rotation_card {E s V : ℕ} (q : Classes E s V) :
    Fintype.card (presentation q).RotationOrbit = V := by
  simpa only [Nat.card_eq_fintype_card] using presentation_rotation_natCard q

theorem presentation_min_degree {E s V : ℕ} (q : Classes E s V) :
    ∀ v : (presentation q).RotationOrbit,
      3 ≤ Fintype.card ((presentation q).DartsAt v) := by
  apply (presentation q).minDegreeThree_dartsAt
  apply (presentation q).minDegreeThree_of_rotationMinThree
  exact (ActualMapSurjection.presentationRepresentative q).property.2.2.1

theorem presentation_min_degree_natCard {E s V : ℕ} (q : Classes E s V)
    (v : (presentation q).RotationOrbit) :
    3 ≤ Nat.card ((presentation q).DartsAt v) := by
  rw [Nat.card_eq_fintype_card]
  exact presentation_min_degree q v

/-- The size-independent sector constant, enlarged to at least one for
the finite edge-range count. -/
def literalSectorConstant (s : ℕ) (M : ℝ) : ℝ :=
  max 1 ((((2 * literalGraphCoefficientConstant) * graphConvolutionConstant (Fin s))) *
    max 1 (19 * (s : ℝ) * M))

/-- The moderate cutoff and the fixed upper perimeter window provide the
scale comparison with a constant depending only on `s` and `M`. -/
theorem moderate_scale_comparison {N K s h : ℕ} (hs : 0 < s)
    {M : ℝ} (hM : 0 < M) (n : Fin s → ℕ)
    (hModerate : h ≤ 6 * ∑ f, n f)
    (hn : ∀ f, (n f : ℝ) ≤ M * edgeScale N K) :
    (1 / (6 * (s : ℝ) * M)) * (h : ℝ) ≤ edgeScale N K := by
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hdenom : 0 < 6 * (s : ℝ) * M := by positivity
  have hsum : ((∑ f, n f : ℕ) : ℝ) ≤
      (s : ℝ) * (M * edgeScale N K) := by
    rw [Nat.cast_sum]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (Fin s))) => hn f)
  have hhR : (h : ℝ) ≤ 6 * ((∑ f, n f : ℕ) : ℝ) := by exact_mod_cast hModerate
  have htotal : (h : ℝ) ≤ (6 * (s : ℝ) * M) * edgeScale N K := by
    nlinarith
  calc
    (1 / (6 * (s : ℝ) * M)) * (h : ℝ) =
        (h : ℝ) / (6 * (s : ℝ) * M) := by ring
    _ ≤ edgeScale N K := (div_le_iff₀ hdenom).2 (by simpa only [mul_comm] using htotal)

/-- The exact literal colored sector, summed over all actual map classes
and all regular-edge subsets in the moderate edge range. -/
theorem sum_literalActualMap_sectors_le {N K : ℕ}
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
    (∑ E ∈ Finset.Icc (h + 1) (3 * h), ∑ q : Classes E s (E - h),
      ∑ J : Finset (presentation q).Pair,
        (N : ℝ) ^ (-(h : ℝ)) *
          literalMarkedGraphSector (presentation q) (owner E q) K (d E q) n (S E q) J) ≤
      moderateMajorant
        (actualModerateSectorConstant c (literalSectorConstant s M) s) s h := by
  classical
  apply sum_actualMap_regularModes_le_moderateMajorant
    c (literalSectorConstant s M) (edgeScale N K) s h hc (le_max_left _ _) hs hh ha
    (fun E q => (presentation q).Pair) (fun E q => presentation_pair_card q)
    (fun E q J => (N : ℝ) ^ (-(h : ℝ)) *
      literalMarkedGraphSector (presentation q) (owner E q) K (d E q) n (S E q) J)
  intro E hE q J
  have hEpos : 0 < E := by have := (Finset.mem_Icc.mp hE).1; omega
  have hEupper : E ≤ 3 * h := (Finset.mem_Icc.mp hE).2
  have hPair := presentation_pair_card q
  have hRotation := presentation_rotation_card q
  have hdefect : Nat.card (presentation q).Pair -
      Fintype.card (presentation q).RotationOrbit = h := by
    rw [Nat.card_eq_fintype_card, hPair, hRotation]
    have := (Finset.mem_Icc.mp hE).1
    omega
  have hPairpos : 0 < Fintype.card (presentation q).Pair := by
    rw [hPair]
    exact hEpos
  have hEdges : Fintype.card (presentation q).Pair ≤ 3 * h := by
    rw [hPair]
    exact hEupper
  have hb := literalMarkedGraphSector_moderate_le (presentation q) (owner E q)
    hN hK (d E q) n (S E q) J hPairpos hdefect (by
      intro v
      simpa only [← Nat.card_eq_fintype_card] using presentation_min_degree_natCard q v)
    hEdges hModerate hM hn
  rw [hPair, Fintype.card_fin] at hb
  let C0 : ℝ := ((2 * literalGraphCoefficientConstant) * graphConvolutionConstant (Fin s)) *
    max 1 (19 * (s : ℝ) * M)
  have hCoef := literalGraphCoefficientConstant_pos
  have hConv := graphConvolutionConstant_pos (Face := Fin s)
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  have hCpow : C0 ^ E ≤ (literalSectorConstant s M) ^ E :=
    pow_le_pow_left₀ hC0 (le_max_right _ _) E
  have hScale : 0 < edgeScale N K := edgeScale_pos hN hK
  calc
    (N : ℝ) ^ (-(h : ℝ)) *
        literalMarkedGraphSector (presentation q) (owner E q) K (d E q) n (S E q) J ≤
      C0 ^ E * (4 : ℝ) ^ h *
        edgeScale N K ^ (-((3 * (h : ℝ) - (E : ℝ) + (J.card : ℝ)) / 2)) *
          (((E - J.card : ℕ) : ℝ) + 1) ^
            (-((E - J.card : ℕ) : ℝ) / 2 + (s : ℝ) / 2) := by
      simpa only [neg_div] using hb
    _ ≤ (literalSectorConstant s M) ^ E * (4 : ℝ) ^ h *
        edgeScale N K ^ (-((3 * (h : ℝ) - (E : ℝ) + (J.card : ℝ)) / 2)) *
          (((E - J.card : ℕ) : ℝ) + 1) ^
            (-((E - J.card : ℕ) : ℝ) / 2 + (s : ℝ) / 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hCpow (by positivity)

/-- The literal finite coefficient sum at one defect, retaining the
actual map class and regular-edge subset as its indices. -/
def literalActualMapDefectSum {N K s h : ℕ}
    (owner : ∀ E (q : Classes E s (E - h)),
      (presentation q).Pair × Bool ≃ Fin (2 * E))
    (d : ∀ E, Classes E s (E - h) → Fin s → ℕ)
    (n : Fin s → ℕ)
    (S : ∀ E (q : Classes E s (E - h)),
      SideIncidence (Edge := (presentation q).Pair) (d E q)) : ℝ :=
  ∑ E ∈ Finset.Icc (h + 1) (3 * h), ∑ q : Classes E s (E - h),
    ∑ J : Finset (presentation q).Pair,
      (N : ℝ) ^ (-(h : ℝ)) *
        literalMarkedGraphSector (presentation q) (owner E q) K (d E q) n (S E q) J

/-- The actual map sums have one moderate-tail cutoff for the whole
perimeter window. It precedes the matrix parameters, charts, and finite
defect support. -/
theorem literalActualMap_moderate_tail (s : ℕ) (hs : 0 < s)
    {M : ℝ} (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ (N K : ℕ), 0 < N → 0 < K →
      ∀ (n : Fin s → ℕ),
      (∀ f, (n f : ℝ) ≤ M * edgeScale N K) →
      ∀ (owner : ∀ h E (q : Classes E s (E - h)),
          (presentation q).Pair × Bool ≃ Fin (2 * E))
        (d : ∀ h E, Classes E s (E - h) → Fin s → ℕ)
        (S : ∀ h E (q : Classes E s (E - h)),
          SideIncidence (Edge := (presentation q).Pair) (d h E q))
        (t : Finset ℕ),
        (∑ h ∈ t.filter (fun h => H ≤ h ∧ h ≤ 6 * ∑ f, n f),
          literalActualMapDefectSum (N := N) (K := K)
            (owner h) (d h) n (S h)) < η := by
  let c : ℝ := 1 / (6 * (s : ℝ) * M)
  have hc : 0 < c := by dsimp [c]; positivity
  have hconstant : 0 ≤ actualModerateSectorConstant c (literalSectorConstant s M) s :=
    (actualModerateSectorConstant_pos c (literalSectorConstant s M) s hc
      (le_max_left _ _)).le
  obtain ⟨H, hH, htail⟩ := moderateMajorant_dominated_moderate_tail hconstant s hη
  refine ⟨H, hH, ?_⟩
  intro N K hN hK n hn owner d S t
  apply htail (∑ f, n f)
    (fun h => literalActualMapDefectSum (N := N) (K := K)
      (owner h) (d h) n (S h)) t
  intro h _hht hHh hModerate
  have hh : 0 < h := by omega
  have ha : c * (h : ℝ) ≤ edgeScale N K :=
    moderate_scale_comparison hs hM n hModerate hn
  exact sum_literalActualMap_sectors_le hN hK s h hs hh c M hc hM.le ha n
    hModerate hn (owner h) (d h) (S h)

end
end GinibreProducts.Limits.ActualModerateGraphSum
