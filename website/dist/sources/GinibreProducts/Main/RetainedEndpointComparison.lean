import GinibreProducts.Main.DefectTails
import GinibreProducts.Ribbon.RetainedEndpointKernel
import GinibreProducts.Limits.RetainedEndpointSector
import GinibreProducts.Main.ExceptionalComparisons
import GinibreProducts.Limits.RetainedEndpointDiagramLimit
import GinibreProducts.Limits.RetainedModerateBound
import GinibreProducts.Tails.RetainedMapBound

set_option autoImplicit false

section

/-! The exact normalized positive Wick terms in the endpoint representation. -/

open scoped BigOperators

namespace GinibreProducts.RetainedDiagramComparison
noncomputable section

open Ribbon.ActualMapClass Ribbon.RetainedTracePacket
open Ribbon.TraceRetainedClassFibre DefectTruncation

/-- The normalized contribution of one retained marked diagram. -/
def diagramTerm {s h : ℕ} (hs : 0 < s) (_hh : 0 < h)
    (q : RetainedMapIndex s h) (N K : ℕ) (n : Fin s → ℕ) : ℝ :=
  if hK : 0 < K then
    if hn : ∀ j, 0 < n j then
      (lambda K)⁻¹ ^ (∑ j, n j) *
        ((Nat.card (Fibre hs hK hn q) : ℝ) * (N : ℝ) ^ (-(h : ℤ)))
    else 0
  else 0

/-- The original positive defect splits by actual retained marked diagrams. -/
theorem defectTerm_eq_sum_diagramTerms {s h N K : ℕ} {n : Fin s → ℕ}
    (hs : 0 < s) (hh : 0 < h) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    defectTerm N K n (h : ℤ) = ∑ q : RetainedMapIndex s h, diagramTerm hs hh q N K n := by
  simp only [defectTerm, connectedGraphDefectCount_eq_sum_classFibres hs hK hn,
    Nat.cast_sum, diagramTerm, dif_pos hK, dif_pos hn, Finset.sum_mul, Finset.mul_sum]

/-- The count of an actual retained marked diagram is given by the
endpoint-assignment coefficients, with its original normalization. -/
theorem diagramTerm_eq_endpointDiagramCount {s h N K : ℕ} [NeZero K] {n : Fin s → ℕ}
    (hs : 0 < s) (hh : 0 < h) (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (q : RetainedMapIndex s h) :
    diagramTerm hs hh q N K n =
      (lambda K)⁻¹ ^ (∑ j, n j) *
        (endpointDiagramCount (K := K) q n * (N : ℝ) ^ (-(h : ℤ))) := by
  simp only [diagramTerm, dif_pos hK, dif_pos hn]
  rw [natCard_fibre_eq_endpointDiagramCount q hs n hK hn]

/-- Every positive defect in the connected expansion is a sum of the
endpoint-assignment coefficients of the retained diagrams. -/
theorem defectTerm_eq_sum_endpointDiagramCounts {s h N K : ℕ} [NeZero K] {n : Fin s → ℕ}
    (hs : 0 < s) (hh : 0 < h) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    defectTerm N K n (h : ℤ) =
      ∑ q : RetainedMapIndex s h, (lambda K)⁻¹ ^ (∑ j, n j) *
        (endpointDiagramCount (K := K) q n * (N : ℝ) ^ (-(h : ℤ))) := by
  rw [defectTerm_eq_sum_diagramTerms hs hh hK hn]
  exact Finset.sum_congr rfl fun q _ => diagramTerm_eq_endpointDiagramCount hs hh hK hn q

open Estimates Limits.RetainedGraphIntegral

local instance actualEdgeFintype {s h : ℕ} (q : RetainedMapIndex s h) :
    Fintype (representative q).map.Edge := Fintype.ofFinite _

theorem diagramTerm_eq_endpointSectors {s h N K : ℕ} [NeZero K] {n : Fin s → ℕ}
    (hs : 0 < s) (hh : 0 < h) (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (q : RetainedMapIndex s h) :
    diagramTerm hs hh q N K n = (N : ℝ) ^ (-(h : ℝ)) *
      ∑ J : Finset (representative q).map.Edge,
        ∑ m : LiteralSideCounts (sideDimensions (representative q)) n,
          endpointSectorCoefficient q K J n m := by
  have hp : (N : ℝ) ^ (-(h : ℤ)) = (N : ℝ) ^ (-(h : ℝ)) := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
  rw [diagramTerm_eq_endpointDiagramCount hs hh hK hn q, hp, ← mul_assoc,
    endpointDiagramCount_eq_absorbed]
  change (rho K ^ (∑ j, n j) * absorbedEndpointDiagramCount (K := K) q n) * _ = _
  rw [weighted_absorbedEndpointDiagramCount_eq_sectors]
  exact mul_comm _ _

end

end GinibreProducts.RetainedDiagramComparison

end

section

/-! Trace comparison from the retained diagram count and its endpoint kernel. -/

open Filter
open scoped BigOperators

namespace GinibreProducts.RetainedDiagramComparison

open Ribbon.ActualMapClass Ribbon.RetainedTracePacket Limits.RetainedGraphIntegral
open DefectTruncation ProfileComparison UniformAssembly

theorem diagramTerm_uniformlyCloseOn_endpointProfile
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s h : ℕ} (hs : 0 < s) (hh : 0 < h)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) (q : RetainedMapIndex s h) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => diagramTerm hs hh q N (K N) n)
      (fun N n => endpointDiagramProfile q (normalizedPowers N (K N) n)) := by
  intro η hη
  filter_upwards [endpointSectorDiagram_limit q hK hε hεM.le η hη, eventually_gt_atTop 0]
    with N hlimit hN
  intro n hn
  letI : NeZero (K N) := ⟨(hK.1 N hN).ne'⟩
  rw [diagramTerm_eq_endpointSectors hs hh (hK.1 N hN) (fun j => (hn j).1) q]
  exact hlimit n hn

/-- The endpoint profile of each retained diagram gives
comparison and uniform bounds for the corresponding positive-defect sector. -/
private theorem positiveDefect_matched_bounds
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s h : ℕ} (hs : 0 < s) (hh : 0 < h)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n (h : ℤ))
      (fun N n => defectTerm N 1 (matchedPowers (K N) n) (h : ℤ)) ∧
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => defectTerm N (K N) n (h : ℤ)) := by
  let S : (Fin s → ℝ) → ℝ := fun x => ∑ q : RetainedMapIndex s h, endpointDiagramProfile q x
  have hS : ContinuousOn S (positiveTimes s) :=
    continuousOn_finsetSum _ (fun q _ => continuousOn_endpointDiagramProfile q)
  have hprofile {K' : ℕ → ℕ} (hK' : sublinearFactors K') {ε' M' : ℝ}
      (hε' : 0 < ε') (hε'M' : ε' < M') :
      UniformlyCloseOn atTop (tracePowerWindow K' s ε' M')
        (fun N n => defectTerm N (K' N) n (h : ℤ))
        (fun N n => S (normalizedPowers N (K' N) n)) := by
    intro η hη
    have hsum := uniformlyCloseOn_finset_sum Finset.univ _ _
      (fun q _ => diagramTerm_uniformlyCloseOn_endpointProfile hK' hs hh hε' hε'M' q)
    filter_upwards [hsum η hη, eventually_gt_atTop 0] with N hb hN
    intro n hn
    rw [defectTerm_eq_sum_diagramTerms hs hh (hK'.1 N hN) (fun j => (hn j).1)]
    exact hb n hn
  exact profile_matched_bounds (T := fun N K n => defectTerm N K n (h : ℤ)) hK hε hS
    (hprofile hK hε hεM)
    (hprofile sublinearFactors_one (ε' := ε / 2) (M' := M + 1) (half_pos hε) (by linarith))

/-- Every fixed defect is controlled by the common retained-diagram profiles
and the exact exceptional tree and cycle counts. -/
theorem fixedDefect_matched_bounds
    {K : ℕ → ℕ} (hK : sublinearFactors K) {r : ℕ} (hr : 0 < r)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) (h : ℤ) (hh : -1 ≤ h) :
    UniformlyCloseOn atTop (tracePowerWindow K r ε M)
      (fun N n => defectTerm N (K N) n h)
      (fun N n => defectTerm N 1 (matchedPowers (K N) n) h) ∧
    EventuallyBoundedOn atTop (tracePowerWindow K r ε M)
      (fun N n => defectTerm N (K N) n h) := by
  by_cases htree : h = -1
  · subst h
    exact ActualTreeComparison.defectTerm_neg_one_matched_bounds hK hr hε
  by_cases hcycle : h = 0
  · subst h
    exact ActualCycleComparison.defectTerm_zero_matched_bounds hK hr hε
  have hpos : 0 < h.toNat := by omega
  have hcast : (h.toNat : ℤ) = h := by omega
  simpa only [hcast] using
    positiveDefect_matched_bounds hK hr hpos hε hεM

section Moderate

noncomputable section

open Estimates Limits Tails

/-- The per-diagram estimate gives a single summable bound for the original
moderate Wick sum. -/
private theorem eventuallyModerateDominated_of_retainedDiagramBound {K : ℕ → ℕ}
    (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M C : ℝ} (hC : 0 ≤ C)
    (hDiagram : ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ, powerWindow N (K N) ε M n →
      ∀ (h : ℕ) (hh : 0 < h), h ≤ 6 * ∑ j, n j → ∀ q : RetainedMapIndex s h,
        diagramTerm hs hh q N (K N) n ≤ (C * (h : ℝ) ^ (-3 / 2 : ℝ)) ^ h) :
    ∃ C' : ℝ, 0 ≤ C' ∧ EventuallyModerateDominated K s ε M C' := by
  obtain ⟨A, hA⟩ := card_retainedMapIndex_le s hs
  refine ⟨2 * (A : ℝ) * C, by positivity, ?_⟩
  filter_upwards [hDiagram, eventually_gt_atTop 0] with N hbound hN
  intro n hn h hpos hmax
  have hh : 0 < h.toNat := by omega
  have hhmax : h.toNat ≤ 6 * ∑ j, n j := by omega
  have hcast : ((h.toNat : ℕ) : ℤ) = h := by omega
  have hc : Fintype.card (RetainedMapIndex s h.toNat) ≤ (A * h.toNat) ^ h.toNat := by
    simpa only [Nat.card_eq_fintype_card] using hA h.toNat hh
  calc
    defectTerm N (K N) n h =
        ∑ q : RetainedMapIndex s h.toNat, diagramTerm hs hh q N (K N) n := by
      simpa only [hcast] using defectTerm_eq_sum_diagramTerms (N := N) (n := n)
        hs hh (hK.1 N hN) (fun j => (hn j).1)
    _ ≤ moderateMajorant (2 * (A : ℝ) * C) s h.toNat :=
      retainedModerateDiagramSum_le hh hc _ hC (hbound n hn h.toNat hh hhmax)


local instance tailEdgeFintype {s h : ℕ} (q : RetainedMapIndex s h) :
    Fintype (representative q).map.Edge := Fintype.ofFinite _
local instance tailEdgeDecidableEq {s h : ℕ} (q : RetainedMapIndex s h) :
    DecidableEq (representative q).map.Edge := Classical.decEq _

set_option maxHeartbeats 1200000 in
/-- Apply the binomial majorant to the actual endpoint coefficient of
each retained diagram. The edge exponential uses one constant for all diagrams. -/
theorem retainedEndpointModerateDominated
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) :
    ∃ D : ℝ, 0 ≤ D ∧ EventuallyModerateDominated K s ε M D := by
  classical
  obtain ⟨C₀, hC₀, hbound⟩ := endpointSectorCoefficient_le
  let C := max 1 C₀
  have hC : 1 ≤ C := le_max_left _ _
  have hC_nonneg : 0 ≤ C := zero_le_one.trans hC
  let B : ℝ := C * (44 : ℝ) ^ (2 + s)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))
  obtain ⟨D, hD, hBound⟩ := retainedModerateDiagram_of_windowEnvelope hs hε (hε.trans hεM) hB
  apply eventuallyModerateDominated_of_retainedDiagramBound hK hs hD
  filter_upwards [eventually_gt_atTop 0] with N hN
  intro n hn h hh hmoderate q
  let E := q.1.val
  let A := representative q
  let d := sideDimensions A
  let S := retainedIncidence A
  letI : NeZero (K N) := ⟨(hK.1 N hN).ne'⟩
  have hRange := Finset.mem_Icc.mp q.1.property
  have hE : 0 < E := by dsimp [E]; omega
  have hSize : E ≤ 3 * h + s := hRange.2
  let c (_ : Finset A.map.Edge) (r : Fin s) : ℝ := 1 / 2 + (d r : ℝ) / 4
  let a (J : Finset A.map.Edge) : ℝ :=
    (N : ℝ) ^ (-(h : ℤ)) * ∑ m : LiteralSideCounts d n, endpointSectorCoefficient q (K N) J n m
  have hModes : Fintype.card (Finset A.map.Edge) ≤ 2 ^ E := by
    rw [Fintype.card_finset, edge_card A]
  have hExp (J : Finset A.map.Edge) : ∑ r, c J r ≤ 3 / 2 * (h : ℝ) + s := by
    have hExponent := markedCornerGraph_binomial_exponent_sum_le d S
    rw [Fintype.card_fin, edge_card A] at hExponent
    have hSize' : (E : ℝ) ≤ 3 * (h : ℝ) + s := by exact_mod_cast hSize
    exact hExponent.trans (by dsimp [E] at hSize' ⊢; linarith)
  have hMode (J : Finset A.map.Edge) : a J ≤
      B ^ E * (((K N : ℝ) + 1) / (N : ℝ)) ^ h *
        ∏ r, Ring.multichoose (c J r) (n r) := by
    apply normalizedMode_le_of_faceEnvelope hE hC_nonneg _ (fun r => multichoose_nonneg (by positivity) _)
    have hsum : (∑ m : LiteralSideCounts d n, endpointSectorCoefficient q (K N) J n m) ≤
        C ^ E * ((K N : ℝ) + 1) ^ h * markedCornerGraphSum d S J n := by
      rw [markedCornerGraphSum, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => (hbound q (hK.1 N hN) J n m).trans ?_
      have := markedCornerGraphTerm_nonneg d S J n m
      gcongr
      exact le_max_right 1 C₀
    have hbin := markedCornerGraphSum_le_prod_binomial d S J n
    rw [Fintype.card_fin, edge_card A] at hbin
    simpa only [mul_assoc] using hsum.trans (mul_le_mul_of_nonneg_left hbin (by positivity))
  have hp : (N : ℝ) ^ (-(h : ℝ)) = (N : ℝ) ^ (-(h : ℤ)) := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
  rw [diagramTerm_eq_endpointSectors hs hh (hK.1 N hN) (fun j => (hn j).1) q,
    hp, Finset.mul_sum]
  exact hBound hN (hK.1 N hN) hh hSize n hn hmoderate hModes c a
    (fun J r => by dsimp [c]; positivity) hExp hMode


end
end Moderate

/-- The full image tail follows from the moderate and large defect bounds. -/
theorem retainedEndpointUniformImageTails
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) : UniformImageTails K s ε M := by
  obtain ⟨C, hC, hdom⟩ := retainedEndpointModerateDominated hK hs hε hεM
  exact uniformImageTails_of_eventuallyModerateDominated hK hs hε hεM hC hdom

/-- The same retained profiles and tails bound the connected moments. -/
theorem retainedEndpointConnected_eventuallyBoundedOn
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) :
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => Cumulants.traceConnectedSum N (K N) n Finset.univ) := by
  exact fullConnected_eventuallyBoundedOn_of_truncations hK hs
    (lowCutoff_eventuallyBoundedOn_of_fixedDefects fun h hh =>
      (fixedDefect_matched_bounds hK hs hε hεM h hh).2)
    (retainedEndpointUniformImageTails hK hs hε hεM)

end GinibreProducts.RetainedDiagramComparison

end
