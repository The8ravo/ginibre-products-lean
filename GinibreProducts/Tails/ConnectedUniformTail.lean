import GinibreProducts.Tails.ActualUniformTail
import GinibreProducts.Ribbon.TraceWeightConnected

/-!
# The high-defect tail of the exact connected cumulant

The graph-defect coefficients are literal finite fibers of the connected
Wick matchings.  Reordering the compatibility, connectivity, and defect
conditions identifies those fibers with the constrained layer-count fibers.
The resulting tail bound retains the normalization of the Gaussian traces.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter

namespace GinibreProducts.Ribbon
noncomputable section
attribute [local instance] Classical.propDecidable

open Probability.LayerMatchings

/-- The same matching, with the compatibility and connectivity conditions
recorded in the two orders used by the layer and graph expansions. -/
def connectedActualDefectEquivGraphFiber
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ) (h : ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    {D : ActualDefectMatching K n h //
      Cumulants.TraceMatchingConnected K n D.val.val} ≃
      {M : Cumulants.CompatibleTraceConnectedMatching K n //
        (traceGraph K n M.val.val).defect = (h : ℤ)} where
  toFun D :=
    ⟨⟨⟨D.val.val.val, D.property⟩, D.val.val.property⟩, by
      change (traceGraph K n D.val.val.val).defect = (h : ℤ)
      rw [traceGraph_defect K n D.val.val.val hK hn]
      simpa only [actualMatchingDefect, Nat.cast_mul, Nat.cast_sum]
        using D.val.property⟩
  invFun M :=
    ⟨⟨⟨M.val.val.val, M.val.property⟩, by
      change ((K * ∑ j, n j : ℕ) : ℤ) -
          (WickQuotient.traceVertexCount K n M.val.val.val : ℤ) = (h : ℤ)
      have hd := M.property
      rw [traceGraph_defect K n M.val.val.val hK hn] at hd
      simpa only [Nat.cast_mul, Nat.cast_sum] using hd⟩, M.val.val.property⟩
  left_inv D := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv M := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- No quotient or symmetry factor occurs in changing the order of the
three matching constraints. -/
theorem connectedGraphDefectCount_eq_card_actualDefect
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ) (h : ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    connectedGraphDefectCount K n (h : ℤ) =
      Fintype.card {D : ActualDefectMatching K n h //
        Cumulants.TraceMatchingConnected K n D.val.val} := by
  unfold connectedGraphDefectCount
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr
    (connectedActualDefectEquivGraphFiber K n h hK hn)).symm

/-- The grouped graph term equals the original normalized vertex-power
sum in that defect, with connectedness as the actual matching predicate. -/
theorem connectedGraphDefect_weight_eq_actualDefect_vertex_sum
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) (h : ℕ)
    (hN : 0 < N) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (lambda K)⁻¹ ^ (∑ j, n j) *
        ((connectedGraphDefectCount K n (h : ℤ) : ℝ) * (N : ℝ) ^ (-(h : ℤ))) =
      rho K ^ (∑ j, n j) * (N : ℝ)⁻¹ ^ (K * ∑ j, n j) *
        (∑ M : {D : ActualDefectMatching K n h //
            Cumulants.TraceMatchingConnected K n D.val.val},
          (N : ℝ) ^ WickQuotient.traceVertexCount K n M.val.val.val) := by
  rw [constrained_actualDefect_vertex_sum_eq_scaled_card N K n hN h
    (fun D => Cumulants.TraceMatchingConnected K n D.val.val)]
  rw [← connectedGraphDefectCount_eq_card_actualDefect K n h hK hn]
  simp only [rho, zpow_neg, zpow_natCast, inv_pow]
  ring

/-- The complete range of natural high defects tends to zero uniformly on
each fixed power window. All terms after this range have zero actual count. -/
theorem connectedGraphDefect_full_high_range_uniformly_small
    {s : ℕ} {K : ℕ → ℕ} (hK : sublinearFactors K) (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n →
        (lambda (K N))⁻¹ ^ (∑ j, n j) *
          (∑ i ∈ Finset.range ((K N) * (∑ j, n j) + 1),
            (connectedGraphDefectCount (K N) n
              (((6 * (∑ j, n j) + 1) + i : ℕ) : ℤ) : ℝ) *
                (N : ℝ) ^ (-(((6 * (∑ j, n j) + 1) + i : ℕ) : ℤ))) < η := by
  filter_upwards
    [constrained_actualDefect_vertex_powerWindow_full_tail_uniformly_small
      hK hs hε hεM hη, eventually_gt_atTop 0] with N htail hN
  intro n hw
  have hKn : 0 < K N := hK.1 N hN
  have hn : ∀ j, 0 < n j := fun j => (hw j).1
  have heq :
      (lambda (K N))⁻¹ ^ (∑ j, n j) *
        (∑ i ∈ Finset.range ((K N) * (∑ j, n j) + 1),
          (connectedGraphDefectCount (K N) n
            (((6 * (∑ j, n j) + 1) + i : ℕ) : ℤ) : ℝ) *
              (N : ℝ) ^ (-(((6 * (∑ j, n j) + 1) + i : ℕ) : ℤ))) =
        ∑ i ∈ Finset.range ((K N) * (∑ j, n j) + 1),
          rho (K N) ^ (∑ j, n j) *
            (N : ℝ)⁻¹ ^ ((K N) * ∑ j, n j) *
              (∑ A : {D : ActualDefectMatching (K N) n
                  ((6 * (∑ j, n j) + 1) + i) //
                    Cumulants.TraceMatchingConnected (K N) n D.val.val},
                (N : ℝ) ^ WickQuotient.traceVertexCount (K N) n A.val.val.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact connectedGraphDefect_weight_eq_actualDefect_vertex_sum
      N (K N) n ((6 * (∑ j, n j) + 1) + i) hN hKn hn
  rw [heq]
  exact htail n hw (fun _ D => Cumulants.TraceMatchingConnected (K N) n D.val.val)

/-- The actual graph-defect image has no value above the number of Wick
edges, including in the zero-power case. -/
theorem connectedGraphDefectImage_le_edgeCount
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j)
    {h : ℤ} (hh : h ∈ connectedGraphDefectImage K n) :
    h ≤ ((K * ∑ j, n j : ℕ) : ℤ) := by
  obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hh
  rw [traceGraph_defect K n M.val.val hK hn]
  simp only [Nat.cast_mul, Nat.cast_sum]
  have hv : (0 : ℤ) ≤
      (WickQuotient.traceVertexCount K n M.val.val : ℤ) := by
    exact_mod_cast Nat.zero_le (WickQuotient.traceVertexCount K n M.val.val)
  omega

/-- Coefficients beyond the actual edge-count support vanish exactly. -/
theorem connectedGraphDefectCount_eq_zero_of_edgeCount_lt
    {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j)
    {h : ℤ} (hh : ((K * ∑ j, n j : ℕ) : ℤ) < h) :
    connectedGraphDefectCount K n h = 0 := by
  by_contra hzero
  have hmem := (connectedGraphDefectCount_pos_iff_mem_image K n h).mp
    (Nat.pos_of_ne_zero hzero)
  have hle := connectedGraphDefectImage_le_edgeCount K n hK hn hmem
  omega

/-- Every exact grouped tail has nonnegative terms. -/
theorem connectedGraphDefectImage_tail_nonneg
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) (H : ℕ) (hK : 0 < K) :
    0 ≤ (lambda K)⁻¹ ^ (∑ j, n j) *
      (∑ h ∈ (connectedGraphDefectImage K n).filter (fun h => (H : ℤ) < h),
        (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h)) := by
  apply mul_nonneg (pow_nonneg (rho_pos hK).le _)
  apply Finset.sum_nonneg
  intro h _
  exact mul_nonneg (Nat.cast_nonneg _)
    (zpow_nonneg (Nat.cast_nonneg N) _)

/-- The high-defect part of the actual integer defect image is bounded by
the complete natural high-defect range, by an injective change of index. -/
theorem connectedGraphDefectImage_high_tail_le_range
    {s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (lambda K)⁻¹ ^ (∑ j, n j) *
        (∑ h ∈ (connectedGraphDefectImage K n).filter
            (fun h => ((6 * (∑ j, n j) : ℕ) : ℤ) < h),
          (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h)) ≤
      (lambda K)⁻¹ ^ (∑ j, n j) *
        (∑ i ∈ Finset.range (K * (∑ j, n j) + 1),
          (connectedGraphDefectCount K n
            (((6 * (∑ j, n j) + 1) + i : ℕ) : ℤ) : ℝ) *
              (N : ℝ) ^ (-(((6 * (∑ j, n j) + 1) + i : ℕ) : ℤ))) := by
  let p : ℕ := ∑ j, n j
  let H : ℕ := 6 * p + 1
  let t := (connectedGraphDefectImage K n).filter
    (fun h => ((6 * p : ℕ) : ℤ) < h)
  let index : ℤ → ℕ := fun h => h.toNat - H
  let f : ℕ → ℝ := fun i =>
    (connectedGraphDefectCount K n ((H + i : ℕ) : ℤ) : ℝ) *
      (N : ℝ) ^ (-((H + i : ℕ) : ℤ))
  have hindex (h : ℤ) (hh : h ∈ t) : ((H + index h : ℕ) : ℤ) = h := by
    have hlo : ((6 * p : ℕ) : ℤ) < h := (Finset.mem_filter.mp hh).2
    dsimp [index, H]
    omega
  have hinj : Set.InjOn index t := by
    intro h hh k hk heq
    have hh' := hindex h hh
    have hk' := hindex k hk
    omega
  have hsubset : t.image index ⊆ Finset.range (K * p + 1) := by
    intro i hi
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hi
    have hup := connectedGraphDefectImage_le_edgeCount K n hK hn
      (Finset.mem_filter.mp hh).1
    have hid := hindex h hh
    dsimp [index] at hid
    change h.toNat - H ∈ Finset.range (K * p + 1)
    rw [Finset.mem_range]
    change h ≤ ((K * p : ℕ) : ℤ) at hup
    omega
  have hscale : 0 ≤ (lambda K)⁻¹ ^ (∑ j, n j) :=
    pow_nonneg (rho_pos hK).le _
  apply mul_le_mul_of_nonneg_left _ hscale
  change (∑ h ∈ t, (connectedGraphDefectCount K n h : ℝ) *
    (N : ℝ) ^ (-h)) ≤ ∑ i ∈ Finset.range (K * p + 1), f i
  calc
    _ = ∑ i ∈ t.image index, f i := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro h hh
      dsimp [f]
      have hi : (H : ℤ) + (index h : ℤ) = h := by
        simpa only [Nat.cast_add] using hindex h hh
      rw [hi]
    _ ≤ ∑ i ∈ Finset.range (K * p + 1), f i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro i _ _
      dsimp [f]
      exact mul_nonneg (Nat.cast_nonneg _)
        (zpow_nonneg (Nat.cast_nonneg N) _)

/-- The literal high-defect part of the grouped connected cumulant tends
to zero uniformly for all admissible power vectors. -/
theorem connectedGraphDefectImage_high_tail_uniformly_small
    {s : ℕ} {K : ℕ → ℕ} (hK : sublinearFactors K) (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n →
        (lambda (K N))⁻¹ ^ (∑ j, n j) *
          (∑ h ∈ (connectedGraphDefectImage (K N) n).filter
              (fun h => ((6 * (∑ j, n j) : ℕ) : ℤ) < h),
            (connectedGraphDefectCount (K N) n h : ℝ) * (N : ℝ) ^ (-h)) < η := by
  filter_upwards [connectedGraphDefect_full_high_range_uniformly_small
    hK hs hε hεM hη, eventually_gt_atTop 0] with N htail hN
  intro n hw
  exact lt_of_le_of_lt
    (connectedGraphDefectImage_high_tail_le_range N (K N) n
      (hK.1 N hN) (fun j => (hw j).1))
    (htail n hw)

/-- The same complete high-defect estimate in the absolute-value form
used when truncating the exact connected cumulant. -/
theorem abs_connectedGraphDefectImage_high_tail_uniformly_small
    {s : ℕ} {K : ℕ → ℕ} (hK : sublinearFactors K) (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n →
        |(lambda (K N))⁻¹ ^ (∑ j, n j) *
          (∑ h ∈ (connectedGraphDefectImage (K N) n).filter
              (fun h => ((6 * (∑ j, n j) : ℕ) : ℤ) < h),
            (connectedGraphDefectCount (K N) n h : ℝ) * (N : ℝ) ^ (-h))| < η := by
  filter_upwards [connectedGraphDefectImage_high_tail_uniformly_small
    hK hs hε hεM hη, eventually_gt_atTop 0] with N htail hN
  intro n hw
  rw [abs_of_nonneg (connectedGraphDefectImage_tail_nonneg
    N (K N) n (6 * (∑ j, n j)) (hK.1 N hN))]
  exact htail n hw

end
end GinibreProducts.Ribbon
