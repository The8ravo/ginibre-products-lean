import GinibreProducts.Ribbon.BivalentOneFaceEndpoint
import GinibreProducts.Ribbon.AnnulusEndpointEvaluation
import GinibreProducts.Ribbon.TwoVertexEndpointTransport
import GinibreProducts.Series.CycleEndpointCoefficients

/-! Exact cycle counts from the retained marked endpoint formula. -/

set_option autoImplicit false
open scoped BigOperators Matrix

namespace GinibreProducts.ActualCycleCounts
noncomputable section

open Ribbon.ActualMapClass Ribbon.RetainedTracePacket

theorem oneFaceCycleCount (K n : ℕ) (hK : 0 < K) (hn : 0 < n) :
    (Ribbon.connectedGraphDefectCount K (fun _ : Fin 1 => n) (0 : ℤ) : ℚ) =
      oneFaceCycleCoefficient K n := by
  letI : NeZero K := ⟨hK.ne'⟩
  have hcount := connectedGraphDefectCount_eq_sum_endpointDiagramCounts (h := 0)
    (by decide : 0 < 1) (fun _ : Fin 1 => n) hK (fun _ => hn)
  rw [sum_retainedMapIndex_zero_one, endpointDiagramCount_oneFace_eq_trace,
    oneFaceCycleCoefficient_eq_endpoint_trace K n hn] at hcount
  exact_mod_cast hcount

theorem twoFaceCycleCount (K : ℕ) (n : Fin 2 → ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (Ribbon.connectedGraphDefectCount K n (0 : ℤ) : ℚ) = twoFaceCycleCoefficient K (n 0) (n 1) := by
  letI : NeZero K := ⟨hK.ne'⟩
  let T := edgeTransfer (R := ℝ) K
  let R := (1 - T)⁻¹
  let D := (PowerSeries.X : BivariateSeries ℝ) • matrixCoeffDerivative T
  have hloop (b : Bool) :
      endpointDiagramCount (K := K) (retainedMapIndexZeroTwoEquiv (false, b)) n =
        bivariateCoeff (n 0) (n 1) (R * matrixEulerV D).trace := by
    have hE : (retainedMapIndexZeroTwoEquiv (false, b)).1.val = 1 := by
      rw [retainedMapIndexZeroTwoEquiv_apply_false]
    exact loopEndpointCount_eq_trace _ (loopEndpointChartOf_edge_eq_one _ hE) n
  have hpair (b : Bool) :
      endpointDiagramCount (K := K) (retainedMapIndexZeroTwoEquiv (true, b)) n =
        bivariateCoeff (n 0) (n 1) (R * matrixEulerV T * R * D).trace := by
    have hE : (retainedMapIndexZeroTwoEquiv (true, b)).1.val = 2 := by
      rw [retainedMapIndexZeroTwoEquiv_apply_true]
    obtain ⟨_, ⟨C⟩⟩ := exists_twoVertexEndpointChart _ hE
    exact twoVertexEndpointCount_eq_trace _ C n
  have hreal : (Ribbon.connectedGraphDefectCount K n (0 : ℤ) : ℝ) =
      (twoFaceCycleCoefficient K (n 0) (n 1) : ℝ) := by
    have hcount := connectedGraphDefectCount_eq_sum_endpointDiagramCounts (h := 0)
      (by decide : 0 < 2) n hK hn
    simp only [Nat.cast_zero] at hcount
    rw [hcount, sum_retainedMapIndex_zero_two,
      twoFaceCycleCoefficient_eq_endpoint_traces K _ _ (hn 0) (hn 1)]
    simp only [Fintype.sum_bool, hloop, hpair, bivariateCoeff, map_add]
    ring
  exact_mod_cast hreal

theorem oneFaceCycleCount_eq_diagonalLog (K n : ℕ) (hK : 0 < K) (hn : 0 < n) :
    (Ribbon.connectedGraphDefectCount K (fun _ : Fin 1 => n) (0 : ℤ) : ℚ) =
      (n : ℚ) / 2 * PowerSeries.coeff n
        (-PowerSeries.logOf (bivariateDiagonal (1 - edgeTransfer (R := ℚ) K).det)) := by
  rw [oneFaceCycleCount K n hK hn, edgeTransfer_det, chainContinuant_map]
  simp only [bivariateFussLeft, bivariateFussRight,
    bivariateDiagonal_bivariateUMap, bivariateDiagonal_bivariateVMap]
  exact (oneFaceCycleCoefficient_eq_diagonalLog K n).symm

theorem twoFaceCycleCount_eq_determinantLog (K : ℕ) (n : Fin 2 → ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (Ribbon.connectedGraphDefectCount K n (0 : ℤ) : ℚ) =
      2 * (n 0 : ℚ) * (n 1 : ℚ) * bivariateCoeff (n 0) (n 1)
        (-PowerSeries.logOf (1 - edgeTransfer (R := ℚ) K).det) := by
  rw [twoFaceCycleCount K n hK hn,
    twoFaceCycleCoefficient_eq_determinant_log K (n 0) (n 1) (hn 0) (hn 1),
    edgeTransfer_det, cycleBivariateDeterminant]

/-- The Möbius count is the sum of the annular counts with the two markings
removed and the single boundary marked. -/
theorem oneFaceCycleCount_eq_annularSum (K n : ℕ) (hK : 0 < K) (hn : 0 < n) :
    (Ribbon.connectedGraphDefectCount K (fun _ : Fin 1 => n) (0 : ℤ) : ℚ) =
      (n : ℚ) / 4 * ∑ j ∈ Finset.Icc 1 (n - 1),
        (Ribbon.connectedGraphDefectCount K (Fin.cases j (fun _ : Fin 1 => n - j))
          (0 : ℤ) : ℚ) / ((j : ℚ) * (n - j : ℕ)) := by
  rw [oneFaceCycleCount K n hK hn, oneFaceCycleCoefficient_eq_annularSum K n hK]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hh := Finset.mem_Icc.mp hj
  have hq : 0 < n - j := by omega
  have hpos (i : Fin 2) : 0 < Fin.cases j (fun _ : Fin 1 => n - j) i :=
    Fin.cases hh.1 (fun _ => by simpa only [Fin.cases_succ] using hq) i
  have h₁ : Fin.cases j (fun _ : Fin 1 => n - j) (1 : Fin 2) = n - j := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by decide, Fin.cases_succ]
  simpa only [Fin.cases_zero, h₁] using congrArg (fun q : ℚ => q / ((j : ℚ) * (n - j : ℕ)))
    (twoFaceCycleCount K _ hK hpos).symm

end
end GinibreProducts.ActualCycleCounts
