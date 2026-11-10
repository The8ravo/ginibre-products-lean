import GinibreProducts.Limits.RetainedFixedDiagramLimit
import GinibreProducts.Limits.RetainedEndpointEnvelope
import GinibreProducts.Limits.RetainedEndpointRelative

/-! The fixed-diagram profile for the exact endpoint coefficient. -/

set_option autoImplicit false
open scoped BigOperators Topology
open Filter

namespace GinibreProducts.Limits.RetainedGraphIntegral
noncomputable section

open Ribbon ActualMapClass RetainedTracePacket Estimates UniformAssembly ProfileComparison

variable {s h : ℕ} (q : RetainedMapIndex s h)

local notation "A" => representative q
local notation "d" => sideDimensions (representative q)

local instance endpointLimitEdgeFintype : Fintype (A).map.Edge := Fintype.ofFinite _
local instance endpointLimitEdgeDecidableEq : DecidableEq (A).map.Edge := Classical.decEq _

def endpointDiagramProfile (x : Fin s → ℝ) : ℝ :=
  if q.1.val = 3 * h + s then
    (8 * Real.pi ^ (3 / 2 : ℝ)) ^ (-(h : ℝ)) * integral A x else 0

theorem continuousOn_endpointDiagramProfile :
    ContinuousOn (endpointDiagramProfile q) (positiveTimes s) := by
  unfold endpointDiagramProfile
  split_ifs
  · exact continuousOn_const.mul (continuousOn_integral A)
  · exact continuousOn_const

/-- The exact retained endpoint count converges to the diagram integral on
each positive compact trace-power window. -/
theorem endpointSectorDiagram_limit {K : ℕ → ℕ} (hK : sublinearFactors K)
    {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => (N : ℝ) ^ (-(h : ℝ)) *
        ∑ J : Finset (A).map.Edge, ∑ m : LiteralSideCounts d n, endpointSectorCoefficient q (K N) J n m)
      (fun N n => endpointDiagramProfile q (normalizedPowers N (K N) n)) := by
  classical
  have hq := (Finset.mem_Icc.mp q.1.property).1
  have hdefect : q.1.val - h + h = q.1.val := by omega
  unfold endpointDiagramProfile
  refine fixedDiagramLimit_of_local_coefficients A hK hdefect hε hεM
    (endpointSectorCoefficient q) ?_ ?_
  · obtain ⟨C, hC, hb⟩ := endpointSectorCoefficient_le
    refine ⟨C ^ q.1.val, pow_nonneg hC.le _, ?_⟩
    intro k hk J n m
    rw [abs_of_nonneg (endpointSectorCoefficient_nonneg q hk J n m)]
    exact hb q hk J n m
  · intro htyp η hη
    exact endpointSectorCoefficient_typical_relative q htyp η hη

end
end GinibreProducts.Limits.RetainedGraphIntegral
