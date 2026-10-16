import GinibreProducts.Ribbon.PositiveTracePacket
import GinibreProducts.Ribbon.TraceConnected

/-!
# Original connected Wick matchings decoded from positive packets

The exact defect follows from the intrinsic edge and vertex counts of the
prescribed actual map class. Connectivity of the original trace matching
is derived from its actual incidence graph.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.PositiveTracePacket
noncomputable section

open TraceExpansion
open Limits.ActualModerateGraphSum

variable {s h K : ℕ} [NeZero K] {hs : 0 < s}
    {q : TracePositiveClassFibre.ClassIndex s h}

theorem canonical_defect (q : TracePositiveClassFibre.ClassIndex s h) :
    (presentation q.2).flagMap.toMultigraph.defect = (h : ℤ) := by
  let R := TracePositiveClassFibre.representative q
  change R.map.toMultigraph.defect = (h : ℤ)
  unfold FiniteMultigraph.defect
  rw [R.edgeCount_eq, R.vertexCount_eq]
  have hE := (Finset.mem_Icc.mp q.1.property).1
  change h + 1 ≤ q.1.val at hE
  omega

namespace Packet

variable (P : Packet hs q.2 K)

theorem matching_defect_h : (traceGraph K P.powers P.matching).defect = (h : ℤ) :=
  P.matching_defect.trans (canonical_defect q)

theorem matching_traceConnected : Cumulants.TraceMatchingConnected K P.powers P.matching := by
  apply (traceFlagMap_connected_iff_traceMatchingConnected K P.powers P.matching
    (traceWordLength_pos_of_pos K P.powers (NeZero.pos K) P.powers_pos)).mp
  exact (traceFlagMap K P.powers P.matching).system_connected_of_toMultigraph_connected
    P.matching_connected

def compatibleMatching : Cumulants.CompatibleTraceConnectedMatching K P.powers :=
  ⟨⟨P.matching, P.matching_traceConnected⟩, P.matching_compatible⟩

def positiveMatching : TracePositiveClassFibre.Matching K P.powers h :=
  ⟨P.compatibleMatching, P.matching_defect_h⟩

@[simp] theorem positiveMatching_val : P.positiveMatching.val.val.val = P.matching := rfl

def decodeMatching : Σ n : Fin s → ℕ, TracePositiveClassFibre.Matching K n h :=
  ⟨P.powers, P.positiveMatching⟩

end Packet

namespace PacketAt

variable {n : Fin s → ℕ}

/-- The transport changes only the proved perimeter index. All literal
trace slots and every partner are retained by the dependent equality. -/
def matching (P : PacketAt hs q.2 K n) : TracePositiveClassFibre.Matching K n h :=
  P.property ▸ P.val.positiveMatching

theorem matching_heq (P : PacketAt hs q.2 K n) : HEq P.matching P.val.positiveMatching := by
  rcases P with ⟨P, hp⟩
  subst n
  rfl

end PacketAt

end
end GinibreProducts.Ribbon.PositiveTracePacket
