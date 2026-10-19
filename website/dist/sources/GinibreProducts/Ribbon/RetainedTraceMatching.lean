import GinibreProducts.Ribbon.RetainedTracePacket
import GinibreProducts.Ribbon.TraceConnected

/-!
# Original connected Wick matchings from retained marked packets

The matching type records compatibility, connectivity and topological
index; it imposes no minimum-degree-three condition on the retained graph.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section

open TraceExpansion ActualMapClass

variable {s h K : ℕ} [NeZero K] {hs : 0 < s} {hh : 0 < h}
    {q : RetainedMapIndex s h}

namespace Packet

variable (P : Packet hs hh q K)

theorem matching_traceConnected : Cumulants.TraceMatchingConnected K P.powers P.matching := by
  apply (traceFlagMap_connected_iff_traceMatchingConnected K P.powers P.matching
    (traceWordLength_pos_of_pos K P.powers (NeZero.pos K) P.powers_pos)).mp
  exact (traceFlagMap K P.powers P.matching).system_connected_of_toMultigraph_connected
    P.matching_connected

def compatibleMatching : Cumulants.CompatibleTraceConnectedMatching K P.powers :=
  ⟨⟨P.matching, P.matching_traceConnected⟩, P.matching_compatible⟩

def positiveMatching : TracePositiveClassFibre.Matching K P.powers h :=
  ⟨P.compatibleMatching, P.matching_defect⟩

@[simp] theorem positiveMatching_val : P.positiveMatching.val.val.val = P.matching := rfl

def decodeMatching : Σ n : Fin s → ℕ, TracePositiveClassFibre.Matching K n h :=
  ⟨P.powers, P.positiveMatching⟩

end Packet

abbrev PacketAt (hs : 0 < s) (hh : 0 < h) (q : RetainedMapIndex s h)
    (K : ℕ) [NeZero K] (n : Fin s → ℕ) :=
  {P : Packet hs hh q K // P.powers = n}

namespace PacketAt

variable {n : Fin s → ℕ}

/-- Only the proved perimeter index is transported. -/
def matching (P : PacketAt hs hh q K n) : TracePositiveClassFibre.Matching K n h :=
  P.property ▸ P.val.positiveMatching

theorem matching_heq (P : PacketAt hs hh q K n) : HEq P.matching P.val.positiveMatching := by
  rcases P with ⟨P, hp⟩
  subst n
  rfl

end PacketAt

end
end GinibreProducts.Ribbon.RetainedTracePacket
