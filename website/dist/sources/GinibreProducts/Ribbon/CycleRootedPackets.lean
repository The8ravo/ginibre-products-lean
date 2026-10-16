import GinibreProducts.Ribbon.CycleTraceDecoding
import GinibreProducts.Ribbon.TraceZeroCore
import GinibreProducts.Ribbon.FlagConnectivity

/-!
# Actual lower-rooted cycle packets at prescribed trace powers

Every original cycle position, independent contour, and chosen peak
occurrence is retained.  The root is a literal lower occurrence at zero;
there is no quotient by rotations or by a smaller color period.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CycleRootedPackets

noncomputable section

open CycleTraceDecoding
open GinibreProducts.TraceExpansion GinibreProducts.Cumulants

variable {K : ℕ} [NeZero K] {τ : Bool}

abbrev RootedPacketAt (K : ℕ) [NeZero K] (τ : Bool)
    (n : Fin (faceCount τ) → ℕ) :=
  Σ N : ℕ, Σ W : CycleColoredContours.HeightWord K N,
    {P : Packet W τ // CycleColorBlocks.IsLower W.colors 0 ∧ P.powers = n}

private def castMatching {s : ℕ} {m n : Fin s → ℕ} (h : m = n)
    (M : Probability.PerfectMatching (MixedTraceSlots K m)) :
    Probability.PerfectMatching (MixedTraceSlots K n) := h ▸ M

omit [NeZero K] in
private theorem castMatching_compatible {s : ℕ} {m n : Fin s → ℕ} (h : m = n)
    (M : Probability.PerfectMatching (MixedTraceSlots K m))
    (hM : WickQuotient.traceColorCompatible K m M) :
    WickQuotient.traceColorCompatible K n (castMatching h M) := by
  subst n
  exact hM

omit [NeZero K] in
private theorem castMatching_connected {s : ℕ} {m n : Fin s → ℕ} (h : m = n)
    (M : Probability.PerfectMatching (MixedTraceSlots K m))
    (hM : (traceGraph K m M).Connected) :
    (traceGraph K n (castMatching h M)).Connected := by
  subst n
  exact hM

omit [NeZero K] in
private theorem castMatching_defect {s : ℕ} {m n : Fin s → ℕ} (h : m = n)
    (M : Probability.PerfectMatching (MixedTraceSlots K m))
    (hM : (traceGraph K m M).defect = 0) :
    (traceGraph K n (castMatching h M)).defect = 0 := by
  subst n
  exact hM

namespace RootedPacketAt

variable {n : Fin (faceCount τ) → ℕ} (P : RootedPacketAt K τ n)

def length : ℕ := P.1

def word : CycleColoredContours.HeightWord K P.length := P.2.1

def packet : Packet P.word τ := P.2.2.val

theorem isLower : CycleColorBlocks.IsLower P.word.colors 0 := P.2.2.property.1

theorem powers_eq : P.packet.powers = n := P.2.2.property.2

include P in
theorem powers_pos (j : Fin (faceCount τ)) : 0 < n j := by
  rw [← P.powers_eq]
  exact P.packet.powers_pos j

def matching : Probability.PerfectMatching (MixedTraceSlots K n) :=
  castMatching P.powers_eq P.packet.matching

theorem matching_compatible : WickQuotient.traceColorCompatible K n P.matching :=
  castMatching_compatible P.powers_eq P.packet.matching P.packet.matching_compatible

theorem matching_connected : (traceGraph K n P.matching).Connected :=
  castMatching_connected P.powers_eq P.packet.matching P.packet.matching_connected

theorem matching_defect : (traceGraph K n P.matching).defect = 0 :=
  castMatching_defect P.powers_eq P.packet.matching P.packet.matching_defect

theorem matching_traceConnected : TraceMatchingConnected K n P.matching :=
  (traceFlagMap_connected_iff_traceMatchingConnected K n P.matching
    (traceWordLength_pos_of_pos K n (NeZero.pos K) P.powers_pos)).mp
      ((traceFlagMap K n P.matching).system_connected_of_toMultigraph_connected
        P.matching_connected)

/-- The packet constructs an original zero-defect trace matching without
a supplied graph, word chart, or core witness. -/
def zeroMatching : TraceZeroCore.Matching K n :=
  ⟨⟨⟨P.matching, P.matching_traceConnected⟩, P.matching_compatible⟩, P.matching_defect⟩

@[simp] theorem zeroMatching_val : P.zeroMatching.1.1.1 = P.matching := rfl

end RootedPacketAt
end

end GinibreProducts.Ribbon.CycleRootedPackets
