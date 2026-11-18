import GinibreProducts.Ribbon.RetainedTracePacketDecoding
import GinibreProducts.Ribbon.RetainedTracePacketAcceptance
import GinibreProducts.Ribbon.RetainedTracePlanRecovery
import GinibreProducts.Ribbon.RetainedTracePacket
import GinibreProducts.Ribbon.RetainedCornerForestHistory
import GinibreProducts.Ribbon.RibbonContourNaturality
import GinibreProducts.Ribbon.BoundaryExpansionReturn
import GinibreProducts.Ribbon.PartialSignedContours
import GinibreProducts.Ribbon.EdgeSubdivisionPlanRecovery

/-! The literal Wick matching fibre is equivalent to reconstruction packets.
The matching and the original starts of the retained sides determine a packet.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section

open TraceExpansion SignedPairing RibbonColoredContours Series.TreeContour ActualMapClass

local instance packetStartFintype (F : FiniteOrientedRibbon) :
    Fintype F.orientation.StartFlag := Fintype.ofFinite _

local instance retainedHalfedgeFintype {s h : ℕ} (q : RetainedMapIndex s h) :
    Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

variable {s h K : ℕ} [NeZero K] {hs : 0 < s}
    {q : RetainedMapIndex s h} {n : Fin s → ℕ}

namespace PacketAt

variable (P : PacketAt hs q K n)

/-- Only the proved perimeter index is transported. -/
def traceChart : TraceWordChart
    ((levels q P.val.plan).expandedPairing P.val.forests.periods P.val.forests.contours)
    (boundaryExpandNext
      (fun a => (levels q P.val.plan).residualLength a (P.val.forests.periods a))
      (ribbon q P.val.plan).orientation.boundaryStep)
    K (boundaryExpandColor
      (fun a => (levels q P.val.plan).residualLength a (P.val.forests.periods a))
      (levels q P.val.plan).incomingPhase (levels q P.val.plan).coreColor) n := by
  rcases P with ⟨P, hp⟩
  subst n
  exact P.forests.chart

theorem traceChart_matching : P.traceChart.matching = P.matching.val.val.val := by
  rcases P with ⟨P, hp⟩
  subst n
  rfl

theorem traceChart_heq : HEq P.traceChart P.val.forests.chart := by
  rcases P with ⟨P, hp⟩
  subst n
  rfl

/-- Every retained core flag keeps its exact original trace occurrence. -/
def originalFlag (f : (ribbon q P.val.plan).Flag) : MixedTraceSlots K n × Bool :=
  (P.traceChart.slots (P.val.forests.retainedFlag f).1,
    (P.val.forests.retainedFlag f).2)

theorem originalFlag_start (a : (ribbon q P.val.plan).orientation.StartFlag) :
    P.originalFlag a.val =
      (P.traceChart.slots
        ⟨a, Fin.last ((levels q P.val.plan).residualLength a (P.val.forests.periods a))⟩,
        false) := by
  simp only [originalFlag, P.val.forests.retainedFlag_start]

theorem traceChart_mark_face (j : Fin s) :
    (P.traceChart.slots (P.val.forests.marks j).val).1 = j := by
  rcases P with ⟨P, hp⟩
  subst n
  exact P.forests.chosen_mark_face j

theorem traceChart_mark_index (j : Fin s) :
    (P.traceChart.slots (P.val.forests.marks j).val).2.val = K := by
  rcases P with ⟨P, hp⟩
  subst n
  exact P.forests.chosen_mark_index j

end PacketAt

private theorem forests_eq_of_originalFlags
    (plan : EdgeSubdivisionColors.Plan (presentation q) K)
    (p r : RetainedCornerForestDecoder.Packet (frame hs q plan) (levels q plan))
    (hp : p.powers = n) (hr : r.powers = n)
    (hM : PacketAt.matching (q := q) (⟨⟨plan, p⟩, hp⟩ : PacketAt hs q K n) =
      PacketAt.matching (q := q) (⟨⟨plan, r⟩, hr⟩ : PacketAt hs q K n))
    (hflags : ∀ a : (ribbon q plan).orientation.StartFlag,
      PacketAt.originalFlag (q := q) (⟨⟨plan, r⟩, hr⟩ : PacketAt hs q K n) a.val =
        PacketAt.originalFlag (q := q) (⟨⟨plan, p⟩, hp⟩ : PacketAt hs q K n) a.val) : p = r := by
  rcases p with ⟨mp, Tp, marksP⟩
  rcases r with ⟨mr, Tr, marksR⟩
  let P : PacketAt hs q K n := ⟨⟨plan, ⟨mp, Tp, marksP⟩⟩, hp⟩
  let R : PacketAt hs q K n := ⟨⟨plan, ⟨mr, Tr, marksR⟩⟩, hr⟩
  let D := levels q plan
  let Lp := fun a => D.residualLength a (mp a)
  let Lr := fun a => D.residualLength a (mr a)
  have hlast : ∀ a,
      P.traceChart.slots ⟨a, Fin.last (Lp a)⟩ =
        R.traceChart.slots ⟨a, Fin.last (Lr a)⟩ := by
    intro a
    have he := (P.originalFlag_start a).symm.trans
      ((hflags a).symm.trans (R.originalFlag_start a))
    exact congrArg Prod.fst he
  have hlengths := boundaryChart_lengths_eq (ribbon q plan).orientation.boundaryStep
    Lp Lr (traceNext K n) P.traceChart.slots R.traceChart.slots
    P.traceChart.next_image R.traceChart.next_image hlast
  have hperiods : mp = mr := by
    funext a
    have he := hlengths a
    apply Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (by decide : 0 < (2 : ℕ)) (NeZero.pos K))
    change D.residualLength a (mp a) = D.residualLength a (mr a) at he
    cases hpass : D.passage a
    all_goals simp only [LevelData.residualLength, hpass] at he
    all_goals first | exact he | exact Nat.add_left_cancel he
  subst mr
  have hslots : P.traceChart.slots = R.traceChart.slots := by
    apply Equiv.ext
    rintro ⟨a, i⟩
    exact boundaryChart_apply_eq (ribbon q plan).orientation.boundaryStep
      Lp Lp (traceNext K n) P.traceChart.slots R.traceChart.slots
      P.traceChart.next_image R.traceChart.next_image hlast a i
  let Qp := D.expandedPairing mp Tp
  let Qr := D.expandedPairing mp Tr
  have hpartners : ∀ x, Qp.partner x = Qr.partner x := by
    intro x
    apply P.traceChart.slots.injective
    have heP := P.traceChart.matching_partner_image x
    have heR := R.traceChart.matching_partner_image x
    rw [P.traceChart_matching] at heP
    rw [R.traceChart_matching, ← hM, ← hslots] at heR
    exact heP.symm.trans heR
  have hcontours : Tp = Tr := by
    funext a
    apply partialContourPairing_injective
    refine SignedPairing.ext_partner_transpose (Equiv.ext fun i => Fin.ext ?_) rfl
    have hv := congrArg (fun z : BoundarySlots Lp => z.2.val) (hpartners ⟨a, i.castSucc⟩)
    change ((D.corePairing.boundaryExpand Lp
      (fun b => partialContourPairing (Tp b))).partner ⟨a, i.castSucc⟩).2.val =
        ((D.corePairing.boundaryExpand Lp
          (fun b => partialContourPairing (Tr b))).partner ⟨a, i.castSucc⟩).2.val at hv
    rw [boundaryExpand_partner_interior, boundaryExpand_partner_interior] at hv
    exact hv
  have hmarks : marksP = marksR := by
    funext j
    apply Subtype.ext
    apply P.traceChart.slots.injective
    have hface := R.traceChart_mark_face j
    have hindex := R.traceChart_mark_index j
    rw [← hslots] at hface hindex
    apply mixedTraceSlots_ext
    · exact (P.traceChart_mark_face j).trans hface.symm
    · exact (P.traceChart_mark_index j).trans hindex.symm
  cases hcontours
  cases hmarks
  rfl

/-- Equality of plans changes only the retained flag's dependent type. -/
def planFlagCongr
    {p r : EdgeSubdivisionColors.Plan (presentation q) K}
    (he : p = r) : (ribbon q p).Flag ≃ (ribbon q r).Flag :=
  EdgeSubdivisionColors.Plan.subdivisionFlagCongr (markedPresentationOrientation q)
    (auxiliaryRaw q r) he

namespace PacketAt

/-- The actual original matching and retained starts determine the
entire independent packet, including each chosen phase-K occurrence. -/
theorem ext_of_plan_matching_retained
    (P R : PacketAt hs q K n) (hplan : P.val.plan = R.val.plan)
    (hM : P.matching = R.matching)
    (hflags : ∀ a : (ribbon q P.val.plan).orientation.StartFlag,
      R.originalFlag (planFlagCongr hplan a.val) = P.originalFlag a.val) : P = R := by
  rcases P with ⟨⟨p, Tp⟩, hp⟩
  rcases R with ⟨⟨r, Tr⟩, hr⟩
  change p = r at hplan
  subst r
  change ∀ a : (ribbon q p).orientation.StartFlag, _ at hflags
  simp only [planFlagCongr, EdgeSubdivisionColors.Plan.subdivisionFlagCongr] at hflags
  have hforests : Tp = Tr := forests_eq_of_originalFlags p Tp Tr hp hr hM hflags
  cases hforests
  rfl

end PacketAt
end
end GinibreProducts.Ribbon.RetainedTracePacket

namespace GinibreProducts.Ribbon.TraceRetainedClassFibre
noncomputable section

open TraceExpansion SignedPairing RetainedTracePacket

local instance retainedHalfedgeFintype {s h : ℕ} (q : ActualMapClass.RetainedMapIndex s h) :
    Fintype (representative q).map.Halfedge :=
  (representative q).map.toMultigraph.dartFintype

namespace PresentedMatching

variable {s K h : ℕ} [NeZero K] {n : Fin s → ℕ}
    {hs : 0 < s} {hK : 0 < K} {hn : ∀ j, 0 < n j}
    {q : ActualMapClass.RetainedMapIndex s h} (A : PresentedMatching hs hK hn q)

theorem packetAt_traceChart : A.packetAt.traceChart = A.planWordChart :=
  eq_of_heq ((RetainedTracePacket.PacketAt.traceChart_heq A.packetAt).trans
    A.packet_chart_heq)

theorem planWordChart_last
    (a : (RetainedTracePacket.ribbon q A.wordPlan).orientation.StartFlag) :
    A.planWordChart.slots
      ⟨a, Fin.last ((RetainedTracePacket.levels q A.wordPlan).residualLength a
        (A.planPeriods a))⟩ =
      (A.core.pruning.transport.inclusion (A.subdivisionIso.equiv a.val)).1 := by
  have hlast :
      A.planOriginalSlots
        ⟨a, Fin.last ((RetainedTracePacket.levels q A.wordPlan).residualLength a
          (A.planPeriods a))⟩ =
        ⟨A.planStartEquiv a,
          Fin.last (A.core.pruning.transport.expansionLength (A.planStartEquiv a))⟩ := by
    apply boundarySlot_ext_of_face_val
    · exact A.planOriginalSlots_block _
    · exact (A.planOriginalSlots_val _).trans (A.planOriginalLength_eq a)
  rw [A.planWordChart_slots, hlast]
  change (A.core.pruning.transport.expansionStartEquiv
    A.core.pruning.history.contractsDeletedSides
      ⟨A.planStartEquiv a,
        Fin.last (A.core.pruning.transport.expansionLength (A.planStartEquiv a))⟩).val.1 = _
  rw [A.core.pruning.transport.expansionStartEquiv_last]
  rfl

theorem packetAt_originalFlag_start
    (a : (RetainedTracePacket.ribbon q A.wordPlan).orientation.StartFlag) :
    A.packetAt.originalFlag a.val =
      A.core.pruning.transport.inclusion (A.subdivisionIso.equiv a.val) := by
  rw [RetainedTracePacket.PacketAt.originalFlag_start, A.packetAt_traceChart]
  apply Prod.ext
  · exact A.planWordChart_last a
  · exact (A.planStartEquiv a).property.symm.trans
      (A.core.pruning.transport.orientation (A.planStartEquiv a).val)

end PresentedMatching

variable {s K h : ℕ} [NeZero K] {n : Fin s → ℕ}
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (q : ActualMapClass.RetainedMapIndex s h)

/-- The reverse map retains the exact decoded original matching. -/
def presentedFromPacketAt (P : RetainedTracePacket.PacketAt hs q K n) :
    PresentedMatching hs hK hn q :=
  presentedMatchingEquiv hs hK hn q (P.classFibre hn)

theorem presentedFromPacketAt_original
    (P : RetainedTracePacket.PacketAt hs q K n) :
    (presentedFromPacketAt hs hK hn q P).original = P.matching := by
  rcases P with ⟨P, hp⟩
  subst n
  rfl

theorem presentedFromPacketAt_packetAt
    (A : PresentedMatching hs hK hn q) :
    presentedFromPacketAt hs hK hn q A.packetAt = A := by
  apply PresentedMatching.ext hs hK hn
  exact (presentedFromPacketAt_original hs hK hn q A.packetAt).trans A.packetAt_matching

/-- Every actual unit word, partial matching and chosen occurrence is
recovered when the independently decoded packet is extracted again. -/
theorem packetAt_presentedFromPacketAt
    (P : RetainedTracePacket.PacketAt hs q K n) :
    (presentedFromPacketAt hs hK hn q P).packetAt = P := by
  rcases P with ⟨P, hp⟩
  subst n
  let A := P.presented (q := q)
  let R : RetainedTracePacket.PacketAt hs q K P.powers := ⟨P, rfl⟩
  change A.packetAt = R
  have hplan : A.packet.plan = R.val.plan := P.presented_wordPlan (q := q)
  apply RetainedTracePacket.PacketAt.ext_of_plan_matching_retained
    A.packetAt R hplan
  · exact A.packetAt_matching
  · intro a
    calc
      _ = A.core.pruning.transport.inclusion (A.subdivisionIso.equiv a.val) :=
        (P.presented_subdivision_original (q := q) a.val).symm
      _ = _ := (A.packetAt_originalFlag_start a).symm

/-- The actual original marked-class fibre is exactly the independent
unit-word, contour and marked-occurrence packet carrier. -/
def presentedMatchingEquivPacketAt :
    PresentedMatching hs hK hn q ≃ RetainedTracePacket.PacketAt hs q K n where
  toFun A := A.packetAt
  invFun P := presentedFromPacketAt hs hK hn q P
  left_inv := presentedFromPacketAt_packetAt hs hK hn q
  right_inv := packetAt_presentedFromPacketAt hs hK hn q

/-- Literal original matching fibre, with retained bivalent marked vertices. -/
def fibreEquivPacketAt :
    Fibre hs hK hn q ≃ RetainedTracePacket.PacketAt hs q K n :=
  (presentedMatchingEquiv hs hK hn q).trans
    (presentedMatchingEquivPacketAt hs hK hn q)

include hK hn in
theorem finite_packetAt : Finite (RetainedTracePacket.PacketAt hs q K n) :=
  Finite.of_equiv (Fibre hs hK hn q) (fibreEquivPacketAt hs hK hn q)

end
end GinibreProducts.Ribbon.TraceRetainedClassFibre
