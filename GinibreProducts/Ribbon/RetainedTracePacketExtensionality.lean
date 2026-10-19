import GinibreProducts.Ribbon.RetainedTraceMatching
import GinibreProducts.Ribbon.RetainedCornerForestHistory
import GinibreProducts.Ribbon.RibbonContourNaturality
import GinibreProducts.Ribbon.BoundaryExpansionChartUniqueness
import GinibreProducts.Ribbon.PartialSignedContours

/-!
# Retained marked packets are determined by their original flags

The original successor and every labelled retained occurrence determine
all full gap widths. The same original partners then determine every
independent contour, and the literal first peak determines each mark.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section

open TraceExpansion SignedPairing RibbonColoredContours Series.TreeContour ActualMapClass

local instance packetStartFintype (F : FiniteOrientedRibbon) :
    Fintype F.orientation.StartFlag := Fintype.ofFinite _

private theorem pairing_ext {α : Type} {R S : SignedPairing α}
    (hp : R.partner = S.partner) (ht : R.transpose = S.transpose) : R = S := by
  cases R
  cases S
  cases hp
  cases ht
  rfl

private theorem mixedSlot_ext {s K : ℕ} {n : Fin s → ℕ}
    {x y : MixedTraceSlots K n} (hface : x.1 = y.1)
    (hval : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨j, i⟩
  rcases y with ⟨k, v⟩
  change j = k at hface
  subst k
  exact congrArg (fun z => (toLex ⟨j, z⟩ : MixedTraceSlots K n)) (Fin.ext hval)

variable {s h K : ℕ} [NeZero K] {hs : 0 < s} {hh : 0 < h}
    {q : RetainedMapIndex s h} {n : Fin s → ℕ}

namespace PacketAt

variable (P : PacketAt hs hh q K n)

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

theorem originalFlag_r0 (f : (ribbon q P.val.plan).Flag) :
    P.originalFlag ((ribbon q P.val.plan).map.r0 f) =
      (traceFlagMap K n P.matching.val.val.val).r0 (P.originalFlag f) := by
  unfold originalFlag RetainedCornerForestDecoder.Packet.retainedFlag
  rw [P.val.forests.corePresentation.map0]
  rfl

theorem originalFlag_start (a : (ribbon q P.val.plan).orientation.StartFlag) :
    P.originalFlag a.val =
      (P.traceChart.slots
        ⟨a, Fin.last ((levels q P.val.plan).residualLength a (P.val.forests.periods a))⟩,
        false) := by
  have hf : P.val.forests.corePresentation.equiv a.val = (a, false) := by
    apply P.val.forests.corePresentation.equiv.symm.injective
    rw [P.val.forests.corePresentation.equiv.symm_apply_apply]
    exact ((ribbon q P.val.plan).orientation.literalStartPairingFlagIso_symm_start
      (levels q P.val.plan).rawColoring a).symm
  unfold originalFlag RetainedCornerForestDecoder.Packet.retainedFlag
  rw [hf]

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
    (p r : RetainedCornerForestDecoder.Packet (frame hs hh q plan) (levels q plan))
    (hp : p.powers = n) (hr : r.powers = n)
    (hM : PacketAt.matching (q := q) (⟨⟨plan, p⟩, hp⟩ : PacketAt hs hh q K n) =
      PacketAt.matching (q := q) (⟨⟨plan, r⟩, hr⟩ : PacketAt hs hh q K n))
    (hflags : ∀ f,
      PacketAt.originalFlag (q := q) (⟨⟨plan, r⟩, hr⟩ : PacketAt hs hh q K n) f =
        PacketAt.originalFlag (q := q) (⟨⟨plan, p⟩, hp⟩ : PacketAt hs hh q K n) f) : p = r := by
  rcases p with ⟨mp, Tp, marksP⟩
  rcases r with ⟨mr, Tr, marksR⟩
  let P : PacketAt hs hh q K n := ⟨⟨plan, ⟨mp, Tp, marksP⟩⟩, hp⟩
  let R : PacketAt hs hh q K n := ⟨⟨plan, ⟨mr, Tr, marksR⟩⟩, hr⟩
  let D := levels q plan
  let Lp := fun a => D.residualLength a (mp a)
  let Lr := fun a => D.residualLength a (mr a)
  have hlast : ∀ a,
      P.traceChart.slots ⟨a, Fin.last (Lp a)⟩ =
        R.traceChart.slots ⟨a, Fin.last (Lr a)⟩ := by
    intro a
    have he := (P.originalFlag_start a).symm.trans
      ((hflags a.val).symm.trans (R.originalFlag_start a))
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
    apply pairing_ext
    · apply Equiv.ext
      intro i
      apply Fin.ext
      have he := hpartners ⟨a, i.castSucc⟩
      have hv := congrArg (fun z : BoundarySlots Lp => z.2.val) he
      change ((D.corePairing.boundaryExpand Lp
        (fun b => partialContourPairing (Tp b))).partner ⟨a, i.castSucc⟩).2.val =
          ((D.corePairing.boundaryExpand Lp
            (fun b => partialContourPairing (Tr b))).partner ⟨a, i.castSucc⟩).2.val at hv
      rw [boundaryExpand_partner_interior, boundaryExpand_partner_interior] at hv
      exact hv
    · funext i
      rfl
  have hmarks : marksP = marksR := by
    funext j
    apply Subtype.ext
    apply P.traceChart.slots.injective
    have hface := R.traceChart_mark_face j
    have hindex := R.traceChart_mark_index j
    rw [← hslots] at hface hindex
    apply mixedSlot_ext
    · exact (P.traceChart_mark_face j).trans hface.symm
    · exact (P.traceChart_mark_index j).trans hindex.symm
  cases hcontours
  cases hmarks
  rfl

/-- Equality of plans changes only the retained flag's dependent type. -/
def planFlagCongr
    {p r : EdgeSubdivisionColors.Plan (presentation q) K}
    (he : p = r) : (ribbon q p).Flag ≃ (ribbon q r).Flag := by
  subst r
  exact Equiv.refl _

namespace PacketAt

/-- The actual original matching and every retained flag determine the
entire independent packet, including each chosen phase-K occurrence. -/
theorem ext_of_plan_matching_retained
    (P R : PacketAt hs hh q K n) (hplan : P.val.plan = R.val.plan)
    (hM : P.matching = R.matching)
    (hflags : ∀ f, R.originalFlag (planFlagCongr hplan f) = P.originalFlag f) : P = R := by
  rcases P with ⟨⟨p, Tp⟩, hp⟩
  rcases R with ⟨⟨r, Tr⟩, hr⟩
  change p = r at hplan
  subst r
  have hforests : Tp = Tr := forests_eq_of_originalFlags p Tp Tr hp hr hM hflags
  cases hforests
  rfl

end PacketAt
end
end GinibreProducts.Ribbon.RetainedTracePacket
