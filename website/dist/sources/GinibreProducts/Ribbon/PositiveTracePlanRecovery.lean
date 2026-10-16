import GinibreProducts.Ribbon.PositiveTracePacketAcceptance
import GinibreProducts.Ribbon.TracePositiveSubdivision
import GinibreProducts.Ribbon.EdgeSubdivisionOrder
import GinibreProducts.Ribbon.TraceBoundaryPhases

/-!
# Exact independent edge words of a decoded positive packet

The actual decoded leaf and suppression histories compare with the selected
extraction through their original surviving flags. Marked-chart rigidity
identifies the reduced labels. First returns to those labelled endpoints
then recover every inserted length, and original endpoint levels recover
every individual height of the independent pair words.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

open TraceExpansion ColorChain SignedPairing
open Limits.ActualModerateGraphSum

attribute [local instance] Classical.propDecidable

local instance recoveryStartFintype (F : FiniteOrientedRibbon) :
    Fintype F.orientation.StartFlag := Fintype.ofFinite _

private theorem iterate_conjugate {α β : Type*} (e : α ≃ β)
    (p : α → α) (q : β → β) (he : ∀ x, e (p x) = q (e x))
    (x : α) (m : ℕ) : e ((p^[m]) x) = (q^[m]) (e x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', he, ih, Function.iterate_succ_apply']

private theorem first_conjugate {α β : Type*} (e : α ≃ β)
    (p : α → α) (q : β → β) (he : ∀ x, e (p x) = q (e x))
    (U : Set α) (V : Set β) (hset : ∀ x, x ∈ U ↔ e x ∈ V)
    {x : α} {m : ℕ} (h : FirstReturn.IsFirst p U x m) :
    FirstReturn.IsFirst q V (e x) m := by
  refine ⟨h.pos, ?_, ?_⟩
  · rw [← iterate_conjugate e p q he]
    exact (hset _).mp h.hit
  · intro i hi him hin
    apply h.avoid i hi him
    apply (hset _).mpr
    rw [iterate_conjugate e p q he]
    exact hin

namespace EdgeSubdivisionColors.Plan

variable {Dart : Type} {Q : VertexPresentation.Data Dart} {K : ℕ}

private theorem normalized_sideLength (D : Plan Q K) (O : FaceOrientation Q.flagMap)
    (f : Q.Flag) : D.sideLength O (O.normalizedStart f) = D.dartLength f.1 := by
  change D.dartLength
    (InvolutionPairColoring.start Q.flagMap.r0 O.endpoint f).1 = _
  cases hb : O.endpoint f with
  | false => rw [InvolutionPairColoring.start_of_false _ _ hb]
  | true =>
    rw [InvolutionPairColoring.start_of_true _ _ hb]
    exact D.dartLength_partner f.1

private theorem normalized_sideHeight (D : Plan Q K) (O : FaceOrientation Q.flagMap)
    (f : Q.Flag) (i : ℕ) (hi : i ≤ D.dartLength f.1) :
    D.sideHeight O (O.normalizedStart f)
      (if O.endpoint f then D.dartLength f.1 - i else i) = D.dartHeight f.1 i := by
  change D.dartHeight
    (InvolutionPairColoring.start Q.flagMap.r0 O.endpoint f).1
    (if O.endpoint f then D.dartLength f.1 - i else i) = _
  cases hb : O.endpoint f with
  | false =>
    rw [InvolutionPairColoring.start_of_false _ _ hb]
    rfl
  | true =>
    rw [InvolutionPairColoring.start_of_true _ _ hb]
    change D.dartHeight (Q.partner f.1) (D.dartLength f.1 - i) = _
    rw [D.dartHeight_partner f.1 _ (Nat.sub_le _ _)]
    congr 1
    omega

private theorem ext_of_dart_data (D E : Plan Q K)
    (hc : D.colors = E.colors) (hL : D.length = E.length)
    (hh : ∀ d i, i ≤ D.dartLength d → D.dartHeight d i = E.dartHeight d i) : D = E := by
  cases D with
  | mk c L hp w hz ht =>
    cases E with
    | mk c' L' hp' w' hz' ht' =>
      cases hc
      cases hL
      have hw : w = w' := by
        funext e
        apply Subtype.ext
        funext i
        apply Fin.ext
        have hi : i.val ≤ L e := by have := i.isLt; omega
        have he := hh (Q.pairEndpoint e false) i.val (by
          simpa only [dartLength, Q.pairOfDart_pairEndpoint] using hi)
        simp only [dartHeight, endpointBit_pairEndpoint, Bool.false_eq_true, if_false,
          baseHeight] at he
        rw [Q.pairOfDart_pairEndpoint] at he
        simpa only [Word.extend, Nat.min_eq_left hi] using he
      cases hw
      rfl

variable [Fintype Dart]

/-- A full endpoint-labelled subdivision chart fixes every literal segment
coordinate. This uses positive first return, including singleton circuits. -/
theorem coordinates_of_endpointIso (D E : Plan Q K) (O : FaceOrientation Q.flagMap)
    (S : RawEndpointColoring Q.flagMap)
    (I : FlagIso (D.subdivision O S).map (E.subdivision O S).map)
    (hO : ∀ f, (E.subdivision O S).orientation.endpoint (I.equiv f) =
      (D.subdivision O S).orientation.endpoint f)
    (hend : ∀ f, I.equiv (D.endpointEmbedding O S f) = E.endpointEmbedding O S f) :
    ∃ hL : ∀ a, D.sideLength O a = E.sideLength O a,
      ∀ a (i : Fin (D.sideLength O a)) b,
        I.equiv (⟨a, i⟩, b) = (⟨a, Fin.cast (hL a) i⟩, b) := by
  let p := edgeSubdivisionNext (D.sideLength O) (D.sidePositive O) O.boundaryStep
  let q := edgeSubdivisionNext (E.sideLength O) (E.sidePositive O) O.boundaryStep
  let e : EdgeSubdivisionSlots (D.sideLength O) ≃ EdgeSubdivisionSlots (E.sideLength O) :=
    ((O.startPairing S).edgeSubdivisionPairing (D.sideLength O) (D.pairLength O S)
      (D.sigma O)).startFlagEquiv p |>.trans
        ((I.orientedStartEquiv (D.subdivision O S).orientation
          (E.subdivision O S).orientation hO).trans
            (((O.startPairing S).edgeSubdivisionPairing (E.sideLength O) (E.pairLength O S)
              (E.sigma O)).startFlagEquiv q).symm)
  have hflag (x : EdgeSubdivisionSlots (D.sideLength O)) :
      I.equiv (x, false) = (e x, false) := by
    apply Prod.ext
    · rfl
    · exact hO (x, false)
  have hnext (x : EdgeSubdivisionSlots (D.sideLength O)) : e (p x) = q (e x) := by
    have h : I.equiv (p x, false) = (q (e x), false) := by
      change I.equiv ((D.subdivision O S).map.r1 ((D.subdivision O S).map.r0 (x, false))) = _
      rw [I.map1, I.map0, hflag]
      rfl
    exact (congrArg Prod.fst (hflag (p x))).symm.trans (congrArg Prod.fst h)
  have hfirst (a : O.StartFlag) :
      e (edgeSubdivisionFirst (D.sideLength O) (D.sidePositive O) a) =
        edgeSubdivisionFirst (E.sideLength O) (E.sidePositive O) a := by
    let c := O.literalStartPairingFlagIso S
    have h := hend (c.equiv.symm (a, false))
    change I.equiv (edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O)
      (c.equiv (c.equiv.symm (a, false)))) =
      edgeSubdivisionFlagEmbedding (E.sideLength O) (E.sidePositive O)
        (c.equiv (c.equiv.symm (a, false))) at h
    rw [c.equiv.apply_symm_apply] at h
    exact (congrArg Prod.fst (hflag _)).symm.trans (congrArg Prod.fst h)
  have hset (x : EdgeSubdivisionSlots (D.sideLength O)) :
      x ∈ Set.range (edgeSubdivisionFirstEmbedding (D.sideLength O) (D.sidePositive O)) ↔
      e x ∈ Set.range (edgeSubdivisionFirstEmbedding (E.sideLength O) (E.sidePositive O)) := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, (hfirst a).symm⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, e.injective ((hfirst a).trans ha)⟩
  have hL (a : O.StartFlag) : D.sideLength O a = E.sideLength O a := by
    have h := first_conjugate e p q hnext _ _ hset
      (edgeSubdivision_firstReturn (D.sideLength O) (D.sidePositive O) O.boundaryStep a)
    rw [hfirst] at h
    exact h.unique
      (edgeSubdivision_firstReturn (E.sideLength O) (E.sidePositive O) O.boundaryStep a)
  have hcoord (a : O.StartFlag) (i : Fin (D.sideLength O a)) :
      e ⟨a, i⟩ = ⟨a, Fin.cast (hL a) i⟩ := by
    have hi : i.val < E.sideLength O a := by rw [← hL a]; exact i.isLt
    have h := iterate_conjugate e p q hnext
      (edgeSubdivisionFirst (D.sideLength O) (D.sidePositive O) a) i.val
    rw [edgeSubdivisionNext_iterate_lt (D.sideLength O) (D.sidePositive O)
      O.boundaryStep a i.val i.isLt, hfirst,
      edgeSubdivisionNext_iterate_lt (E.sideLength O) (E.sidePositive O)
        O.boundaryStep a i.val hi] at h
    exact h
  refine ⟨hL, ?_⟩
  intro a i b
  cases b with
  | false => exact (hflag _).trans (congrArg (fun x => (x, false)) (hcoord a i))
  | true =>
    have h := I.map0 (⟨a, i⟩, false)
    change I.equiv (⟨a, i⟩, true) = (E.subdivision O S).map.r0 (I.equiv (⟨a, i⟩, false)) at h
    rw [hflag, hcoord] at h
    exact h

/-- All actual unit heights and vertex colors are determined by the full
endpoint chart and the preserved quotient vertex levels. -/
theorem eq_of_endpointIso_levels (D E : Plan Q K) (O : FaceOrientation Q.flagMap)
    (S : RawEndpointColoring Q.flagMap)
    (I : FlagIso (D.subdivision O S).map (E.subdivision O S).map)
    (hO : ∀ f, (E.subdivision O S).orientation.endpoint (I.equiv f) =
      (D.subdivision O S).orientation.endpoint f)
    (hend : ∀ f, I.equiv (D.endpointEmbedding O S f) = E.endpointEmbedding O S f)
    (hlevel : ∀ f, (D.levelData O S).flagLevel f = (E.levelData O S).flagLevel (I.equiv f)) :
    D = E := by
  obtain ⟨hL, hcoord⟩ := D.coordinates_of_endpointIso E O S I hO hend
  have hc : D.colors = E.colors := by
    funext v
    induction v using Quotient.inductionOn with
    | h d =>
      have h := hlevel (D.endpointEmbedding O S (d, false))
      change (D.levelData O S).level (Quotient.mk _ _) =
        (E.levelData O S).level (Quotient.mk _ _) at h
      rw [hend, D.levelData_endpoint O S, E.levelData_endpoint O S] at h
      exact h
  have hdL (d : Dart) : D.dartLength d = E.dartLength d := by
    have h := hL (O.normalizedStart (d, false))
    simpa only [normalized_sideLength] using h
  have hlength : D.length = E.length := by
    funext a
    simpa only [dartLength, Q.pairOfDart_pairEndpoint] using hdL (Q.pairEndpoint a false)
  have hs (a : O.StartFlag) (i : ℕ) (hi : i ≤ D.sideLength O a) :
      D.sideHeight O a i = E.sideHeight O a i := by
    by_cases hlt : i < D.sideLength O a
    · have h := congrArg Fin.val (hlevel (⟨a, ⟨i, hlt⟩⟩, false))
      rw [hcoord] at h
      exact h
    · have he : i = D.sideLength O a := by omega
      subst i
      let j : Fin (D.sideLength O a) := ⟨D.sideLength O a - 1, by have := D.sidePositive O a; omega⟩
      have h := congrArg Fin.val (hlevel (⟨a, j⟩, true))
      rw [hcoord] at h
      change D.sideHeight O a (D.sideLength O a - 1 + 1) =
        E.sideHeight O a (D.sideLength O a - 1 + 1) at h
      rwa [Nat.sub_add_cancel (D.sidePositive O a)] at h
  apply ext_of_dart_data D E hc hlength
  intro d i hi
  let f : Q.Flag := (d, false)
  let j := if O.endpoint f then D.dartLength d - i else i
  have hj : j ≤ D.sideLength O (O.normalizedStart f) := by
    rw [normalized_sideLength]
    dsimp only [j, f]
    split_ifs <;> omega
  have h := hs (O.normalizedStart f) j hj
  have hD := normalized_sideHeight D O f i hi
  have hE := normalized_sideHeight E O f i (by rw [← hdL d]; exact hi)
  rw [← hdL d] at hE
  exact hD.symm.trans (h.trans hE)

def subdivisionFlagCongr (O : FaceOrientation Q.flagMap) (S : RawEndpointColoring Q.flagMap)
    {D E : Plan Q K} (h : D = E) : (D.subdivision O S).Flag ≃ (E.subdivision O S).Flag := by
  subst E
  exact Equiv.refl _

theorem equiv_eq_subdivisionFlagCongr (D E : Plan Q K) (h : D = E)
    (O : FaceOrientation Q.flagMap) (S : RawEndpointColoring Q.flagMap)
    (I : FlagIso (D.subdivision O S).map (E.subdivision O S).map)
    (hend : ∀ f, I.equiv (D.endpointEmbedding O S f) = E.endpointEmbedding O S f)
    (hc : (D.subdivision O S).map.system.IsConnected) (f : Q.Flag) :
    I.equiv = subdivisionFlagCongr O S h := by
  subst E
  exact congrArg FlagIso.equiv
    (FlagIso.eq_of_apply_eq_of_connected hc I (FlagIso.refl _)
      (D.endpointEmbedding O S f) (hend f))

end EdgeSubdivisionColors.Plan

namespace SuppressedForestDecoder.Packet

variable {E s V K : ℕ} [NeZero K] {q : ActualMapClass.Classes E s V}
    {F : FiniteOrientedRibbon} {A : Frame q F}
    {D : RibbonColoredContours.LevelData F K} (P : Packet A D)

omit [NeZero K] in
private theorem coreColor_startLevel (a : F.orientation.StartFlag) :
    (D.coreColor a).val + (D.down a).toNat = (D.startLevel a).val := by
  rw [D.coreColor_min_vertexLevels]
  cases hd : D.down a with
  | false =>
    have h := (D.down_eq_false_iff a).mp hd
    simp only [Bool.toNat_false, Nat.add_zero]
    exact Nat.min_eq_left (by omega)
  | true =>
    have h := (D.down_eq_true_iff a).mp hd
    simp only [Bool.toNat_true]
    rw [Nat.min_eq_right (by omega)]
    exact h.symm

omit [NeZero K] in
private theorem coreColor_endLevel (a : F.orientation.StartFlag) :
    (D.coreColor a).val + (!(D.down a)).toNat = (D.endLevel a).val := by
  rw [D.coreColor_min_vertexLevels]
  cases hd : D.down a with
  | false =>
    have h := (D.down_eq_false_iff a).mp hd
    simp only [Bool.not_false, Bool.toNat_true]
    rw [Nat.min_eq_left (by omega)]
    exact h.symm
  | true =>
    have h := (D.down_eq_true_iff a).mp hd
    simp only [Bool.not_true, Bool.toNat_false, Nat.add_zero]
    exact Nat.min_eq_right (by omega)

/-- The decoded trace level at every retained last-slot flag is the
prescribed original core level, including both endpoint roles. -/
theorem retainedFlag_traceLevel (f : F.Flag) :
    traceFlagLevelNat K P.powers P.matching (P.expansionIso.equiv (P.retainedFlag f)) =
      (D.flagLevel f).val := by
  let c := P.corePresentation
  obtain ⟨⟨a, b⟩, rfl⟩ := c.equiv.symm.surjective f
  change traceFlagLevelNat K P.powers P.matching
    (P.expansionIso.equiv
      (⟨(c.equiv (c.equiv.symm (a, b))).1,
        Fin.last (D.residualLength (c.equiv (c.equiv.symm (a, b))).1
          (P.periods (c.equiv (c.equiv.symm (a, b))).1))⟩,
        (c.equiv (c.equiv.symm (a, b))).2)) = _
  rw [c.equiv.apply_symm_apply]
  change traceFlagLevelNat K P.powers P.matching
    (P.chart.slots ⟨a, Fin.last (D.residualLength a (P.periods a))⟩, b) =
      (D.flagLevel ((F.orientation.literalStartPairingFlagIso D.rawColoring).equiv.symm (a, b))).val
  let x := (⟨a, Fin.last (D.residualLength a (P.periods a))⟩ :
    BoundarySlots (fun a => D.residualLength a (P.periods a)))
  have hcolor : slotColor K P.powers (P.chart.slots x) = D.coreColor a :=
    (P.chart.color_image x).trans
      (boundaryExpandColor_last (fun a => D.residualLength a (P.periods a))
        D.incomingPhase D.coreColor a)
  have htranspose : traceTranspose K P.powers (P.chart.slots x) = D.down a :=
    (P.chart.transpose_image x).trans
      ((boundaryExpand_transpose_last D.corePairing
        (fun a => D.residualLength a (P.periods a))
        (fun a => partialContourPairing (P.contours a)) a).trans (D.corePairing_transpose a))
  cases b with
  | false =>
    rw [traceFlagLevelNat_start_eq, FaceOrientation.literalStartPairingFlagIso_symm_start]
    exact (congrArg₂ (fun (c : Fin K) (t : Bool) => c.val + t.toNat) hcolor htranspose).trans
      (coreColor_startLevel (D := D) a)
  | true =>
    rw [traceFlagLevelNat_end_eq, FaceOrientation.literalStartPairingFlagIso_symm_end]
    exact (congrArg₂ (fun (c : Fin K) (t : Bool) => c.val + (!t).toNat) hcolor htranspose).trans
      (coreColor_endLevel (D := D) a)

end SuppressedForestDecoder.Packet

namespace PositiveTracePacket.Packet

variable {s h K : ℕ} [NeZero K] {hs : 0 < s}
    {q : TracePositiveClassFibre.ClassIndex s h} (P : Packet hs q.2 K)

/-- The accepted original matching with its unique marked presentation chart. -/
def presented (hh : 0 < h) :
    TracePositiveClassFibre.PresentedMatching hs (NeZero.pos K) P.powers_pos hh q :=
  TracePositiveClassFibre.presentedMatchingEquiv hs (NeZero.pos K) P.powers_pos hh q
    (P.classFibre hh)

@[simp] theorem presented_original (hh : 0 < h) :
    (P.presented hh).original = P.positiveMatching := rfl

/-- One joint actual-history comparison, before comparing any lengths or
words. Every field is derived from the decoded packet itself. -/
structure PresentedHistoryComparison (hh : 0 < h) where
  leaf : FlagIso (P.presented hh).core.pruning.core.map P.forests.traceHistory.terminal.map
  inclusion : ∀ f, P.forests.traceHistory.transport.inclusion (leaf.equiv f) =
    (P.presented hh).core.pruning.transport.inclusion f
  endpoint : ∀ f, P.forests.traceHistory.terminal.orientation.endpoint (leaf.equiv f) =
    (P.presented hh).core.pruning.core.orientation.endpoint f
  endpoints : ∀ f, P.forests.coreIso.equiv
    (leaf.equiv ((P.presented hh).core.suppression.inclusion ((P.presented hh).pullFlag f))) =
      PositiveTracePacket.endpointEmbedding P.plan f

theorem exists_presentedHistoryComparison (hh : 0 < h) :
    Nonempty (P.PresentedHistoryComparison hh) := by
  let A := P.presented hh
  obtain ⟨e, he, hO, _, _⟩ := A.core.pruning.history.exists_coreComparison
    P.forests.traceHistory.history A.core.pruning.min_degree
    (P.forests.traceHistory_minDegree (minDegree_two P.plan))
  obtain ⟨r, hr, hinc, _⟩ := A.core.exists_concreteMarkedComparison
    P.forests.traceHistory.transport P.forests.traceHistory.history
    (P.forests.traceHistory_minDegree (minDegree_two P.plan))
    P.suppression.transport P.suppression.history P.suppression_minDegree
    (NeZero.pos K) P.powers_pos
  have hsquare (f : A.core.reduced.Flag) :
      e.equiv (A.core.suppression.inclusion f) = P.suppression.transport.inclusion (r.equiv f) := by
    apply P.forests.traceHistory.transport.inclusion.injective
    exact (he _).trans (hinc f).symm
  let d := r.trans P.canonicalIso
  have hmarks (j : Fin s) : d.equiv (A.core.mark (NeZero.pos K) P.powers_pos j) =
      markedPresentationMarks q.2 j := by
    change P.canonicalIso.equiv (r.equiv _) = _
    rw [hr j]
    exact P.concreteReductionMark_preserved j
  have hd : A.coreIso = d :=
    FlagIso.eq_of_apply_eq_of_connected
      (A.core.reduced.map.system_connected_of_toMultigraph_connected A.core.connected)
      A.coreIso d (A.core.mark (NeZero.pos K) P.powers_pos ⟨0, hs⟩)
      ((A.coreIso_mark ⟨0, hs⟩).trans (hmarks ⟨0, hs⟩).symm)
  have hchart (f : A.core.reduced.Flag) :
      (frame hs P.plan).iso.equiv (P.suppression.toFrame.equiv (r.equiv f)) = A.coreIso.equiv f :=
    congrArg (fun z : FlagIso A.core.reduced.map (presentation q.2).flagMap => z.equiv f) hd.symm
  refine ⟨{ leaf := e, inclusion := he, endpoint := hO, endpoints := ?_ }⟩
  intro f
  rw [hsquare, P.suppression.inclusion]
  exact ((recovery hs P.plan).inclusion_eq _).trans
    (congrArg (PositiveTracePacket.endpointEmbedding P.plan)
      ((hchart (A.pullFlag f)).trans (A.coreIso_pullFlag f)))

def presentedHistoryComparison (hh : 0 < h) : P.PresentedHistoryComparison hh :=
  Classical.choice (P.exists_presentedHistoryComparison hh)

/-- The actual decoded leaf terminal compared to the selected original two-core. -/
def presentedCoreIso (hh : 0 < h) :
    FlagIso P.forests.traceHistory.terminal.map (P.presented hh).core.pruning.core.map :=
  (P.presentedHistoryComparison hh).leaf.symm

theorem presentedCoreIso_inclusion (hh : 0 < h) (f : P.forests.traceHistory.terminal.Flag) :
    (P.presented hh).core.pruning.transport.inclusion ((P.presentedCoreIso hh).equiv f) =
      P.forests.traceHistory.transport.inclusion f := by
  have h := (P.presentedHistoryComparison hh).inclusion
    ((P.presentedHistoryComparison hh).leaf.equiv.symm f)
  exact h.symm.trans (congrArg P.forests.traceHistory.transport.inclusion
    ((P.presentedHistoryComparison hh).leaf.equiv.apply_symm_apply f))

def presentedToPlan (hh : 0 < h) :
    FlagIso (P.presented hh).core.pruning.core.map (ribbon P.plan).map :=
  (P.presentedHistoryComparison hh).leaf.trans P.forests.coreIso

theorem presentedToPlan_endpoint (hh : 0 < h) (f : (P.presented hh).core.pruning.core.Flag) :
    (ribbon P.plan).orientation.endpoint ((P.presentedToPlan hh).equiv f) =
      (P.presented hh).core.pruning.core.orientation.endpoint f :=
  (P.forests.coreIso_endpoint _).trans ((P.presentedHistoryComparison hh).endpoint f)

theorem presentedToPlan_original (hh : 0 < h) (f : (P.presented hh).core.pruning.core.Flag) :
    (P.presented hh).core.pruning.transport.inclusion f =
      P.forests.expansionIso.equiv (P.forests.retainedFlag ((P.presentedToPlan hh).equiv f)) :=
  ((P.presentedHistoryComparison hh).inclusion f).symm.trans
    (P.forests.traceHistory_inclusion ((P.presentedHistoryComparison hh).leaf.equiv f))

theorem presentedToPlan_level (hh : 0 < h) (f : (P.presented hh).core.pruning.core.Flag) :
    (P.presented hh).core.coreFlagLevel f =
      (levels P.plan).flagLevel ((P.presentedToPlan hh).equiv f) := by
  apply Fin.ext
  change traceFlagLevelNat K P.powers P.matching
    ((P.presented hh).core.pruning.transport.inclusion f) = _
  rw [P.presentedToPlan_original hh]
  exact P.forests.retainedFlag_traceLevel _

def presentedSubdivisionIso (hh : 0 < h) :
    FlagIso (ribbon (P.presented hh).wordPlan).map (ribbon P.plan).map :=
  (P.presented hh).subdivisionIso.trans (P.presentedToPlan hh)

theorem presentedSubdivisionIso_endpoint (hh : 0 < h)
    (f : (ribbon (P.presented hh).wordPlan).Flag) :
    (ribbon P.plan).orientation.endpoint ((P.presentedSubdivisionIso hh).equiv f) =
      (ribbon (P.presented hh).wordPlan).orientation.endpoint f :=
  (P.presentedToPlan_endpoint hh _).trans ((P.presented hh).subdivisionIso_endpoint f)

theorem presentedSubdivisionIso_endpoints (hh : 0 < h) (f : (presentation q.2).Flag) :
    (P.presentedSubdivisionIso hh).equiv (endpointEmbedding (P.presented hh).wordPlan f) =
      endpointEmbedding P.plan f := by
  change (P.presentedToPlan hh).equiv ((P.presented hh).subdivisionIso.equiv _) = _
  rw [(P.presented hh).subdivisionIso_endpointEmbedding]
  exact (P.presentedHistoryComparison hh).endpoints f

theorem presentedSubdivisionIso_level (hh : 0 < h)
    (f : (ribbon (P.presented hh).wordPlan).Flag) :
    (levels (P.presented hh).wordPlan).flagLevel f =
      (levels P.plan).flagLevel ((P.presentedSubdivisionIso hh).equiv f) :=
  ((P.presented hh).subdivisionIso_level f).trans (P.presentedToPlan_level hh _)

/-- Decoding and extracting recovers the exact prescribed independent
pair lengths, every finite word height, and the original vertex colors. -/
theorem presented_wordPlan (hh : 0 < h) : (P.presented hh).wordPlan = P.plan :=
  EdgeSubdivisionColors.Plan.eq_of_endpointIso_levels _ _
    (markedPresentationOrientation q.2) (auxiliaryRaw P.plan)
    (P.presentedSubdivisionIso hh) (P.presentedSubdivisionIso_endpoint hh)
    (P.presentedSubdivisionIso_endpoints hh) (P.presentedSubdivisionIso_level hh)

/-- After the proved plan equality, every extracted segment flag has its
same original retained-last trace occurrence under the packet chart. -/
theorem presented_subdivision_original (hh : 0 < h)
    (f : (ribbon (P.presented hh).wordPlan).Flag) :
    (P.presented hh).core.pruning.transport.inclusion ((P.presented hh).subdivisionIso.equiv f) =
      P.forests.expansionIso.equiv (P.forests.retainedFlag
        (EdgeSubdivisionColors.Plan.subdivisionFlagCongr
          (markedPresentationOrientation q.2) (auxiliaryRaw P.plan) (P.presented_wordPlan hh) f)) := by
  have hI := EdgeSubdivisionColors.Plan.equiv_eq_subdivisionFlagCongr _ _
    (P.presented_wordPlan hh) (markedPresentationOrientation q.2) (auxiliaryRaw P.plan)
    (P.presentedSubdivisionIso hh) (P.presentedSubdivisionIso_endpoints hh)
    ((ribbon (P.presented hh).wordPlan).map.system_connected_of_toMultigraph_connected
      (frame hs (P.presented hh).wordPlan).connected)
    (markedPresentationMarks q.2 ⟨0, hs⟩)
  have h := P.presentedToPlan_original hh ((P.presented hh).subdivisionIso.equiv f)
  change _ = P.forests.expansionIso.equiv
    (P.forests.retainedFlag ((P.presentedSubdivisionIso hh).equiv f)) at h
  rw [hI] at h
  exact h

end PositiveTracePacket.Packet

end
end GinibreProducts.Ribbon
