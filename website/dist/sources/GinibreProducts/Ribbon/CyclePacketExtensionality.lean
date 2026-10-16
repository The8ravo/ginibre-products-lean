import GinibreProducts.Ribbon.CyclePacketWordRigidity
import GinibreProducts.Ribbon.CyclePacketRoot
import GinibreProducts.Ribbon.BoundaryExpansionChartUniqueness
import GinibreProducts.Ribbon.PartialSignedContours

/-! # All actual packet data are determined by the original rooted matching -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CycleRootedPackets
noncomputable section

open CycleTraceDecoding CycleColoredContours SignedPairing
open GinibreProducts.TraceExpansion GinibreProducts.Series.TreeContour

variable {K : ℕ} [NeZero K] {τ : Bool} {n : Fin (faceCount τ) → ℕ}

private theorem packet_pairing_ext {α : Type} {R S : SignedPairing α}
    (hp : R.partner = S.partner) (ht : R.transpose = S.transpose) : R = S := by
  cases R
  cases S
  cases hp
  cases ht
  rfl

omit [NeZero K] in
private theorem packet_slot_ext {s : ℕ} {n : Fin s → ℕ} {t u : MixedTraceSlots K n}
    (hface : t.1 = u.1) (hval : t.2.val = u.2.val) : t = u := by
  rcases t with ⟨j, i⟩
  rcases u with ⟨k, v⟩
  change j = k at hface
  subst k
  exact congrArg (fun z => (toLex ⟨j, z⟩ : MixedTraceSlots K n)) (Fin.ext hval)

namespace RootedPacketAt

variable (P : RootedPacketAt K τ n)

private def castTraceChart {α : Type*} {s K : ℕ} {m n : Fin s → ℕ}
    {R : SignedPairing α} {p : Equiv.Perm α} {color : α → Fin K}
    (h : m = n) (C : TraceWordChart R p K color m) : TraceWordChart R p K color n :=
  h ▸ C

/-- The original literal chart with only its proved face powers transported. -/
def traceChart : TraceWordChart
    (boundaryExpandPartialPairing (P.word.corePairing τ)
      (P.word.length τ P.packet.sizes) (P.word.phase τ)
      (P.word.contours τ P.packet.sizes P.packet.contours))
    (boundaryExpandNext (P.word.length τ P.packet.sizes) (P.word.orientation τ).boundaryStep)
    K (boundaryExpandColor (P.word.length τ P.packet.sizes) (P.word.phase τ)
      (P.word.coreColor τ)) n :=
  castTraceChart P.powers_eq P.packet.chart

theorem traceChart_matching : P.traceChart.matching = P.matching := by
  rcases P with ⟨N, W, p, hlower, hpowers⟩
  subst n
  rfl

theorem originalFlag_start (a : (P.word.orientation τ).StartFlag) :
    P.originalFlag a.val =
      (P.traceChart.slots ⟨a, Fin.last (P.word.length τ P.packet.sizes a)⟩, false) := by
  rcases P with ⟨N, W, p, hlower, hpowers⟩
  subst n
  exact p.coreTraceFlag_start a

theorem traceChart_mark_face (j : Fin (faceCount τ)) :
    (P.traceChart.slots (P.packet.marks j).val).1 = j := by
  rcases P with ⟨N, W, p, hlower, hpowers⟩
  subst n
  exact p.chosen_mark_face j

theorem traceChart_mark_index (j : Fin (faceCount τ)) :
    (P.traceChart.slots (P.packet.marks j).val).2.val = K := by
  rcases P with ⟨N, W, p, hlower, hpowers⟩
  subst n
  exact p.chosen_mark_index j

/-- The full inverse circuit, including all inserted occurrences, takes
the chosen peak back to position zero on its original labelled face. -/
theorem traceChart_start (j : Fin (faceCount τ)) :
    P.traceChart.slots
      (((boundaryExpandNext (P.word.length τ P.packet.sizes)
        (P.word.orientation τ).boundaryStep).symm^[K]) (P.packet.marks j).val) =
      (traceFaceMark K n j
        (traceWordLength_pos_of_pos K n (NeZero.pos K) P.powers_pos j)).1 := by
  rcases P with ⟨N, W, p, hlower, hpowers⟩
  subst n
  exact p.chart_start j

end RootedPacketAt

private theorem packet_eq_of_originalFlags {N : ℕ} (W : HeightWord K N)
    (hlower : CycleColorBlocks.IsLower W.colors 0)
    (p q : Packet W τ) (hp : p.powers = n) (hq : q.powers = n)
    (hM : RootedPacketAt.matching (⟨N, W, p, hlower, hp⟩ : RootedPacketAt K τ n) =
      RootedPacketAt.matching (⟨N, W, q, hlower, hq⟩ : RootedPacketAt K τ n))
    (hflags : ∀ f : CycleFlagCoordinates.Flag N,
      RootedPacketAt.originalFlag (⟨N, W, q, hlower, hq⟩ : RootedPacketAt K τ n) f =
      RootedPacketAt.originalFlag (⟨N, W, p, hlower, hp⟩ : RootedPacketAt K τ n) f) : p = q := by
  rcases p with ⟨mp, Tp, marksP⟩
  rcases q with ⟨mq, Tq, marksQ⟩
  let P : RootedPacketAt K τ n := ⟨N, W, ⟨mp, Tp, marksP⟩, hlower, hp⟩
  let Q : RootedPacketAt K τ n := ⟨N, W, ⟨mq, Tq, marksQ⟩, hlower, hq⟩
  have hlast : ∀ a, P.traceChart.slots ⟨a, Fin.last (W.length τ mp a)⟩ =
      Q.traceChart.slots ⟨a, Fin.last (W.length τ mq a)⟩ := by
    intro a
    have hpair := (P.originalFlag_start a).symm.trans
      ((hflags a.val).symm.trans (Q.originalFlag_start a))
    exact congrArg Prod.fst hpair
  have hlengths := boundaryChart_lengths_eq (W.orientation τ).boundaryStep
    (W.length τ mp) (W.length τ mq) (traceNext K n)
    P.traceChart.slots Q.traceChart.slots P.traceChart.next_image Q.traceChart.next_image hlast
  have hsizes : mp = mq := by
    funext x
    have h : W.residualLength x.1 (mp x) = W.residualLength x.1 (mq x) := by
      simpa only [HeightWord.length, Equiv.symm_apply_apply] using
        hlengths (W.startEquiv τ x)
    apply Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (by decide : 0 < (2 : ℕ)) (NeZero.pos K))
    cases hpass : W.passage x.1
    all_goals simp only [HeightWord.residualLength, hpass] at h
    all_goals first | exact h | exact Nat.add_left_cancel h
  subst mq
  have hslots : P.traceChart.slots = Q.traceChart.slots := by
    apply Equiv.ext
    rintro ⟨a, i⟩
    have h := boundaryChart_apply_eq (W.orientation τ).boundaryStep
      (W.length τ mp) (W.length τ mp) (traceNext K n)
      P.traceChart.slots Q.traceChart.slots P.traceChart.next_image Q.traceChart.next_image hlast a i
    exact h
  let R := boundaryExpandPartialPairing (W.corePairing τ) (W.length τ mp) (W.phase τ)
    (W.contours τ mp Tp)
  let S := boundaryExpandPartialPairing (W.corePairing τ) (W.length τ mp) (W.phase τ)
    (W.contours τ mp Tq)
  have hpartners : ∀ x, R.partner x = S.partner x := by
    intro x
    apply P.traceChart.slots.injective
    have hP := P.traceChart.matching_partner_image x
    have hQ := Q.traceChart.matching_partner_image x
    rw [P.traceChart_matching] at hP
    rw [Q.traceChart_matching, ← hM, ← hslots] at hQ
    exact hP.symm.trans hQ
  have hrows : ∀ a, W.contours τ mp Tp a = W.contours τ mp Tq a := by
    intro a
    apply partialContourPairing_injective
    apply packet_pairing_ext
    · apply Equiv.ext
      intro i
      apply Fin.ext
      have hleft := boundaryExpand_partner_interior (W.corePairing τ) (W.length τ mp)
        (fun b => partialContourPairing (W.contours τ mp Tp b)) a i
      have hright := boundaryExpand_partner_interior (W.corePairing τ) (W.length τ mp)
        (fun b => partialContourPairing (W.contours τ mp Tq b)) a i
      have h := hleft.symm.trans ((hpartners ⟨a, i.castSucc⟩).trans hright)
      exact congrArg (fun z : BoundarySlots (W.length τ mp) => z.2.val) h
    · funext i
      rfl
  have hcontours : Tp = Tq := by
    funext x
    obtain ⟨a, rfl⟩ := (W.startEquiv τ).symm.surjective x
    exact hrows a
  have hmarks : marksP = marksQ := by
    funext j
    apply Subtype.ext
    apply P.traceChart.slots.injective
    have hface := Q.traceChart_mark_face j
    have hindex := Q.traceChart_mark_index j
    rw [← hslots] at hface hindex
    apply packet_slot_ext
    · exact (P.traceChart_mark_face j).trans hface.symm
    · exact (P.traceChart_mark_index j).trans hindex.symm
  cases hcontours
  cases hmarks
  rfl

namespace RootedPacketAt

variable (P Q : RootedPacketAt K τ n)

/-- Every cycle position, independent contour and marked original peak is
recovered from the matching and the literal chosen lower-root occurrence. -/
theorem ext_of_matching_root (hM : P.matching = Q.matching)
    (hroot : P.originalFlag (CycleClosure.cycleRoot P.word.length_pos) =
      Q.originalFlag (CycleClosure.cycleRoot Q.word.length_pos)) : P = Q := by
  have hN := P.length_eq_of_matching Q hM
  have hW := P.word_heq_of_matching_root Q hM hroot
  have hflags := P.originalFlag_congr_of_root Q hM hroot
  rcases P with ⟨N, W, p, hl, hp⟩
  rcases Q with ⟨N', V, q, hl', hq⟩
  change N = N' at hN
  subst N'
  have hword : W = V := eq_of_heq hW
  subst V
  have hflags' : ∀ f : CycleFlagCoordinates.Flag N,
      RootedPacketAt.originalFlag (⟨N, W, q, hl, hq⟩ : RootedPacketAt K τ n) f =
      RootedPacketAt.originalFlag (⟨N, W, p, hl, hp⟩ : RootedPacketAt K τ n) f := by
    intro f
    exact hflags f
  have hpacket := packet_eq_of_originalFlags W hl p q hp hq hM hflags'
  cases hpacket
  rfl

end RootedPacketAt
end
end GinibreProducts.Ribbon.CycleRootedPackets
