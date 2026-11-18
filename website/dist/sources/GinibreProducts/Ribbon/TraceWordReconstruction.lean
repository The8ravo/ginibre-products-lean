import GinibreProducts.Ribbon.TraceGraph
import GinibreProducts.Ribbon.SignedRelabel

/-!
# Reconstructing an actual trace matching from its literal word chart

A slot chart preserves both the full boundary successor and each literal
factor/transpose letter.  Transporting the supplied strip pairing through
that chart therefore gives an actual Wick matching of the trace slots.
The resulting flag isomorphism preserves all three flag moves.  Existence
of the chart is the separate completed-boundary word theorem.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

open TraceExpansion

/-- The face label and the position within that face determine a trace slot. -/
theorem mixedTraceSlots_ext {s K : ℕ} {n : Fin s → ℕ} {x y : MixedTraceSlots K n}
    (hface : x.1 = y.1) (hval : x.2.val = y.2.val) : x = y :=
  Sigma.ext hface ((Fin.heq_ext_iff (congrArg (fun j => (traceLetters K (n j)).length) hface)).mpr hval)

namespace SignedPairing

def toPerfectMatching {α : Type*} (P : SignedPairing α) : Probability.PerfectMatching α where
  partner := P.partner
  involutive := P.involutive
  no_fixed := P.free

end SignedPairing

/-- The chart keeps every original occurrence, including repeated colors
and repeated Gram blocks on one face. -/
structure TraceWordChart {α : Type*} (P : SignedPairing α)
    (next : Equiv.Perm α) (K : ℕ) (color : α → Fin K) {s : ℕ} (n : Fin s → ℕ) where
  slots : α ≃ MixedTraceSlots K n
  next_image : ∀ a, slots (next a) = traceNext K n (slots a)
  letter_image : ∀ a, (color a, P.transpose a) = slotLetter K n (slots a)

namespace TraceWordChart

variable {α : Type*} {K s : ℕ} {n : Fin s → ℕ}
    {P : SignedPairing α} {next : Equiv.Perm α} {color : α → Fin K}
    (C : TraceWordChart P next K color n)

def matching : Probability.PerfectMatching (MixedTraceSlots K n) :=
  Probability.WickMatching.transportMatching C.slots P.toPerfectMatching

@[simp] theorem matching_partner_image (a : α) :
    C.matching.partner (C.slots a) = C.slots (P.partner a) :=
  Probability.WickMatching.transportMatching_apply_image C.slots P.toPerfectMatching a

theorem color_image (a : α) : slotColor K n (C.slots a) = color a :=
  (congrArg Prod.fst (C.letter_image a)).symm

theorem transpose_image (a : α) : traceTranspose K n (C.slots a) = P.transpose a :=
  (congrArg Prod.snd (C.letter_image a)).symm

theorem matching_colorCompatible (hcolor : ∀ a, color (P.partner a) = color a) :
    WickQuotient.traceColorCompatible K n C.matching := by
  intro t
  obtain ⟨a, rfl⟩ := C.slots.surjective t
  simpa only [C.matching_partner_image, C.color_image] using (hcolor a).symm

theorem slots_permCongr_next : C.slots.permCongr next = traceNext K n := by
  apply Equiv.ext
  intro t
  obtain ⟨a, rfl⟩ := C.slots.surjective t
  rw [Equiv.permCongr_apply, C.slots.symm_apply_apply]
  exact C.next_image a

/-- The actual decoded matching has exactly the original transpose signs
under the same occurrence chart as its strip partners. -/
theorem traceSignedPairing_eq_relabel :
    traceSignedPairing K n C.matching = P.relabel C.slots := by
  apply SignedPairing.ext_partner_transpose
  · exact Equiv.ext fun _ => rfl
  · funext t
    obtain ⟨a, rfl⟩ := C.slots.surjective t
    change traceTranspose K n (C.slots a) = P.transpose (C.slots.symm (C.slots a))
    rw [C.slots.symm_apply_apply]
    exact C.transpose_image a

/-- Decoding preserves the literal endpoint, corner and strip involutions.
The flag equivalence acts on occurrences and leaves the endpoint bits fixed. -/
def literalFlagIso : FlagIso (P.flagMap next) (traceFlagMap K n C.matching) := by
  let e := P.relabelFlagIso C.slots next
  have h : (P.relabel C.slots).flagMap (C.slots.permCongr next) =
      traceFlagMap K n C.matching := by
    rw [C.slots_permCongr_next, ← C.traceSignedPairing_eq_relabel]
    rfl
  refine ⟨e.equiv, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact e.map0
  · exact e.map1
  · exact e.map2

def flagIso : FlagIso (P.flagMap next) (traceFlagMap K n C.matching) :=
  C.literalFlagIso

@[simp] theorem literalFlagIso_apply (f : α × Bool) :
    C.literalFlagIso.equiv f = (C.slots f.1, f.2) := rfl

@[simp] theorem literalFlagIso_endpoint (f : α × Bool) :
    (C.literalFlagIso.equiv f).2 = f.2 := rfl

@[simp] theorem literalFlagIso_symm_apply (f : MixedTraceSlots K n × Bool) :
    C.literalFlagIso.equiv.symm f = (C.slots.symm f.1, f.2) := rfl

theorem graph_connected {β : Type} {Q : SignedPairing β}
    {boundaryNext : Equiv.Perm β} {factorColor : β → Fin K}
    (D : TraceWordChart Q boundaryNext K factorColor n) [Fintype β]
    (hconn : (Q.flagMap boundaryNext).toMultigraph.Connected) :
    (traceGraph K n D.matching).Connected :=
  D.flagIso.incidenceEquiv.connected_map hconn

theorem graph_defect {β : Type} {Q : SignedPairing β}
    {boundaryNext : Equiv.Perm β} {factorColor : β → Fin K}
    (D : TraceWordChart Q boundaryNext K factorColor n) [Fintype β] :
    (traceGraph K n D.matching).defect = (Q.flagMap boundaryNext).toMultigraph.defect :=
  D.flagIso.incidenceEquiv.defect_eq.symm

/-- Literal partner transport determines the decoded Wick matching uniquely. -/
theorem matching_unique (M : Probability.PerfectMatching (MixedTraceSlots K n))
    (hpartner : ∀ a, M.partner (C.slots a) = C.slots (P.partner a)) :
    C.matching = M := by
  apply Probability.WickMatching.perfectMatching_ext
  intro t
  obtain ⟨a, rfl⟩ := C.slots.surjective t
  exact (C.matching_partner_image a).trans (hpartner a).symm

section Reindex

variable {α β : Type*} {s K : ℕ} {n : Fin s → ℕ}
    {Q : SignedPairing β} {q : Equiv.Perm β} {d : β → Fin K}

/-- Reindex the original occurrences while keeping their target trace positions. -/
def reindex (C : TraceWordChart Q q K d n) (e : α ≃ β)
    (P : SignedPairing α) (p : Equiv.Perm α) (color : α → Fin K)
    (hnext : ∀ a, e (p a) = q (e a))
    (hcolor : ∀ a, color a = d (e a))
    (hsign : ∀ a, P.transpose a = Q.transpose (e a)) :
    TraceWordChart P p K color n where
  slots := e.trans C.slots
  next_image a := by
    simpa only [Equiv.trans_apply, hnext] using C.next_image (e a)
  letter_image a := by
    simpa only [Equiv.trans_apply, hcolor, hsign] using C.letter_image (e a)

@[simp] theorem reindex_slots (C : TraceWordChart Q q K d n) (e : α ≃ β)
    (P : SignedPairing α) (p : Equiv.Perm α) (color : α → Fin K)
    (hnext : ∀ a, e (p a) = q (e a))
    (hcolor : ∀ a, color a = d (e a))
    (hsign : ∀ a, P.transpose a = Q.transpose (e a)) :
    (C.reindex e P p color hnext hcolor hsign).slots = e.trans C.slots := rfl

theorem reindex_matching (C : TraceWordChart Q q K d n) (e : α ≃ β)
    (P : SignedPairing α) (p : Equiv.Perm α) (color : α → Fin K)
    (hnext : ∀ a, e (p a) = q (e a))
    (hcolor : ∀ a, color a = d (e a))
    (hsign : ∀ a, P.transpose a = Q.transpose (e a))
    (hpartner : ∀ a, e (P.partner a) = Q.partner (e a)) :
    (C.reindex e P p color hnext hcolor hsign).matching = C.matching := by
  refine (C.reindex e P p color hnext hcolor hsign).matching_unique C.matching fun a => ?_
  simpa only [reindex_slots, Equiv.trans_apply, hpartner] using C.matching_partner_image (e a)

end Reindex

end TraceWordChart

end
end GinibreProducts.Ribbon
