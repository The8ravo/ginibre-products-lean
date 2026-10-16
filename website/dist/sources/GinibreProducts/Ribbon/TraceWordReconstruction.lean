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
  rw [C.matching_partner_image, C.color_image, C.color_image, hcolor]

theorem slots_permCongr_next : C.slots.permCongr next = traceNext K n := by
  apply Equiv.ext
  intro t
  obtain ⟨a, rfl⟩ := C.slots.surjective t
  rw [Equiv.permCongr_apply, C.slots.symm_apply_apply]
  exact C.next_image a

private theorem pairing_ext {β : Type*} {A B : SignedPairing β}
    (hp : A.partner = B.partner) (ht : A.transpose = B.transpose) : A = B := by
  cases A
  cases B
  cases hp
  cases ht
  rfl

/-- The actual decoded matching has exactly the original transpose signs
under the same occurrence chart as its strip partners. -/
theorem traceSignedPairing_eq_relabel :
    traceSignedPairing K n C.matching = P.relabel C.slots := by
  apply pairing_ext
  · apply Equiv.ext
    intro t
    rfl
  · funext t
    obtain ⟨a, rfl⟩ := C.slots.surjective t
    change traceTranspose K n (C.slots a) = P.transpose (C.slots.symm (C.slots a))
    rw [C.slots.symm_apply_apply]
    exact C.transpose_image a

/-- Decoding preserves the literal endpoint, corner and strip involutions. -/
def flagIso : FlagIso (P.flagMap next) (traceFlagMap K n C.matching) := by
  have e := P.relabelFlagIso C.slots next
  rw [C.slots_permCongr_next, ← C.traceSignedPairing_eq_relabel] at e
  exact e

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

end TraceWordChart

/-- Original literal trace slots carry their identity word chart. -/
def traceIdentityWordChart {s : ℕ} (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    TraceWordChart (traceSignedPairing K n M) (traceNext K n) K (slotColor K n) n where
  slots := Equiv.refl _
  next_image _ := rfl
  letter_image _ := rfl

@[simp] theorem traceIdentityWordChart_matching {s : ℕ}
    (K : ℕ) (n : Fin s → ℕ)
    (M : Probability.PerfectMatching (MixedTraceSlots K n)) :
    (traceIdentityWordChart K n M).matching = M := by
  apply (traceIdentityWordChart K n M).matching_unique M
  intro a
  rfl

end
end GinibreProducts.Ribbon
