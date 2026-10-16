import GinibreProducts.Ribbon.EdgeSubdivisionVertices
import GinibreProducts.Ribbon.SuppressionOmittedSquares
import GinibreProducts.Ribbon.SuppressionHighCarrier

/-! # A literal endpoint chart forces every paired chain coordinate

The original strip pairing is determined by its retained endpoint strip
and the actual square algebra at the omitted vertices. In particular,
paired path lengths are equal; this is a conclusion of the chart, not a
restriction placed on the extracted lengths.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

noncomputable section

variable {α : Type} [Fintype α]

private theorem subdivision_pairing_ext {β : Type*} {A B : SignedPairing β}
    (hp : A.partner = B.partner) (ht : A.transpose = B.transpose) : A = B := by
  cases A
  cases B
  cases hp
  cases ht
  rfl

def edgePathRibbon (ℓ : α → ℕ) (hpos : ∀ a, 0 < ℓ a) (next : Equiv.Perm α)
    (R : SignedPairing (EdgeSubdivisionSlots ℓ)) : FiniteOrientedRibbon :=
  FiniteOrientedRibbon.ofMap (R.flagMap (edgeSubdivisionNext ℓ hpos next))
    (R.faceOrientation (edgeSubdivisionNext ℓ hpos next))

/-- The original strict history and its literal endpoint chart are one
datum. Raw core transpose bits are auxiliary and are not restricted. -/
structure EdgeEndpointDatum (P : SignedPairing α) (ℓ : α → ℕ)
    (hpos : ∀ a, 0 < ℓ a) (next : Equiv.Perm α)
    (R : SignedPairing (EdgeSubdivisionSlots ℓ)) where
  terminal : FiniteOrientedRibbon
  transport : RibbonSuppressionTransport (edgePathRibbon ℓ hpos next R) terminal
  history : transport.IsDegreeTwoSuppression
  iso : FlagIso terminal.map (P.flagMap next)
  inclusion : ∀ f, transport.inclusion f = edgeSubdivisionFlagEmbedding ℓ hpos (iso.equiv f)

namespace EdgeEndpointDatum

variable {P : SignedPairing α} {ℓ : α → ℕ} {hpos : ∀ a, 0 < ℓ a}
    {next : Equiv.Perm α} {R : SignedPairing (EdgeSubdivisionSlots ℓ)}
    (D : EdgeEndpointDatum P ℓ hpos next R)

include D in
theorem strip (f : P.Flag) :
    (R.flagMap (edgeSubdivisionNext ℓ hpos next)).r2
        (edgeSubdivisionFlagEmbedding ℓ hpos f) =
      edgeSubdivisionFlagEmbedding ℓ hpos ((P.flagMap next).r2 f) := by
  have he : D.transport.inclusion (D.iso.equiv.symm f) =
      edgeSubdivisionFlagEmbedding ℓ hpos f := by
    rw [D.inclusion, D.iso.equiv.apply_symm_apply]
  let M := R.flagMap (edgeSubdivisionNext ℓ hpos next)
  have h0 : M.r2 (edgeSubdivisionFlagEmbedding ℓ hpos f) =
      M.r2 (D.transport.inclusion (D.iso.equiv.symm f)) := congrArg M.r2 he.symm
  have h1 : M.r2 (D.transport.inclusion (D.iso.equiv.symm f)) =
      D.transport.inclusion (D.terminal.map.r2 (D.iso.equiv.symm f)) :=
    (D.transport.strip (D.iso.equiv.symm f)).symm
  have h2 : D.transport.inclusion (D.terminal.map.r2 (D.iso.equiv.symm f)) =
      edgeSubdivisionFlagEmbedding ℓ hpos
        (D.iso.equiv (D.terminal.map.r2 (D.iso.equiv.symm f))) := D.inclusion _
  have h3 : edgeSubdivisionFlagEmbedding ℓ hpos
      (D.iso.equiv (D.terminal.map.r2 (D.iso.equiv.symm f))) =
        edgeSubdivisionFlagEmbedding ℓ hpos ((P.flagMap next).r2 f) :=
    congrArg (edgeSubdivisionFlagEmbedding ℓ hpos)
      ((D.iso.map2 (D.iso.equiv.symm f)).trans
        (congrArg (P.flagMap next).r2 (D.iso.equiv.apply_symm_apply f)))
  exact h0.trans (h1.trans (h2.trans h3))

include D in
theorem internal_commute (a : α) (i : Fin (ℓ a)) (hi : i.val + 1 < ℓ a) :
    (R.flagMap (edgeSubdivisionNext ℓ hpos next)).r1
        ((R.flagMap (edgeSubdivisionNext ℓ hpos next)).r2 (⟨a, i⟩, true)) =
      (R.flagMap (edgeSubdivisionNext ℓ hpos next)).r2
        ((R.flagMap (edgeSubdivisionNext ℓ hpos next)).r1 (⟨a, i⟩, true)) := by
  apply D.history.isSuppression.commute12_of_not_range
  rintro ⟨f, hf⟩
  rw [D.inclusion] at hf
  have h := (edgeSubdivision_endpoint_range ℓ hpos ⟨a, i⟩ true).mp ⟨D.iso.equiv f, hf⟩
  rcases h with h | h
  · cases h.1
  · have := h.2
    change i.val = ℓ a - 1 at this
    omega

end EdgeEndpointDatum

/-- Only local equations derived from an actual endpoint datum are used
in the finite-position argument below. -/
structure EdgeEndpointAlgebra (P : SignedPairing α) (ℓ : α → ℕ)
    (hpos : ∀ a, 0 < ℓ a) (next : Equiv.Perm α)
    (R : SignedPairing (EdgeSubdivisionSlots ℓ)) : Prop where
  strip : ∀ f : P.Flag,
    (R.flagMap (edgeSubdivisionNext ℓ hpos next)).r2
      (edgeSubdivisionFlagEmbedding ℓ hpos f) =
      edgeSubdivisionFlagEmbedding ℓ hpos ((P.flagMap next).r2 f)
  internal : ∀ (a : α) (i : Fin (ℓ a)), i.val + 1 < ℓ a →
    (R.flagMap (edgeSubdivisionNext ℓ hpos next)).r1
        ((R.flagMap (edgeSubdivisionNext ℓ hpos next)).r2 (⟨a, i⟩, true)) =
      (R.flagMap (edgeSubdivisionNext ℓ hpos next)).r2
        ((R.flagMap (edgeSubdivisionNext ℓ hpos next)).r1 (⟨a, i⟩, true))

theorem EdgeEndpointDatum.algebra {P : SignedPairing α} {ℓ : α → ℕ}
    {hpos : ∀ a, 0 < ℓ a} {next : Equiv.Perm α}
    {R : SignedPairing (EdgeSubdivisionSlots ℓ)} (D : EdgeEndpointDatum P ℓ hpos next R) :
    EdgeEndpointAlgebra P ℓ hpos next R := ⟨D.strip, D.internal_commute⟩

namespace EdgeEndpointAlgebra

variable {P : SignedPairing α} {ℓ : α → ℕ} {hpos : ∀ a, 0 < ℓ a}
    {next : Equiv.Perm α} {R : SignedPairing (EdgeSubdivisionSlots ℓ)}
    (H : EdgeEndpointAlgebra P ℓ hpos next R)

include H in
omit [Fintype α] in
/-- Before either path ends, every original paired segment has its
forced original position and endpoint role. -/
theorem across_initial (a : α) (n : ℕ) (hn : n < ℓ a) (hm : n < ℓ (P.partner a)) :
    R.across (⟨a, ⟨n, hn⟩⟩, false) =
      if P.edgeHolonomy a = true then
        (⟨P.partner a, ⟨ℓ (P.partner a) - 1 - n, by omega⟩⟩, true)
      else (⟨P.partner a, ⟨n, hm⟩⟩, false) := by
  have main : ∀ n : ℕ, ∀ (hn : n < ℓ a) (hm : n < ℓ (P.partner a)),
      R.across (⟨a, ⟨n, hn⟩⟩, false) =
        if P.edgeHolonomy a = true then
          (⟨P.partner a, ⟨ℓ (P.partner a) - 1 - n, by omega⟩⟩, true)
        else (⟨P.partner a, ⟨n, hm⟩⟩, false) := by
    intro n
    induction n with
    | zero =>
      intro hn hm
      have h := H.strip (a, false)
      change R.across (edgeSubdivisionFirst ℓ hpos a, false) =
        edgeSubdivisionFlagEmbedding ℓ hpos (P.across (a, false)) at h
      rw [P.across_edgeHolonomy] at h
      cases hd : P.edgeHolonomy a <;>
        simpa [hd, edgeSubdivisionFlagEmbedding, edgeSubdivisionFirst,
          edgeSubdivisionLast] using h
    | succ n ih =>
      intro hn hm
      let i : Fin (ℓ a) := ⟨n, by omega⟩
      let M := R.flagMap (edgeSubdivisionNext ℓ hpos next)
      have ht : M.r1 (⟨a, i⟩, true) = (⟨a, ⟨n + 1, hn⟩⟩, false) := by
        change (edgeSubdivisionNext ℓ hpos next ⟨a, i⟩, false) = _
        rw [edgeSubdivisionNext_interior ℓ hpos next a i hn]
      have hstep : R.across (⟨a, ⟨n + 1, hn⟩⟩, false) =
          M.r1 (M.r0 (R.across (⟨a, i⟩, false))) := by
        calc
          R.across (⟨a, ⟨n + 1, hn⟩⟩, false) = M.r2 (M.r1 (⟨a, i⟩, true)) :=
            congrArg M.r2 ht.symm
          _ = M.r1 (M.r2 (⟨a, i⟩, true)) := (H.internal a i hn).symm
          _ = M.r1 (M.r0 (R.across (⟨a, i⟩, false))) :=
            congrArg M.r1 (M.commute02 (⟨a, i⟩, false)).symm
      rw [hstep, ih (by omega) (by omega)]
      cases hd : P.edgeHolonomy a with
      | false =>
        simp only [Bool.false_eq_true, if_false]
        change (edgeSubdivisionNext ℓ hpos next
          (⟨P.partner a, ⟨n, by omega⟩⟩ : EdgeSubdivisionSlots ℓ), false) = _
        rw [edgeSubdivisionNext_interior ℓ hpos next (P.partner a) ⟨n, by omega⟩ hm]
      | true =>
        simp only [if_true]
        let j : Fin (ℓ (P.partner a)) := ⟨ℓ (P.partner a) - 1 - n, by omega⟩
        have hj : 0 < j.val := by
          change 0 < ℓ (P.partner a) - 1 - n
          omega
        change ((edgeSubdivisionNext ℓ hpos next).symm
          (⟨P.partner a, j⟩ : EdgeSubdivisionSlots ℓ), true) = _
        rw [edgeSubdivisionNext_symm_interior ℓ hpos next (P.partner a)
          j hj]
        apply Prod.ext
        · apply edgeSubdivisionSlot_ext
          · rfl
          · change ℓ (P.partner a) - 1 - n - 1 = ℓ (P.partner a) - 1 - (n + 1)
            omega
        · rfl
  exact main n hn hm

include H in
omit [Fintype α] in
theorem pairLength_of_le (a : α) (hle : ℓ a ≤ ℓ (P.partner a)) :
    ℓ (P.partner a) = ℓ a := by
  let M := R.flagMap (edgeSubdivisionNext ℓ hpos next)
  have hn : ℓ a - 1 < ℓ a := by have := hpos a; omega
  have hm : ℓ a - 1 < ℓ (P.partner a) := by omega
  have hstart := H.across_initial a (ℓ a - 1) hn hm
  have hend := H.strip (a, true)
  change R.across (edgeSubdivisionLast ℓ hpos a, true) =
    edgeSubdivisionFlagEmbedding ℓ hpos (P.across (a, true)) at hend
  rw [P.across_edgeHolonomy] at hend
  have hflip : M.r0 (R.across (edgeSubdivisionLast ℓ hpos a, false)) =
      edgeSubdivisionFlagEmbedding ℓ hpos (P.partner a, Bool.xor true (P.edgeHolonomy a)) :=
    (M.commute02 (edgeSubdivisionLast ℓ hpos a, false)).trans hend
  change M.r0 (R.across (⟨a, ⟨ℓ a - 1, hn⟩⟩, false)) = _ at hflip
  rw [hstart] at hflip
  cases hd : P.edgeHolonomy a with
  | false =>
    simp only [hd, Bool.false_eq_true, if_false, Bool.xor_false] at hflip
    have hv := congrArg (fun f : EdgeSubdivisionSlots ℓ × Bool => f.1.2.val) hflip
    change ℓ a - 1 = ℓ (P.partner a) - 1 at hv
    have := hpos a
    have := hpos (P.partner a)
    omega
  | true =>
    simp only [hd, if_true, Bool.xor_true, Bool.not_true] at hflip
    have hv := congrArg (fun f : EdgeSubdivisionSlots ℓ × Bool => f.1.2.val) hflip
    change ℓ (P.partner a) - 1 - (ℓ a - 1) = 0 at hv
    have := hpos a
    have := hpos (P.partner a)
    omega

omit [Fintype α] in
include H in
/-- Paired path length is forced by the actual retained endpoint strip. -/
theorem pairLength (a : α) : ℓ (P.partner a) = ℓ a := by
  by_cases hle : ℓ a ≤ ℓ (P.partner a)
  · exact H.pairLength_of_le a hle
  · have h := H.pairLength_of_le (P.partner a) (by rw [P.involutive]; omega)
    rw [P.involutive] at h
    exact h.symm

omit [Fintype α] in
theorem across (s : EdgeSubdivisionSlots ℓ) :
    R.across (s, false) =
      (P.edgeSubdivisionMate ℓ H.pairLength s, P.edgeHolonomy s.1) := by
  rcases s with ⟨a, i⟩
  have hm : i.val < ℓ (P.partner a) := by rw [H.pairLength a]; exact i.isLt
  have h := H.across_initial a i.val i.isLt hm
  cases hd : P.edgeHolonomy a
  · simp only [hd, Bool.false_eq_true, if_false] at h
    rw [h]
    apply Prod.ext
    · apply edgeSubdivisionSlot_ext
      · rfl
      · simp [edgeSubdivisionMate_val, hd]
    · rfl
  · simp only [hd, if_true] at h
    rw [h]
    apply Prod.ext
    · apply edgeSubdivisionSlot_ext
      · rfl
      · simp [edgeSubdivisionMate_val, hd, H.pairLength]
    · rfl

omit [Fintype α] in
theorem partner (s : EdgeSubdivisionSlots ℓ) :
    R.partner s = P.edgeSubdivisionMate ℓ H.pairLength s :=
  congrArg Prod.fst (H.across s)

omit [Fintype α] in
theorem signs : P.EdgeSubdivisionSigns ℓ H.pairLength R.transpose := by
  intro s
  have h := congrArg Prod.snd (H.across s)
  change Bool.xor (Bool.xor false (R.transpose s)) (R.transpose (R.partner s)) = _ at h
  simpa only [Bool.false_xor, H.partner s] using h

omit [Fintype α] in
theorem pairing_eq : P.edgeSubdivisionPairing ℓ H.pairLength R.transpose = R := by
  have hp : (P.edgeSubdivisionPairing ℓ H.pairLength R.transpose).partner = R.partner := by
    apply Equiv.ext
    intro s
    exact (H.partner s).symm
  exact subdivision_pairing_ext hp rfl

end EdgeEndpointAlgebra

end

end GinibreProducts.Ribbon.SignedPairing
