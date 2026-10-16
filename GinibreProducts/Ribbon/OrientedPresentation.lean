import GinibreProducts.Ribbon.OrientedCorners
import GinibreProducts.Ribbon.FlagIso

/-!
# A literal signed-pairing presentation of an oriented ribbon

The side labels are the actual side quotient classes.  The prescribed face
directions supply the two endpoint roles and the face successor; a raw
endpoint colouring supplies the matrix transpose signs.  The constructed
flag isomorphism recovers the original three involutions.  This is a
presentation by an arbitrary signed boundary word.  Periodicity of a trace
word is a separate property, not a consequence of this construction.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

/-- Raw row/column roles along a matrix strip. -/
structure RawEndpointColoring {α : Type*} (M : FlagMap α) where
  raw : α → Bool
  along : ∀ f, raw (M.r0 f) = !(raw f)
  strip : ∀ f, raw (M.r2 f) = raw f

namespace RawEndpointColoring

variable {α : Type*} (M : FlagMap α) (level : M.Vertex → ℕ)

/-- Unit vertex levels give raw row/column roles canonically: the higher
endpoint is the column endpoint. -/
def ofUnitLevels
    (hunit : ∀ f : α,
      level (Quotient.mk M.vertexSetoid f) + 1 =
          level (Quotient.mk M.vertexSetoid (M.r0 f)) ∨
      level (Quotient.mk M.vertexSetoid (M.r0 f)) + 1 =
          level (Quotient.mk M.vertexSetoid f)) : RawEndpointColoring M where
  raw f := decide (level (Quotient.mk M.vertexSetoid (M.r0 f)) <
    level (Quotient.mk M.vertexSetoid f))
  along f := by
    change decide (level (Quotient.mk M.vertexSetoid (M.r0 (M.r0 f))) <
        level (Quotient.mk M.vertexSetoid (M.r0 f))) =
      !decide (level (Quotient.mk M.vertexSetoid (M.r0 f)) <
        level (Quotient.mk M.vertexSetoid f))
    rw [M.involutive0 f]
    rcases hunit f with h | h
    · have hlt : level (Quotient.mk M.vertexSetoid f) <
          level (Quotient.mk M.vertexSetoid (M.r0 f)) := by omega
      have hn : ¬ level (Quotient.mk M.vertexSetoid (M.r0 f)) <
          level (Quotient.mk M.vertexSetoid f) := by omega
      simp only [hlt, hn, decide_true, decide_false, Bool.not_false]
    · have hlt : level (Quotient.mk M.vertexSetoid (M.r0 f)) <
          level (Quotient.mk M.vertexSetoid f) := by omega
      have hn : ¬ level (Quotient.mk M.vertexSetoid f) <
          level (Quotient.mk M.vertexSetoid (M.r0 f)) := by omega
      simp only [hlt, hn, decide_true, decide_false, Bool.not_true]
  strip f := by
    have hsame : (Quotient.mk M.vertexSetoid (M.r2 f) : M.Vertex) =
        Quotient.mk M.vertexSetoid f :=
      Quotient.sound (M.vertexSetoid.symm (M.vertex_r2 f))
    have hother : (Quotient.mk M.vertexSetoid (M.r0 (M.r2 f)) : M.Vertex) =
        Quotient.mk M.vertexSetoid (M.r0 f) := by
      rw [M.commute02 f]
      exact Quotient.sound (M.vertexSetoid.symm (M.vertex_r2 (M.r0 f)))
    change decide (level (Quotient.mk M.vertexSetoid (M.r0 (M.r2 f))) <
        level (Quotient.mk M.vertexSetoid (M.r2 f))) =
      decide (level (Quotient.mk M.vertexSetoid (M.r0 f)) <
        level (Quotient.mk M.vertexSetoid f))
    rw [hsame, hother]

end RawEndpointColoring

namespace FaceOrientation

variable {α : Type*} {M : FlagMap α} (O : FaceOrientation M)

def flagAtSide (s : M.Side) : Bool → α
  | false => (O.sideStartEquiv s).val
  | true => M.r0 (O.sideStartEquiv s).val

/-- A flag is exactly its actual side occurrence and its prescribed endpoint
role.  The two sides of an edge remain separate quotient classes. -/
def sideFlagEquiv : α ≃ M.Side × Bool where
  toFun f := (Quotient.mk M.sideSetoid f, O.endpoint f)
  invFun f := O.flagAtSide f.1 f.2
  left_inv f := by
    change O.flagAtSide (Quotient.mk M.sideSetoid f) (O.endpoint f) = f
    cases hb : O.endpoint f with
    | false =>
        change InvolutionPairColoring.start M.r0 O.endpoint f = f
        exact InvolutionPairColoring.start_of_false M.r0 O.endpoint hb
    | true =>
        change M.r0 (InvolutionPairColoring.start M.r0 O.endpoint f) = f
        rw [InvolutionPairColoring.start_of_true M.r0 O.endpoint hb, M.involutive0 f]
  right_inv f := by
    rcases f with ⟨s, b⟩
    cases b with
    | false =>
        apply Prod.ext
        · exact O.sideStartEquiv.symm_apply_apply s
        · exact (O.sideStartEquiv s).property
    | true =>
        apply Prod.ext
        · exact (Quotient.sound (Or.inr (M.involutive0 (O.sideStartEquiv s).val))).trans
            (O.sideStartEquiv.symm_apply_apply s)
        · change O.endpoint (M.r0 (O.sideStartEquiv s).val) = true
          rw [O.along, (O.sideStartEquiv s).property]
          rfl

@[simp] theorem sideFlagEquiv_apply (f : α) :
    O.sideFlagEquiv f = (Quotient.mk M.sideSetoid f, O.endpoint f) := rfl

def boundaryNext : Equiv.Perm M.Side :=
  O.sideStartEquiv.trans (O.boundaryStep.trans O.sideStartEquiv.symm)

@[simp] theorem boundaryNext_apply (s : M.Side) :
    O.boundaryNext s = Quotient.mk M.sideSetoid
      (M.r1 (M.r0 (O.sideStartEquiv s).val)) := rfl

theorem sideFlagEquiv_r0 (f : α) :
    O.sideFlagEquiv (M.r0 f) =
      ((O.sideFlagEquiv f).1, !(O.sideFlagEquiv f).2) := by
  apply Prod.ext
  · exact Quotient.sound (Or.inr (M.involutive0 f))
  · exact O.along f

theorem sideFlagEquiv_r1_end (f : α) (hf : O.endpoint f = true) :
    O.sideFlagEquiv (M.r1 f) = (O.boundaryNext (O.sideFlagEquiv f).1, false) := by
  apply Prod.ext
  · change Quotient.mk M.sideSetoid (M.r1 f) =
      Quotient.mk M.sideSetoid
        (M.r1 (M.r0 (InvolutionPairColoring.start M.r0 O.endpoint f)))
    rw [InvolutionPairColoring.start_of_true M.r0 O.endpoint hf, M.involutive0 f]
  · change O.endpoint (M.r1 f) = false
    rw [O.corner, hf]
    rfl

end FaceOrientation

namespace FlagMap

variable {α : Type*} (M : FlagMap α)

/-- Crossing a strip pairs two actual side occurrences. -/
def stripSidePartner : Equiv.Perm M.Side where
  toFun := Quotient.map M.r2 (by
    intro f g h
    change f = g ∨ M.r0 f = g at h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (M.commute02 f))
  invFun := Quotient.map M.r2 (by
    intro f g h
    change f = g ∨ M.r0 f = g at h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (M.commute02 f))
  left_inv s := by
    induction s using Quotient.inductionOn with
    | h f =>
        change Quotient.mk M.sideSetoid (M.r2 (M.r2 f)) = _
        rw [M.involutive2 f]
  right_inv s := by
    induction s using Quotient.inductionOn with
    | h f =>
        change Quotient.mk M.sideSetoid (M.r2 (M.r2 f)) = _
        rw [M.involutive2 f]

theorem stripSidePartner_free (s : M.Side) : M.stripSidePartner s ≠ s := by
  induction s using Quotient.inductionOn with
  | h f =>
    intro h
    have hh := Quotient.exact h
    change M.r2 f = f ∨ M.r0 (M.r2 f) = f at hh
    rcases hh with hh | hh
    · exact M.free2 f hh
    · have h' := congrArg M.r0 hh
      rw [M.involutive0 (M.r2 f)] at h'
      exact M.separated02 f h'.symm

/-- The lower endpoint level is the matrix-factor colour of a side. -/
def sideLevelColor (level : M.Vertex → ℕ) : M.Side → ℕ :=
  Quotient.lift (fun f => min (level (Quotient.mk M.vertexSetoid f))
    (level (Quotient.mk M.vertexSetoid (M.r0 f)))) (by
    intro f g h
    change f = g ∨ M.r0 f = g at h
    rcases h with rfl | rfl
    · rfl
    · rw [M.involutive0 f]
      exact min_comm _ _)

theorem sideLevelColor_partner (level : M.Vertex → ℕ) (s : M.Side) :
    M.sideLevelColor level (M.stripSidePartner s) = M.sideLevelColor level s := by
  induction s using Quotient.inductionOn with
  | h f =>
    have hsame : (Quotient.mk M.vertexSetoid (M.r2 f) : M.Vertex) =
        Quotient.mk M.vertexSetoid f :=
      Quotient.sound (M.vertexSetoid.symm (M.vertex_r2 f))
    have hother : (Quotient.mk M.vertexSetoid (M.r0 (M.r2 f)) : M.Vertex) =
        Quotient.mk M.vertexSetoid (M.r0 f) := by
      rw [M.commute02 f]
      exact Quotient.sound (M.vertexSetoid.symm (M.vertex_r2 (M.r0 f)))
    change min (level (Quotient.mk M.vertexSetoid (M.r2 f)))
        (level (Quotient.mk M.vertexSetoid (M.r0 (M.r2 f)))) =
      min (level (Quotient.mk M.vertexSetoid f))
        (level (Quotient.mk M.vertexSetoid (M.r0 f)))
    rw [hsame, hother]

theorem sideLevelColor_lt {K : ℕ} (level : M.Vertex → ℕ)
    (hbound : ∀ v, level v ≤ K)
    (hunit : ∀ f : α,
      level (Quotient.mk M.vertexSetoid f) + 1 =
          level (Quotient.mk M.vertexSetoid (M.r0 f)) ∨
      level (Quotient.mk M.vertexSetoid (M.r0 f)) + 1 =
          level (Quotient.mk M.vertexSetoid f)) (s : M.Side) :
    M.sideLevelColor level s < K := by
  induction s using Quotient.inductionOn with
  | h f =>
    change min (level (Quotient.mk M.vertexSetoid f))
        (level (Quotient.mk M.vertexSetoid (M.r0 f))) < K
    have hleft := hbound (Quotient.mk M.vertexSetoid f)
    have hright := hbound (Quotient.mk M.vertexSetoid (M.r0 f))
    rcases hunit f with h | h <;> omega

end FlagMap

namespace FaceOrientation

variable {α : Type*} {M : FlagMap α} (O : FaceOrientation M) (R : RawEndpointColoring M)

/-- The literal pairing and transpose signs of the actual side occurrences. -/
def signedPairing : SignedPairing M.Side where
  partner := M.stripSidePartner
  involutive := M.stripSidePartner.left_inv
  free := M.stripSidePartner_free
  transpose s := R.raw (O.sideStartEquiv s).val

/-- The recovered pairing has the same actual factor colour on both sides
of every matrix strip. -/
theorem signedPairing_color_preserved (level : M.Vertex → ℕ) (s : M.Side) :
    M.sideLevelColor level ((O.signedPairing R).partner s) = M.sideLevelColor level s :=
  M.sideLevelColor_partner level s

theorem raw_eq_role_xor_transpose (f : α) :
    R.raw f = Bool.xor (O.endpoint f)
      ((O.signedPairing R).transpose (Quotient.mk M.sideSetoid f)) := by
  change R.raw f = Bool.xor (O.endpoint f)
    (R.raw (InvolutionPairColoring.start M.r0 O.endpoint f))
  cases hb : O.endpoint f with
  | false =>
      rw [InvolutionPairColoring.start_of_false M.r0 O.endpoint hb]
      cases R.raw f <;> rfl
  | true =>
      rw [InvolutionPairColoring.start_of_true M.r0 O.endpoint hb, R.along]
      cases R.raw f <;> rfl

theorem sideFlagEquiv_r2 (f : α) :
    O.sideFlagEquiv (M.r2 f) = (O.signedPairing R).across (O.sideFlagEquiv f) := by
  apply Prod.ext
  · rfl
  · change O.endpoint (M.r2 f) =
      Bool.xor (Bool.xor (O.endpoint f)
        ((O.signedPairing R).transpose (Quotient.mk M.sideSetoid f)))
        ((O.signedPairing R).transpose (Quotient.mk M.sideSetoid (M.r2 f)))
    have heq : Bool.xor (O.endpoint (M.r2 f))
        ((O.signedPairing R).transpose (Quotient.mk M.sideSetoid (M.r2 f))) =
      Bool.xor (O.endpoint f)
        ((O.signedPairing R).transpose (Quotient.mk M.sideSetoid f)) := by
      rw [← O.raw_eq_role_xor_transpose R, ← O.raw_eq_role_xor_transpose R, R.strip]
    cases hEndMoved : O.endpoint (M.r2 f) <;> cases hEnd : O.endpoint f <;>
      cases hTranspose : (O.signedPairing R).transpose (Quotient.mk M.sideSetoid f) <;>
      cases hPartnerTranspose :
          (O.signedPairing R).transpose (Quotient.mk M.sideSetoid (M.r2 f)) <;>
      simp_all

/-- The constructed literal signed boundary presentation recovers all three
actual involutions.  This is the local inverse used before checking the
completed periodic trace word on each labelled face. -/
def signedPairingFlagIso : FlagIso M ((O.signedPairing R).flagMap O.boundaryNext) where
  equiv := O.sideFlagEquiv
  map0 := O.sideFlagEquiv_r0
  map2 := O.sideFlagEquiv_r2 R
  map1 f := by
    let N := (O.signedPairing R).flagMap O.boundaryNext
    have hend : ∀ g, O.endpoint g = true →
        O.sideFlagEquiv (M.r1 g) = N.r1 (O.sideFlagEquiv g) := by
      intro g hg
      have heq : O.sideFlagEquiv g = ((O.sideFlagEquiv g).1, true) := Prod.ext rfl hg
      rw [heq]
      exact O.sideFlagEquiv_r1_end g hg
    cases hb : O.endpoint f with
    | true => exact hend f hb
    | false =>
        have hg : O.endpoint (M.r1 f) = true := by rw [O.corner, hb]; rfl
        have h := hend (M.r1 f) hg
        rw [M.involutive1 f] at h
        apply N.r1.injective
        rw [N.involutive1]
        exact h.symm

end FaceOrientation
end GinibreProducts.Ribbon
