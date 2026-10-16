import GinibreProducts.Ribbon.CyclePacketExtensionality
import GinibreProducts.Ribbon.TraceCycleForward

/-!
# Every original lower-cut occurrence is one actual rooted cycle packet

Both inverse laws preserve the literal chosen occurrence. The grading is
the lower-vertex count extracted from the same original matching; periodic
words and the two cuts of a one-face lower vertex are never identified.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CycleCutPacketEquiv
noncomputable section

open CycleRootedPackets CycleTraceDecoding TraceCycleForward
open GinibreProducts.TraceExpansion

variable {K : ℕ} [NeZero K]

section OneFace

variable {n : Fin 1 → ℕ} (hn : ∀ j, 0 < n j)

abbrev OneCutData :=
  Σ A : TraceZeroCore.Matching K n,
    TraceZeroCore.Cuts A (by decide) (NeZero.pos K) hn 0

def oneEncode (x : OneCutData (K := K) hn) : RootedPacketAt K true n :=
  onePacketAt x.1 hn x.2

def oneDecode (P : RootedPacketAt K true n) : OneCutData (K := K) hn :=
  ⟨P.zeroMatching, P.reverseCut⟩

theorem oneEncode_oneDecode (P : RootedPacketAt K true n) :
    oneEncode (K := K) hn (oneDecode (K := K) hn P) = P := by
  apply RootedPacketAt.ext_of_matching_root (K := K) (τ := true) (n := n)
    (oneEncode (K := K) hn (oneDecode (K := K) hn P)) P
  · exact onePacketAt_matching P.zeroMatching hn P.reverseCut
  · exact (onePacketAt_original_root P.zeroMatching hn P.reverseCut).trans
      P.reverseCut_original

theorem oneEncode_injective : Function.Injective (oneEncode (K := K) hn) := by
  rintro ⟨A, c⟩ ⟨B, d⟩ h
  have hM := congrArg (fun P : RootedPacketAt K true n => P.matching) h
  change (onePacketAt A hn c).matching = (onePacketAt B hn d).matching at hM
  rw [onePacketAt_matching, onePacketAt_matching] at hM
  have hAB : A = B := Subtype.ext (Subtype.ext (Subtype.ext hM))
  subst B
  have hroot := congrArg
    (fun P : RootedPacketAt K true n =>
      P.originalFlag (CycleClosure.cycleRoot P.word.length_pos)) h
  change (onePacketAt A hn c).originalFlag
      (CycleClosure.cycleRoot (onePacketAt A hn c).word.length_pos) =
    (onePacketAt A hn d).originalFlag
      (CycleClosure.cycleRoot (onePacketAt A hn d).word.length_pos) at hroot
  rw [onePacketAt_original_root, onePacketAt_original_root] at hroot
  have hflag := (onePruning A hn).transport.inclusion.injective hroot
  have hcorner := congrArg
    (fun f => (Quotient.mk (onePruning A hn).core.map.cornerSetoid f :
      (onePruning A hn).core.map.Corner)) hflag
  have hcd : c = d := by
    apply Subtype.ext
    exact ((onePruning A hn).cycleLowerCutStart_corner (NeZero.pos K) hn 0 c).symm.trans
      (hcorner.trans ((onePruning A hn).cycleLowerCutStart_corner (NeZero.pos K) hn 0 d))
  cases hcd
  rfl

theorem oneDecode_oneEncode (x : OneCutData (K := K) hn) :
    oneDecode (K := K) hn (oneEncode (K := K) hn x) = x :=
  oneEncode_injective (K := K) hn (oneEncode_oneDecode (K := K) hn (oneEncode (K := K) hn x))

/-- The original matching and every lower cut, with both actual inverse laws. -/
def oneCutPacketEquiv : OneCutData (K := K) hn ≃ RootedPacketAt K true n where
  toFun := oneEncode (K := K) hn
  invFun := oneDecode (K := K) hn
  left_inv := oneDecode_oneEncode (K := K) hn
  right_inv := oneEncode_oneDecode (K := K) hn

theorem oneCutPacketEquiv_matching (x : OneCutData (K := K) hn) :
    (oneCutPacketEquiv (K := K) hn x).matching = x.1.1.1.1 :=
  onePacketAt_matching x.1 hn x.2

theorem oneCutPacketEquiv_lower_count (x : OneCutData (K := K) hn) :
    Nat.card (CycleColorBlocks.lowerSet (oneCutPacketEquiv (K := K) hn x).word.colors) =
      (TraceZeroCore.extract x.1 (by decide) (NeZero.pos K) hn).cycleLowerCount :=
  onePacketAt_lower_count x.1 hn x.2

abbrev OneCutFibre (r : ℕ) :=
  {x : OneCutData (K := K) hn //
    (TraceZeroCore.extract x.1 (by decide) (NeZero.pos K) hn).cycleLowerCount = r}

/-- The turn grading uses the very same pruning as the original cut fibre. -/
def oneCutFibrePacketEquiv (r : ℕ) : OneCutFibre (K := K) hn r ≃
    {P : RootedPacketAt K true n // Nat.card (CycleColorBlocks.lowerSet P.word.colors) = r} :=
  (oneCutPacketEquiv (K := K) hn).subtypeEquiv fun x => by
    rw [oneCutPacketEquiv_lower_count (K := K) hn x]

end OneFace

section TwoFaces

variable {n : Fin 2 → ℕ} (hn : ∀ j, 0 < n j)

abbrev TwoFalseCutData :=
  Σ A : TraceTwoFaceFalseMatching K n,
    TraceZeroCore.Cuts A.val (by decide) (NeZero.pos K) hn 0

def twoFalseEncode (x : TwoFalseCutData (K := K) hn) : RootedPacketAt K false n :=
  twoPacketAt x.1 hn x.2

def twoFalseDecode (P : RootedPacketAt K false n) : TwoFalseCutData (K := K) hn :=
  ⟨P.falseMatching, P.reverseCut⟩

theorem twoFalseEncode_twoFalseDecode (P : RootedPacketAt K false n) :
    twoFalseEncode (K := K) hn (twoFalseDecode (K := K) hn P) = P := by
  apply RootedPacketAt.ext_of_matching_root (K := K) (τ := false) (n := n)
    (twoFalseEncode (K := K) hn (twoFalseDecode (K := K) hn P)) P
  · exact twoPacketAt_matching P.falseMatching hn P.reverseCut
  · exact (twoPacketAt_original_root P.falseMatching hn P.reverseCut).trans
      P.reverseCut_original

theorem twoFalseEncode_injective : Function.Injective (twoFalseEncode (K := K) hn) := by
  rintro ⟨A, c⟩ ⟨B, d⟩ h
  have hM := congrArg (fun P : RootedPacketAt K false n => P.matching) h
  change (twoPacketAt A hn c).matching = (twoPacketAt B hn d).matching at hM
  rw [twoPacketAt_matching, twoPacketAt_matching] at hM
  have hAB : A = B := Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext hM)))
  subst B
  have hroot := congrArg
    (fun P : RootedPacketAt K false n =>
      P.originalFlag (CycleClosure.cycleRoot P.word.length_pos)) h
  change (twoPacketAt A hn c).originalFlag
      (CycleClosure.cycleRoot (twoPacketAt A hn c).word.length_pos) =
    (twoPacketAt A hn d).originalFlag
      (CycleClosure.cycleRoot (twoPacketAt A hn d).word.length_pos) at hroot
  rw [twoPacketAt_original_root, twoPacketAt_original_root] at hroot
  have hflag := (twoPruning A hn).transport.inclusion.injective hroot
  have hcorner := congrArg
    (fun f => (Quotient.mk (twoPruning A hn).core.map.cornerSetoid f :
      (twoPruning A hn).core.map.Corner)) hflag
  have hcd : c = d := by
    apply Subtype.ext
    exact ((twoPruning A hn).cycleLowerCutStart_corner (NeZero.pos K) hn 0 c).symm.trans
      (hcorner.trans ((twoPruning A hn).cycleLowerCutStart_corner (NeZero.pos K) hn 0 d))
  cases hcd
  rfl

theorem twoFalseDecode_twoFalseEncode (x : TwoFalseCutData (K := K) hn) :
    twoFalseDecode (K := K) hn (twoFalseEncode (K := K) hn x) = x :=
  twoFalseEncode_injective (K := K) hn (twoFalseEncode_twoFalseDecode (K := K) hn (twoFalseEncode (K := K) hn x))

/-- The actual false-role sector, including every original cut occurrence. -/
def twoFalseCutPacketEquiv : TwoFalseCutData (K := K) hn ≃ RootedPacketAt K false n where
  toFun := twoFalseEncode (K := K) hn
  invFun := twoFalseDecode (K := K) hn
  left_inv := twoFalseDecode_twoFalseEncode (K := K) hn
  right_inv := twoFalseEncode_twoFalseDecode (K := K) hn

theorem twoFalseCutPacketEquiv_matching (x : TwoFalseCutData (K := K) hn) :
    (twoFalseCutPacketEquiv (K := K) hn x).matching = x.1.1.1.1.1 :=
  twoPacketAt_matching x.1 hn x.2

theorem twoFalseCutPacketEquiv_lower_count (x : TwoFalseCutData (K := K) hn) :
    Nat.card (CycleColorBlocks.lowerSet (twoFalseCutPacketEquiv (K := K) hn x).word.colors) =
      (TraceZeroCore.extract x.1.val (by decide) (NeZero.pos K) hn).cycleLowerCount :=
  twoPacketAt_lower_count x.1 hn x.2

abbrev TwoFalseCutFibre (r : ℕ) :=
  {x : TwoFalseCutData (K := K) hn //
    (TraceZeroCore.extract x.1.val (by decide) (NeZero.pos K) hn).cycleLowerCount = r}

def twoFalseCutFibrePacketEquiv (r : ℕ) : TwoFalseCutFibre (K := K) hn r ≃
    {P : RootedPacketAt K false n // Nat.card (CycleColorBlocks.lowerSet P.word.colors) = r} :=
  (twoFalseCutPacketEquiv (K := K) hn).subtypeEquiv fun x => by
    rw [twoFalseCutPacketEquiv_lower_count (K := K) hn x]

end TwoFaces
end
end GinibreProducts.Ribbon.CycleCutPacketEquiv
