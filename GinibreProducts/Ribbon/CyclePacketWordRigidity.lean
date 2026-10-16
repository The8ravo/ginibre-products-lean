import GinibreProducts.Ribbon.CyclePacketComparison
import GinibreProducts.Ribbon.CyclePacketLevels

/-! # The original matching and its literal root recover the height word -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CycleRootedPackets.RootedPacketAt
noncomputable section

open CycleTraceDecoding GinibreProducts.TraceExpansion

variable {K : ℕ} [NeZero K] {τ : Bool} {n : Fin (faceCount τ) → ℕ}
    (P Q : RootedPacketAt K τ n)

theorem word_heq_of_matching_root (hM : P.matching = Q.matching)
    (hroot : P.originalFlag (CycleClosure.cycleRoot P.word.length_pos) =
      Q.originalFlag (CycleClosure.cycleRoot Q.word.length_pos)) : HEq P.word Q.word := by
  have hN := P.length_eq_of_matching Q hM
  rcases P with ⟨N, W, p, hl, hp⟩
  rcases Q with ⟨N', V, q, hl', hq⟩
  change N = N' at hN
  subst N'
  let P : RootedPacketAt K τ n := ⟨N, W, p, hl, hp⟩
  let Q : RootedPacketAt K τ n := ⟨N, V, q, hl', hq⟩
  have hflags : ∀ f : CycleFlagCoordinates.Flag N, Q.originalFlag f = P.originalFlag f := by
    intro f
    have h := P.originalFlag_congr_of_root Q hM hroot f
    change Q.originalFlag f = P.originalFlag f at h
    exact h
  have hlevels : ∀ i : Fin N, (W.level i).val = (V.level i).val := by
    intro i
    calc
      (W.level i).val = traceFlagLevelNat K n P.matching (P.originalFlag (i, false, false)) :=
        (P.originalFlag_level (i, false, false)).symm
      _ = traceFlagLevelNat K n Q.matching (Q.originalFlag (i, false, false)) := by
        have hf := congrArg (traceFlagLevelNat K n P.matching)
          (hflags (i, false, false)).symm
        have hm := congrArg
          (fun M => traceFlagLevelNat K n M (Q.originalFlag (i, false, false))) hM
        exact hf.trans hm
      _ = (V.level i).val := Q.originalFlag_level (i, false, false)
  have hcolors : W.colors = V.colors := by
    funext z
    letI : NeZero N := ⟨Nat.ne_of_gt W.length_pos⟩
    let i : Fin N := ⟨z.val, ZMod.val_lt z⟩
    apply Fin.ext
    simpa only [CycleColoredContours.HeightWord.level,
      CycleColoredContours.HeightWord.position, i, ZMod.natCast_zmod_val] using hlevels i
  have hword : W = V := by
    cases W
    cases V
    cases hcolors
    rfl
  exact heq_of_eq hword

end
end GinibreProducts.Ribbon.CycleRootedPackets.RootedPacketAt
