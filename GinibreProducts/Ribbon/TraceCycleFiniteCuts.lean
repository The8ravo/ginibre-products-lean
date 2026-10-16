import GinibreProducts.Ribbon.TraceZeroCore
import GinibreProducts.Series.CycleCutFibreSums

/-!
# The actual finite matching and cut carriers for the exceptional sectors

The turn number and every cut are extracted from the same original
matching. Original counts, cut multiplicities, and the Boolean two-face
factor are proved here; no cycle-packet count is supplied as a premise.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceCycleFiniteCuts
noncomputable section
attribute [local instance] Classical.propDecidable

open TraceExpansion Cumulants

theorem card_matching {s : ℕ} (K : ℕ) (n : Fin s → ℕ) :
    Nat.card (TraceZeroCore.Matching K n) = connectedGraphDefectCount K n (0 : ℤ) := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype _

variable {s K : ℕ} {n : Fin s → ℕ}
  (hs : 0 < s) (hK : 0 < K) (hn : ∀ j, 0 < n j)

def turns (A : TraceZeroCore.Matching K n) : ℕ :=
  (TraceZeroCore.extract A hs hK hn).cycleLowerCount

theorem turns_pos (A : TraceZeroCore.Matching K n) : 0 < turns hs hK hn A :=
  (TraceZeroCore.extract A hs hK hn).cycleLowerCount_pos A.2
    (TraceZeroCore.extract A hs hK hn).cycleWitnessFlag

abbrev Cuts (A : TraceZeroCore.Matching K n) (j : Fin s) :=
  TraceZeroCore.Cuts A hs hK hn j

abbrev CutFibre (j : Fin s) (r : ℕ) :=
  CycleCutFibreSums.CutFibre (fun A : TraceZeroCore.Matching K n => Cuts hs hK hn A j)
    (turns hs hK hn) r

theorem cuts_nonempty (A : TraceZeroCore.Matching K n) (j : Fin s) :
    Nonempty (Cuts hs hK hn A j) :=
  (TraceZeroCore.extract A hs hK hn).cycleTraceLowerCuts_nonempty A.2 hK hn j

section OneFace

variable {K n : ℕ} (hK : 0 < K) (hn : 0 < n)

abbrev OneMatching := TraceZeroCore.Matching K (fun _ : Fin 1 => n)

def oneTurns (A : OneMatching (K := K) (n := n)) : ℕ :=
  turns (by decide) hK (fun _ => hn) A

abbrev OneCuts (A : OneMatching (K := K) (n := n)) :=
  Cuts (by decide) hK (fun _ => hn) A 0

abbrev OneCutFibre (r : ℕ) :=
  CycleCutFibreSums.CutFibre (OneCuts hK hn) (oneTurns hK hn) r

theorem oneTurns_pos (A : OneMatching (K := K) (n := n)) : 0 < oneTurns hK hn A :=
  turns_pos (by decide) hK (fun _ => hn) A

theorem card_oneCuts (A : OneMatching (K := K) (n := n)) :
    Nat.card (OneCuts hK hn A) = 2 * oneTurns hK hn A :=
  (TraceZeroCore.extract A (by decide) hK (fun _ => hn)).cycleTraceLowerCuts_card_one
    A.2 hK (fun _ => hn) 0

end OneFace

section TwoFaces

variable {K : ℕ} {n : Fin 2 → ℕ} (hK : 0 < K) (hn : ∀ j, 0 < n j)

def falseTurns (A : TraceTwoFaceFalseMatching K n) : ℕ :=
  turns (by decide) hK hn A.val

abbrev FalseCuts (A : TraceTwoFaceFalseMatching K n) :=
  Cuts (by decide) hK hn A.val 0

abbrev FalseCutFibre (r : ℕ) :=
  CycleCutFibreSums.CutFibre (FalseCuts hK hn) (falseTurns hK hn) r

theorem falseTurns_pos (A : TraceTwoFaceFalseMatching K n) : 0 < falseTurns hK hn A :=
  turns_pos (by decide) hK hn A.val

theorem card_falseCuts (A : TraceTwoFaceFalseMatching K n) :
    Nat.card (FalseCuts hK hn A) = falseTurns hK hn A :=
  (TraceZeroCore.extract A.val (by decide) hK hn).cycleTraceLowerCuts_card_two A.val.2 hK hn 0

theorem count_twoFaces_eq_twice_false (K : ℕ) (n : Fin 2 → ℕ) :
    connectedGraphDefectCount K n (0 : ℤ) = 2 * Nat.card (TraceTwoFaceFalseMatching K n) := by
  rw [← card_matching K n]
  exact card_traceTwoFaceZeroMatching K n

end TwoFaces
end
end GinibreProducts.Ribbon.TraceCycleFiniteCuts
