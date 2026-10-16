import GinibreProducts.Ribbon.ValleyFreeEnumeration
import Mathlib.Data.Fintype.Sum

/-!
# Turning-colour codes for actual direct chains

A unit colour word with at most one lower turn is reconstructed from its
endpoint colours and either one upper colour, or its lower colour and the
upper colours of the two pieces.  The word length is part of the reconstructed
data and is not assumed fixed.  Downward initial and upward final steps force
the corresponding upper colours to be endpoint colours.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.ColorChain

/-- Both neighbours of the middle colour are one smaller. -/
def UpperTurn (c : ℕ → ℕ) (i : ℕ) : Prop :=
  c (i + 1) = c i + 1 ∧ c (i + 1) = c (i + 2) + 1

theorem UpperTurn.not_lowerTurn {c : ℕ → ℕ} {i : ℕ}
    (hu : UpperTurn c i) : ¬ LowerTurn c i := by
  intro hl
  obtain ⟨hu, _⟩ := hu
  obtain ⟨hl, _⟩ := hl
  omega

/-- For the explicit rise-then-fall description, an upper turn occurs
exactly at the attained peak position. -/
theorem upperTurn_iff_peak_position {c : ℕ → ℕ} {L p i : ℕ}
    (_hp : p ≤ L)
    (hup : ∀ a, a ≤ p → c a = c 0 + a)
    (hfall : ∀ a, p ≤ a → a ≤ L → c a + (a - p) = c p)
    (hi : i + 2 ≤ L) : UpperTurn c i ↔ i + 1 = p := by
  constructor
  · intro hturn
    obtain ⟨hleft, hright⟩ := hturn
    by_contra hne
    by_cases hle : i + 1 ≤ p
    · have hnext := hup (i + 2) (by omega)
      have hmid := hup (i + 1) hle
      omega
    · have hprev := hfall i (by omega) (by omega)
      have hmid := hfall (i + 1) (by omega) (by omega)
      omega
  · intro hpeak
    have hprev := hup i (by omega)
    have hmid := hup (i + 1) (by omega)
    have hnext := hfall (i + 2) (by omega) hi
    have hpColor := hup p le_rfl
    constructor <;> omega

theorem ValleyFree.upperTurn_unique {c : ℕ → ℕ} {L i j : ℕ}
    (hfree : ValleyFree c L) (hstep : UnitSteps c L)
    (hi : i + 2 ≤ L) (hj : j + 2 ≤ L)
    (hti : UpperTurn c i) (htj : UpperTurn c j) : i = j := by
  obtain ⟨p, hp, hup, hfall⟩ := exists_peak hstep hfree
  have hip := (upperTurn_iff_peak_position hp hup hfall hi).mp hti
  have hjp := (upperTurn_iff_peak_position hp hup hfall hj).mp htj
  omega

theorem ValleyFree.exists_upperTurn_iff_endpoint_peak_lt
    {c : ℕ → ℕ} {L m : ℕ}
    (hfree : ValleyFree c L) (hstep : UnitSteps c L)
    (hpeak : HasPeakColor c L m) :
    (∃ i, i + 2 ≤ L ∧ UpperTurn c i) ↔ c 0 < m ∧ c L < m := by
  obtain ⟨p, hp, hup, hfall⟩ := exists_peak hstep hfree
  have hpColor : c p = m := by
    obtain ⟨⟨j, hj, heq⟩, hbound⟩ := hpeak
    have hpBound := hbound p hp
    by_cases hjp : j ≤ p
    · have hjColor := hup j hjp
      have hpp := hup p le_rfl
      omega
    · have hjColor := hfall j (by omega) hj
      omega
  have hstart := hup p le_rfl
  have hend := hfall L hp le_rfl
  constructor
  · rintro ⟨i, hi, hturn⟩
    have hip := (upperTurn_iff_peak_position hp hup hfall hi).mp hturn
    constructor <;> omega
  · intro h
    have hp0 : 0 < p := by omega
    have hpL : p < L := by omega
    refine ⟨p - 1, by omega, ?_⟩
    exact (upperTurn_iff_peak_position hp hup hfall (by omega)).mpr (by omega)

/-- The alternatives retain turning occurrences, rather than identifying
equal-coloured turns at different positions. -/
inductive DirectTurningCode (K : ℕ) where
  | noLower (peak : Fin (K + 1))
  | oneLower (leftPeak lower rightPeak : Fin (K + 1))
  deriving DecidableEq

instance (K : ℕ) : Fintype (DirectTurningCode K) :=
  Fintype.ofEquiv
    (Fin (K + 1) ⊕ (Fin (K + 1) × Fin (K + 1) × Fin (K + 1)))
    { toFun := fun q => match q with
        | Sum.inl p => .noLower p
        | Sum.inr (p, l, q) => .oneLower p l q
      invFun := fun q => match q with
        | .noLower p => Sum.inl p
        | .oneLower p l q => Sum.inr (p, l, q)
      left_inv := by rintro (p | ⟨p, l, q⟩) <;> rfl
      right_inv := by intro code; cases code <;> rfl }

/-- A code describes the actual word through its unique valley-free pieces. -/
def DirectTurningCode.Realizes {K : ℕ} (code : DirectTurningCode K)
    (c : ℕ → ℕ) (L : ℕ) : Prop :=
  match code with
  | .noLower m => ValleyFree c L ∧ HasPeakColor c L m.val
  | .oneLower p l q =>
      ∃ i, i + 2 ≤ L ∧ LowerTurn c i ∧
        ValleyFree c (i + 1) ∧
        ValleyFree (fun j => c (i + 1 + j)) (L - (i + 1)) ∧
        c (i + 1) = l.val ∧ HasPeakColor c (i + 1) p.val ∧
        HasPeakColor (fun j => c (i + 1 + j)) (L - (i + 1)) q.val

theorem exists_directTurningCode {c : ℕ → ℕ} {K L : ℕ}
    (hstep : UnitSteps c L) (hbound : BoundedColors c K L)
    (hone : AtMostOneLowerTurn c L) :
    ∃ code : DirectTurningCode K, code.Realizes c L := by
  classical
  by_cases hturn : ∃ i, i + 2 ≤ L ∧ LowerTurn c i
  · obtain ⟨i, hi, ht⟩ := hturn
    obtain ⟨hleft, hright⟩ := split_at_only_lower_turn hone hi ht
    obtain ⟨p, hp⟩ := exists_peak_color (hstep.prefix (by omega)) hleft
    obtain ⟨q, hq⟩ := exists_peak_color
      (hstep.segment (a := i + 1) (b := L - (i + 1)) (by omega)) hright
    have hpK : p ≤ K := by
      obtain ⟨⟨j, hj, heq⟩, _⟩ := hp
      rw [← heq]
      exact hbound j (by omega)
    have hqK : q ≤ K := by
      obtain ⟨⟨j, hj, heq⟩, _⟩ := hq
      rw [← heq]
      exact hbound (i + 1 + j) (by omega)
    refine ⟨.oneLower ⟨p, by omega⟩
      ⟨c (i + 1), by have hb := hbound (i + 1) (by omega); omega⟩
      ⟨q, by omega⟩, i, hi, ht, hleft, hright, rfl, hp, hq⟩
  · have hfree : ValleyFree c L := by
      intro i hi ht
      exact hturn ⟨i, hi, ht⟩
    obtain ⟨p, hp⟩ := exists_peak_color hstep hfree
    have hpK : p ≤ K := by
      obtain ⟨⟨j, hj, heq⟩, _⟩ := hp
      rw [← heq]
      exact hbound j hj
    exact ⟨.noLower ⟨p, by omega⟩, hfree, hp⟩

/-- Equal endpoint and turning colours reconstruct the entire word, including
its length.  This statement has no supplied inverse or uniqueness hypothesis. -/
theorem DirectTurningCode.ext {K : ℕ} {code : DirectTurningCode K}
    {c d : ℕ → ℕ} {L T : ℕ}
    (hc : UnitSteps c L) (hd : UnitSteps d T)
    (hcodeC : code.Realizes c L) (hcodeD : code.Realizes d T)
    (hstart : c 0 = d 0) (hend : c L = d T) :
    L = T ∧ ∀ i, i ≤ L → c i = d i := by
  cases code with
  | noLower p =>
      exact ext_of_endpoints_peak hc hcodeC.1 hd hcodeD.1
        hcodeC.2 hcodeD.2 hstart hend
  | oneLower p l q =>
      obtain ⟨i, hi, _, hfreeCL, hfreeCR, hlowC, hpeakCL, hpeakCR⟩ := hcodeC
      obtain ⟨j, hj, _, hfreeDL, hfreeDR, hlowD, hpeakDL, hpeakDR⟩ := hcodeD
      have hleft := ext_of_endpoints_peak
        (hc.prefix (by omega)) hfreeCL (hd.prefix (by omega)) hfreeDL
        hpeakCL hpeakDL hstart (hlowC.trans hlowD.symm)
      have hright := ext_of_endpoints_peak
        (hc.segment (a := i + 1) (b := L - (i + 1)) (by omega)) hfreeCR
        (hd.segment (a := j + 1) (b := T - (j + 1)) (by omega)) hfreeDR
        hpeakCR hpeakDR
        (by simpa only [Nat.add_zero] using hlowC.trans hlowD.symm)
        (by
          have hLI : i + 1 + (L - (i + 1)) = L := by omega
          have hTJ : j + 1 + (T - (j + 1)) = T := by omega
          simpa only [hLI, hTJ] using hend)
      have hij : i = j := by have hh := hleft.1; omega
      subst j
      have hLT : L = T := by have hh := hright.1; omega
      refine ⟨hLT, ?_⟩
      intro a ha
      by_cases hai : a ≤ i + 1
      · exact hleft.2 a hai
      · have hab : a - (i + 1) ≤ L - (i + 1) := by omega
        have heq := hright.2 (a - (i + 1)) hab
        have hia : i + 1 + (a - (i + 1)) = a := by omega
        simpa only [hia] using heq

/-- All direct words, with their original finite positions. -/
def DirectWords (K : ℕ) :=
  {q : Σ L : ℕ, Word K L //
    UnitSteps q.2.extend q.1 ∧ AtMostOneLowerTurn q.2.extend q.1}

noncomputable def DirectWords.turningCode {K : ℕ} (q : DirectWords K) :
    DirectTurningCode K :=
  Classical.choose (exists_directTurningCode q.property.1 q.val.2.extend_bounded q.property.2)

theorem DirectWords.turningCode_realizes {K : ℕ} (q : DirectWords K) :
    q.turningCode.Realizes q.val.2.extend q.val.1 :=
  Classical.choose_spec
    (exists_directTurningCode q.property.1 q.val.2.extend_bounded q.property.2)

noncomputable def DirectWords.endpointTurningCode {K : ℕ} (q : DirectWords K) :
    Fin (K + 1) × Fin (K + 1) × DirectTurningCode K :=
  (q.val.2 0, q.val.2 (Fin.last q.val.1), q.turningCode)

theorem DirectWords.endpointTurningCode_injective {K : ℕ} :
    Function.Injective (endpointTurningCode (K := K)) := by
  intro x y h
  have hstart : x.val.2.extend 0 = y.val.2.extend 0 := by
    simpa only [Word.extend_zero, endpointTurningCode] using
      congrArg (fun z => z.1.val) h
  have hend : x.val.2.extend x.val.1 = y.val.2.extend y.val.1 := by
    simpa only [Word.extend_last, endpointTurningCode] using
      congrArg (fun z => z.2.1.val) h
  have hcode : x.turningCode = y.turningCode := congrArg (fun z => z.2.2) h
  have hyCode : x.turningCode.Realizes y.val.2.extend y.val.1 := by
    rw [hcode]
    exact y.turningCode_realizes
  have hext := DirectTurningCode.ext x.property.1 y.property.1
    x.turningCode_realizes hyCode hstart hend
  rcases x with ⟨⟨L, u⟩, hx⟩
  rcases y with ⟨⟨T, v⟩, hy⟩
  change L = T ∧ _ at hext
  obtain ⟨hLT, hext⟩ := hext
  subst T
  apply Subtype.ext
  apply congrArg (Sigma.mk L)
  funext i
  apply Fin.ext
  have hi : i.val ≤ L := Nat.le_of_lt_succ i.isLt
  simpa only [Word.extend_fin] using hext i.val hi

instance directWords_finite (K : ℕ) : Finite (DirectWords K) :=
  Finite.of_injective DirectWords.endpointTurningCode
    DirectWords.endpointTurningCode_injective

/-- A valley-free word beginning down has its upper colour at the initial
endpoint, so that upper colour is not an independent choice. -/
theorem peakColor_eq_start_of_initial_down {c : ℕ → ℕ} {L m : ℕ}
    (hstep : UnitSteps c L) (hfree : ValleyFree c L)
    (hpeak : HasPeakColor c L m) (_hL : 0 < L)
    (hdown : c 0 = c 1 + 1) : m = c 0 := by
  obtain ⟨p, hp, hup, hfall⟩ := exists_peak hstep hfree
  have hpzero : p = 0 := by
    by_contra hpzero
    have hfirst := hup 1 (by omega)
    omega
  obtain ⟨⟨j, hj, heq⟩, hbound⟩ := hpeak
  have hfallj := hfall j (by omega) hj
  have hzero := hbound 0 (Nat.zero_le L)
  rw [hpzero] at hfallj
  omega

/-- The reversed endpoint statement for an upward final step. -/
theorem peakColor_eq_end_of_final_up {c : ℕ → ℕ} {L m : ℕ}
    (hstep : UnitSteps c L) (hfree : ValleyFree c L)
    (hpeak : HasPeakColor c L m) (hL : 0 < L)
    (hupLast : c L = c (L - 1) + 1) : m = c L := by
  obtain ⟨p, hp, hup, hfall⟩ := exists_peak hstep hfree
  have hpL : p = L := by
    by_contra hpL
    have hlast := hfall L hp le_rfl
    have hprev := hfall (L - 1) (by omega) (by omega)
    omega
  obtain ⟨⟨j, hj, heq⟩, hbound⟩ := hpeak
  have hpeakEnd := hup L (by omega)
  have hboundj := hup j (by omega)
  have hend := hbound L le_rfl
  omega

def DirectTurningCode.firstPeak {K : ℕ} : DirectTurningCode K → Fin (K + 1)
  | .noLower p => p
  | .oneLower p _ _ => p

def DirectTurningCode.lastPeak {K : ℕ} : DirectTurningCode K → Fin (K + 1)
  | .noLower p => p
  | .oneLower _ _ q => q

theorem DirectTurningCode.firstPeak_eq_start_of_initial_down {K : ℕ}
    {code : DirectTurningCode K} {c : ℕ → ℕ} {L : ℕ}
    (hstep : UnitSteps c L) (hcode : code.Realizes c L)
    (hL : 0 < L) (hdown : c 0 = c 1 + 1) :
    code.firstPeak.val = c 0 := by
  cases code with
  | noLower p =>
      exact peakColor_eq_start_of_initial_down hstep hcode.1 hcode.2 hL hdown
  | oneLower p l q =>
      obtain ⟨i, hi, _, hleft, _, _, hpeak, _⟩ := hcode
      exact peakColor_eq_start_of_initial_down
        (hstep.prefix (by omega)) hleft hpeak (by omega) hdown

theorem DirectTurningCode.lastPeak_eq_end_of_final_up {K : ℕ}
    {code : DirectTurningCode K} {c : ℕ → ℕ} {L : ℕ}
    (hstep : UnitSteps c L) (hcode : code.Realizes c L)
    (hL : 0 < L) (hupLast : c L = c (L - 1) + 1) :
    code.lastPeak.val = c L := by
  cases code with
  | noLower p =>
      exact peakColor_eq_end_of_final_up hstep hcode.1 hcode.2 hL hupLast
  | oneLower p l q =>
      obtain ⟨i, hi, _, _, hright, _, _, hpeak⟩ := hcode
      have hlast : i + 1 + (L - (i + 1)) = L := by omega
      have hprev : i + 1 + (L - (i + 1) - 1) = L - 1 := by omega
      have hpeakEnd := peakColor_eq_end_of_final_up
        (hstep.segment (a := i + 1) (b := L - (i + 1)) (by omega))
        hright hpeak (by omega) (by simpa only [hlast, hprev] using hupLast)
      simpa only [DirectTurningCode.lastPeak, hlast] using hpeakEnd

/-- Fixing both endpoint colours leaves just the turning code to encode the
word.  This is the injection used for the direct-chain colour sums. -/
theorem DirectWords.eq_of_turningCode_eq {K : ℕ} {x y : DirectWords K}
    (hstart : x.val.2 0 = y.val.2 0)
    (hend : x.val.2 (Fin.last x.val.1) = y.val.2 (Fin.last y.val.1))
    (hcode : x.turningCode = y.turningCode) : x = y := by
  apply DirectWords.endpointTurningCode_injective
  exact Prod.ext hstart (Prod.ext hend hcode)

end GinibreProducts.Ribbon.ColorChain
