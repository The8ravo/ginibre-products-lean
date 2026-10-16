import GinibreProducts.Ribbon.DirectEnumeration
import GinibreProducts.Ribbon.CornerFactors
import GinibreProducts.Model.Definitions
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Corners of the actual finite direct words

Every interior position of a direct colour word contributes its literal
corner from the corner table.  Counting changes of step direction gives an
exact upper-minus-lower identity.  In particular there are at most two upper
turns, and the total number of exposed tree slots is linear in the colour
range.  The endpoint signs also force precisely the upper turns needed in
the finite turning-code mass bound.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.ColorChain

/-- The two signs are read outwards from the retained endpoints.  `true`
means a decreasing outward step at either endpoint. -/
def DirectWords.HasEndSigns {K : ℕ} (q : DirectWords K) (a b : Bool) : Prop :=
  0 < q.val.1 ∧
    (if a then q.val.2.extend 0 = q.val.2.extend 1 + 1
      else q.val.2.extend 1 = q.val.2.extend 0 + 1) ∧
    (if b then q.val.2.extend q.val.1 = q.val.2.extend (q.val.1 - 1) + 1
      else q.val.2.extend (q.val.1 - 1) = q.val.2.extend q.val.1 + 1)

end GinibreProducts.Ribbon.ColorChain

namespace GinibreProducts.Decorations

open Ribbon.ColorChain Ribbon.CornerFactors

local instance directLowerTurnDecidable (c : ℕ → ℕ) (i : ℕ) :
    Decidable (LowerTurn c i) := by
  unfold LowerTurn
  infer_instance

local instance directUpperTurnDecidable (c : ℕ → ℕ) (i : ℕ) :
    Decidable (UpperTurn c i) := by
  unfold UpperTurn
  infer_instance

/-- The corner at interior position `i+1`, with its original occurrence. -/
def directCorner (c : ℕ → ℕ) (i : ℕ) : Corner :=
  ⟨c (i + 1), if LowerTurn c i then .lower else if UpperTurn c i then .upper
    else .monotone⟩

/-- Both endpoints are omitted; all original interior occurrences remain. -/
def directCorners (c : ℕ → ℕ) (L : ℕ) : List Corner :=
  (List.range (L - 1)).map (directCorner c)

def lowerIndicator (c : Corner) : ℕ :=
  match c.passage with
  | .lower => 1
  | _ => 0

def lowerCount (cs : List Corner) : ℕ := (cs.map lowerIndicator).sum

@[simp] theorem lowerCount_nil : lowerCount [] = 0 := rfl

@[simp] theorem lowerCount_cons (c : Corner) (cs : List Corner) :
    lowerCount (c :: cs) = lowerIndicator c + lowerCount cs := rfl

@[simp] theorem lowerCount_append (a b : List Corner) :
    lowerCount (a ++ b) = lowerCount a + lowerCount b := by
  simp [lowerCount]

@[simp] theorem directCorners_zero (c : ℕ → ℕ) : directCorners c 0 = [] := rfl

@[simp] theorem directCorners_one (c : ℕ → ℕ) : directCorners c 1 = [] := rfl

theorem directCorners_succ (c : ℕ → ℕ) (n : ℕ) :
    directCorners c (n + 2) = directCorners c (n + 1) ++ [directCorner c n] := by
  simp [directCorners, List.range_succ]

@[simp] theorem directCorners_length (c : ℕ → ℕ) (L : ℕ) :
    (directCorners c L).length = L - 1 := by
  simp [directCorners]

@[simp] theorem lowerIndicator_directCorner (c : ℕ → ℕ) (i : ℕ) :
    lowerIndicator (directCorner c i) = if LowerTurn c i then 1 else 0 := by
  unfold directCorner
  split_ifs <;> rfl

/-- The upward-step indicator, used only in the telescoping count. -/
def directRise (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  if c (i + 1) = c i + 1 then 1 else 0

theorem directRise_le_one (c : ℕ → ℕ) (i : ℕ) : directRise c i ≤ 1 := by
  unfold directRise
  split_ifs <;> omega

theorem directCorner_balance {c : ℕ → ℕ} {L i : ℕ}
    (hs : UnitSteps c L) (hi : i + 2 ≤ L) :
    upperIndicator (directCorner c i) + directRise c (i + 1) =
      lowerIndicator (directCorner c i) + directRise c i := by
  rcases hs i (by omega) with hleft | hleft <;>
    rcases hs (i + 1) (by omega) with hright | hright
  · have hl : ¬ LowerTurn c i := by
      rintro ⟨hl, _⟩
      omega
    have hu : ¬ UpperTurn c i := by
      rintro ⟨_, hu⟩
      have hr : c (i + 2) = c (i + 1) + 1 := by
        simpa only [Nat.add_assoc] using hright
      omega
    simp [directCorner, hl, hu, upperIndicator, lowerIndicator, directRise,
      hleft, hright]
  · have hl : ¬ LowerTurn c i := by
      rintro ⟨hl, _⟩
      omega
    have hu : UpperTurn c i := by
      exact ⟨hleft, by simpa only [Nat.add_assoc] using hright⟩
    have hr : ¬ c (i + 1 + 1) = c (i + 1) + 1 := by omega
    simp only [directCorner, if_neg hl, if_pos hu, upperIndicator, lowerIndicator,
      directRise, if_pos hleft, if_neg hr, Nat.add_zero, Nat.zero_add]
  · have hl : LowerTurn c i := by
      exact ⟨hleft, by simpa only [Nat.add_assoc] using hright⟩
    have hnl : ¬ c (i + 1) = c i + 1 := by omega
    simp [directCorner, hl, upperIndicator, lowerIndicator, directRise,
      hnl, hright]
  · have hl : ¬ LowerTurn c i := by
      rintro ⟨_, hl⟩
      have hr : c (i + 1) = c (i + 2) + 1 := by
        simpa only [Nat.add_assoc] using hright
      omega
    have hu : ¬ UpperTurn c i := by
      rintro ⟨hu, _⟩
      omega
    have hnl : ¬ c (i + 1) = c i + 1 := by omega
    have hnr : ¬ c (i + 1 + 1) = c (i + 1) + 1 := by omega
    simp [directCorner, hl, hu, upperIndicator, lowerIndicator, directRise,
      hnl, hnr]

/-- Turn counting telescopes along the original sequence of unit steps. -/
theorem directCorners_balance {c : ℕ → ℕ} {L : ℕ}
    (hs : UnitSteps c L) (hL : 0 < L) :
    upperCount (directCorners c L) + directRise c (L - 1) =
      lowerCount (directCorners c L) + directRise c 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  clear hL
  revert hs
  induction n with
  | zero => intro hs; simp
  | succ n ih =>
      intro hs
      have hp := ih (hs.prefix (by omega))
      have hb := directCorner_balance hs (i := n) (by omega)
      change upperCount (directCorners c (n + 2)) + directRise c (n + 1) =
        lowerCount (directCorners c (n + 2)) + directRise c 0
      rw [directCorners_succ]
      simp only [upperCount_append, upperCount_cons, upperCount_nil,
        lowerCount_append, lowerCount_cons, lowerCount_nil, Nat.add_zero]
      change upperCount (directCorners c (n + 1)) + directRise c n =
        lowerCount (directCorners c (n + 1)) + directRise c 0 at hp
      omega

theorem directCorners_lowerCount_eq_zero {c : ℕ → ℕ} {L : ℕ}
    (hf : ValleyFree c L) : lowerCount (directCorners c L) = 0 := by
  cases L with
  | zero => rfl
  | succ n =>
      revert hf
      induction n with
      | zero => intro hf; rfl
      | succ n ih =>
          intro hf
          have hp := ih (hf.prefix (by omega))
          have hn : ¬ LowerTurn c n := hf n (by omega)
          rw [show n + 1 + 1 = n + 2 by omega, directCorners_succ]
          simp [hp, hn]

theorem directCorners_lowerCount_le_one {c : ℕ → ℕ} {L : ℕ}
    (ho : AtMostOneLowerTurn c L) : lowerCount (directCorners c L) ≤ 1 := by
  cases L with
  | zero => simp
  | succ n =>
      revert ho
      induction n with
      | zero => intro ho; simp
      | succ n ih =>
          intro ho
          have hp := ih (fun i j hi hj hti htj => ho i j (by omega) (by omega) hti htj)
          rw [show n + 1 + 1 = n + 2 by omega, directCorners_succ]
          by_cases hn : LowerTurn c n
          · have hf : ValleyFree c (n + 1) := by
              intro i hi ht
              have he := ho i n (by omega) (by omega) ht hn
              omega
            simp [directCorners_lowerCount_eq_zero hf, hn]
          · simpa [hn] using hp

theorem directCorners_lowerCount_pos {c : ℕ → ℕ} {L i : ℕ}
    (hi : i + 2 ≤ L) (ht : LowerTurn c i) :
    1 ≤ lowerCount (directCorners c L) := by
  have hm : 1 ∈ (directCorners c L).map lowerIndicator := by
    apply List.mem_map.mpr
    refine ⟨directCorner c i, ?_, by simp [ht]⟩
    apply List.mem_map.mpr
    exact ⟨i, List.mem_range.mpr (by omega), rfl⟩
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) 1 hm

theorem directCorners_upperCount_le_two {c : ℕ → ℕ} {L : ℕ}
    (hs : UnitSteps c L) (ho : AtMostOneLowerTurn c L) :
    upperCount (directCorners c L) ≤ 2 := by
  by_cases hL : 0 < L
  · have hb := directCorners_balance hs hL
    have hl := directCorners_lowerCount_le_one ho
    have hr := directRise_le_one c 0
    omega
  · have : L = 0 := by omega
    simp [this]

theorem directCorner_admissible {c : ℕ → ℕ} {K L i : ℕ}
    (hs : UnitSteps c L) (hb : BoundedColors c K L) (hi : i + 2 ≤ L) :
    Admissible K (directCorner c i) := by
  have hb0 := hb i (by omega)
  have hb1 := hb (i + 1) (by omega)
  have hb2 := hb (i + 2) hi
  unfold directCorner
  split_ifs with hl hu
  · change c (i + 1) < K
    obtain ⟨hl, _⟩ := hl
    omega
  · change 0 < c (i + 1) ∧ c (i + 1) ≤ K
    obtain ⟨hu, _⟩ := hu
    omega
  · change 0 < c (i + 1) ∧ c (i + 1) < K
    have hs0 := hs i (by omega)
    have hs1 : c (i + 2) = c (i + 1) + 1 ∨
        c (i + 1) = c (i + 2) + 1 := by
      simpa only [Nat.add_assoc] using hs (i + 1) (by omega)
    rcases hs0 with hleft | hleft <;> rcases hs1 with hright | hright
    · constructor <;> omega
    · exact False.elim (hu ⟨hleft, hright⟩)
    · exact False.elim (hl ⟨hleft, hright⟩)
    · constructor <;> omega

theorem directCorners_admissible {c : ℕ → ℕ} {K L : ℕ}
    (hs : UnitSteps c L) (hb : BoundedColors c K L) :
    ∀ q ∈ directCorners c L, Admissible K q := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  exact directCorner_admissible hs hb (by have ht := List.mem_range.mp hi; omega)

theorem exposedCount_le_length_add_turns {K : ℕ} {cs : List Corner}
    (hb : ∀ c ∈ cs, c.color ≤ K) :
    exposedCount K cs ≤ cs.length + K * (upperCount cs + lowerCount cs) := by
  revert hb
  induction cs with
  | nil => intro hb; simp
  | cons c cs ih =>
      intro hb
      have hc := hb c (by simp)
      have hp := ih (fun x hx => hb x (by simp [hx]))
      have ht : exposed K c ≤ 1 + K * (upperIndicator c + lowerIndicator c) := by
        rcases c with ⟨color, passage⟩
        cases passage <;> simp [exposed, upperIndicator, lowerIndicator] at * <;> omega
      simp only [exposedCount_cons, upperCount_cons, lowerCount_cons,
        List.length_cons, Nat.mul_add] at *
      omega

/-- Actual interior corners of one of the finite direct words. -/
def directWordCorners {K : ℕ} (q : DirectWords K) : List Corner :=
  directCorners q.val.2.extend q.val.1

theorem directWordCorners_admissible {K : ℕ} (q : DirectWords K) :
    ∀ c ∈ directWordCorners q, Admissible K c :=
  directCorners_admissible q.property.1 q.val.2.extend_bounded

theorem directWordCorners_upperCount_le {K : ℕ} (q : DirectWords K) :
    upperCount (directWordCorners q) ≤ 2 :=
  directCorners_upperCount_le_two q.property.1 q.property.2

theorem directWordCorners_exposedCount_le_seven_mul {K : ℕ} (q : DirectWords K) :
    exposedCount K (directWordCorners q) ≤ 7 * K := by
  have hl := length_le_four_mul q.property.1 q.val.2.extend_bounded q.property.2
  have hu := directWordCorners_upperCount_le q
  have hd := directCorners_lowerCount_le_one q.property.2
  have he := exposedCount_le_length_add_turns (cs := directWordCorners q) (K := K) (by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    exact q.val.2.extend_bounded (i + 1) (by have ht := List.mem_range.mp hi; omega))
  change lowerCount (directWordCorners q) ≤ 1 at hd
  have ht : upperCount (directWordCorners q) + lowerCount (directWordCorners q) ≤ 3 := by
    omega
  have hm := Nat.mul_le_mul_left K ht
  have hlen : (directWordCorners q).length = q.val.1 - 1 :=
    directCorners_length q.val.2.extend q.val.1
  rw [hlen] at he
  omega

theorem directWordCorners_exposedCount_le {K : ℕ} (q : DirectWords K) :
    exposedCount K (directWordCorners q) ≤ 8 * (K + 1) := by
  have h := directWordCorners_exposedCount_le_seven_mul q
  omega

theorem directWordCorners_lowerCount_of_code {K : ℕ} (q : DirectWords K) :
    lowerCount (directWordCorners q) =
      match q.turningCode with
      | .noLower _ => 0
      | .oneLower _ _ _ => 1 := by
  have hr := q.turningCode_realizes
  cases hc : q.turningCode with
  | noLower p =>
      rw [hc] at hr
      exact directCorners_lowerCount_eq_zero hr.1
  | oneLower p l r =>
      rw [hc] at hr
      obtain ⟨i, hi, ht, _⟩ := hr
      have hu := directCorners_lowerCount_le_one q.property.2
      have hd := directCorners_lowerCount_pos hi ht
      exact Nat.le_antisymm hu hd

/-- Exact balance after the endpoint steps have been read outwards. -/
theorem directWordCorners_sign_balance {K : ℕ} {q : DirectWords K} {a b : Bool}
    (hs : q.HasEndSigns a b) :
    upperCount (directWordCorners q) + (if b then 1 else 0) =
      lowerCount (directWordCorners q) + (if a then 0 else 1) := by
  have hL : 0 < q.val.1 := hs.1
  have hb := directCorners_balance q.property.1 hL
  have ha : directRise q.val.2.extend 0 = if a then 0 else 1 := by
    cases a with
    | false =>
        have ht : q.val.2.extend 1 = q.val.2.extend 0 + 1 := hs.2.1
        change (if q.val.2.extend 1 = q.val.2.extend 0 + 1 then (1 : ℕ) else 0) = 1
        exact if_pos ht
    | true =>
        have hn : ¬ q.val.2.extend 1 = q.val.2.extend 0 + 1 := by
          have ht : q.val.2.extend 0 = q.val.2.extend 1 + 1 := hs.2.1
          omega
        change (if q.val.2.extend 1 = q.val.2.extend 0 + 1 then (1 : ℕ) else 0) = 0
        exact if_neg hn
  have hz : directRise q.val.2.extend (q.val.1 - 1) = if b then 1 else 0 := by
    have hidx : q.val.1 - 1 + 1 = q.val.1 := by omega
    cases b with
    | false =>
        have hn : ¬ q.val.2.extend q.val.1 = q.val.2.extend (q.val.1 - 1) + 1 := by
          have ht : q.val.2.extend (q.val.1 - 1) = q.val.2.extend q.val.1 + 1 := hs.2.2
          omega
        change (if q.val.2.extend (q.val.1 - 1 + 1) =
          q.val.2.extend (q.val.1 - 1) + 1 then (1 : ℕ) else 0) = 0
        rw [hidx]
        exact if_neg hn
    | true =>
        have ht : q.val.2.extend q.val.1 = q.val.2.extend (q.val.1 - 1) + 1 := hs.2.2
        change (if q.val.2.extend (q.val.1 - 1 + 1) =
          q.val.2.extend (q.val.1 - 1) + 1 then (1 : ℕ) else 0) = 1
        rw [hidx]
        exact if_pos ht
  simpa only [directWordCorners, ha, hz] using hb

theorem directWordCorners_upperCount_noLower_false_false {K : ℕ}
    {q : DirectWords K} {p : Fin (K + 1)}
    (hs : q.HasEndSigns false false) (hc : q.turningCode = .noLower p) :
    upperCount (directWordCorners q) = 1 := by
  have hb := directWordCorners_sign_balance hs
  have hl := directWordCorners_lowerCount_of_code q
  simp only [hc] at hl
  simpa [hl] using hb

theorem directWordCorners_upperCount_oneLower {K : ℕ}
    {q : DirectWords K} {a b : Bool} {p l r : Fin (K + 1)}
    (hs : q.HasEndSigns a b) (hc : q.turningCode = .oneLower p l r) :
    upperCount (directWordCorners q) =
      (if a then 0 else 1) + (if b then 0 else 1) := by
  have hb := directWordCorners_sign_balance hs
  have hl := directWordCorners_lowerCount_of_code q
  simp only [hc] at hl
  cases a <;> cases b <;> simp_all

noncomputable section

/-- The actual product of the two-sided corner factors at criticality. -/
def directWordCriticalMass {K : ℕ} (q : DirectWords K) : ℝ :=
  pieceFactor K (rho K) (rho K) (tau K) (tau K) (directWordCorners q)

theorem directWordCriticalMass_eq_counts {K : ℕ} (q : DirectWords K) :
    directWordCriticalMass q =
      rho K ^ (2 * upperCount (directWordCorners q)) *
        tau K ^ (2 * exposedCount K (directWordCorners q)) := by
  unfold directWordCriticalMass
  rw [pieceFactor_eq_counts, ← pow_two, ← pow_two, ← pow_mul, ← pow_mul]

end

end GinibreProducts.Decorations
