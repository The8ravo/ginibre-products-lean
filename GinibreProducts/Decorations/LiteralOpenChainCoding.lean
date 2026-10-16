import GinibreProducts.Ribbon.OpenChainCornerLists
import GinibreProducts.Decorations.MixedEdgeWeights
import GinibreProducts.Decorations.TerminalColorIndex

/-!
# Actual open colour codes and literal edge data

The length stays positive on both branches.  The exterior branch keeps
the two actual end records and every strict middle upper/lower choice.
The right end is read outwards, so its full ordered list is reversed.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section
attribute [local instance] Classical.propDecidable

open Ribbon.ColorChain Ribbon.CornerFactors
open Ribbon.OpenChainBlocks Ribbon.OpenChainCornerLists

/-- The actual peak and terminal lower colour of one outward end. -/
structure LiteralEndColors (K : ℕ) (c : Fin (K + 1)) where
  lower : Fin K
  upper : Fin (K + 1)
  base_le : c.val ≤ upper.val
  lower_lt : lower.val < upper.val

@[ext] theorem LiteralEndColors.ext {K : ℕ} {c : Fin (K + 1)}
    {e f : LiteralEndColors K c} (hl : e.lower = f.lower) (hu : e.upper = f.upper) :
    e = f := by
  cases e
  cases f
  cases hl
  cases hu
  rfl

def literalMiddleLower {K n : ℕ} (i j : Fin K) (inside : Fin n → Fin K) :
    Fin (n + 2) → Fin K := Fin.cons i (Fin.snoc inside j)

/-- A middle chain has one more block than intermediate lower turns. -/
structure LiteralMiddleChain (K : ℕ) (i j : Fin K) where
  turns : ℕ
  inside : Fin turns → Fin K
  upper : (t : Fin (turns + 1)) → LiteralBlockUpper K
    (literalMiddleLower i j inside t.castSucc) (literalMiddleLower i j inside t.succ)

namespace LiteralMiddleChain
def lower {K : ℕ} {i j : Fin K} (d : LiteralMiddleChain K i j) :
    Fin (d.turns + 2) → Fin K := literalMiddleLower i j d.inside
@[simp] theorem first {K : ℕ} {i j : Fin K} (d : LiteralMiddleChain K i j) :
    d.lower 0 = i := by simp [lower, literalMiddleLower]
@[simp] theorem last {K : ℕ} {i j : Fin K} (d : LiteralMiddleChain K i j) :
    d.lower (Fin.last (d.turns + 1)) = j := by simp [lower, literalMiddleLower]

open Ribbon.OpenChainCornerLists

def corners {K : ℕ} {i j : Fin K} (d : LiteralMiddleChain K i j) : List Corner :=
  assemble d.turns
    (fun t => blockCorners (d.lower t.castSucc).val (d.upper t).val.val
      (d.lower t.succ).val)
    (fun t => ⟨(d.inside t).val, .lower⟩)

private theorem assemble_admissible {K : ℕ} :
    ∀ (n : ℕ) (pieces : Fin (n + 1) → List Corner) (cuts : Fin n → Corner),
      (∀ t c, c ∈ pieces t → Admissible K c) →
      (∀ t, Admissible K (cuts t)) →
      ∀ c, c ∈ assemble n pieces cuts → Admissible K c
  | 0, pieces, _, hp, _ => hp 0
  | n + 1, pieces, cuts, hp, hc => by
      intro c h
      simp only [assemble, List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | h
      · exact assemble_admissible n (fun t => pieces t.castSucc)
          (fun t => cuts t.castSucc) (fun t => hp t.castSucc)
          (fun t => hc t.castSucc) c h
      · subst c
        exact hc (Fin.last n)
      · exact hp (Fin.last (n + 1)) c h

theorem corners_admissible {K : ℕ} {i j : Fin K} (d : LiteralMiddleChain K i j) :
    ∀ c ∈ d.corners, Admissible K c := by
  apply assemble_admissible
  · intro t
    exact blockCorners_admissible (d.upper t).property.1 (d.upper t).property.2
      (Nat.le_of_lt_succ (d.upper t).val.isLt)
  · intro t
    exact (d.inside t).isLt

private theorem upperCount_assemble (n : ℕ) :
    ∀ (pieces : Fin (n + 1) → List Corner) (cuts : Fin n → Corner),
      upperCount (assemble n pieces cuts) =
        (∑ t, upperCount (pieces t)) + ∑ t, upperIndicator (cuts t) := by
  induction n with
  | zero => intro pieces cuts; simp [assemble]
  | succ n ih =>
      intro pieces cuts
      simp only [assemble, upperCount_append, upperCount_cons, upperCount_nil,
        ih, Fin.sum_univ_castSucc]
      omega

@[simp] theorem upperCount_corners {K : ℕ} {i j : Fin K}
    (d : LiteralMiddleChain K i j) : upperCount d.corners = d.turns + 1 := by
  simp [corners, upperCount_assemble, upperIndicator]
end LiteralMiddleChain

namespace LiteralOpenChainCoding

variable {K : ℕ}

def endPeak (c : Fin (K + 1)) : EndChainData K c.val → Fin (K + 1)
  | .inl _ => c
  | .inr p => ⟨K - p.1.val, by omega⟩

def endToColors (c : Fin (K + 1)) (e : EndChainData K c.val) :
    LiteralEndColors K c where
  lower := endChainTerminalFin (Nat.le_of_lt_succ c.isLt) e
  upper := endPeak c e
  base_le := by
    cases e with
    | inl i => exact le_rfl
    | inr p => exact (increasingEndData_upper_bounds p).1.le
  lower_lt := by
    cases e with
    | inl i => exact i.isLt
    | inr p => exact p.2.isLt

def endFromColors {c : Fin (K + 1)} (e : LiteralEndColors K c) : EndChainData K c.val :=
  if h : e.upper = c then
    .inl ⟨e.lower.val, by have hi := e.lower_lt; rw [h] at hi; exact hi⟩
  else
    .inr ⟨⟨K - e.upper.val, by
      have hc := c.isLt
      have hu := e.upper.isLt
      have hb := e.base_le
      have hn : e.upper.val ≠ c.val := fun he => h (Fin.ext he)
      omega⟩, ⟨e.lower.val, by
        change e.lower.val < K - (K - e.upper.val)
        have hu := e.upper.isLt
        have hi := e.lower_lt
        omega⟩⟩

theorem endToColors_endFromColors {c : Fin (K + 1)} (e : LiteralEndColors K c) :
    endToColors c (endFromColors e) = e := by
  apply LiteralEndColors.ext
  · unfold endFromColors
    split_ifs <;> rfl
  · unfold endFromColors
    split_ifs with h
    · exact h.symm
    · apply Fin.ext
      change K - (K - e.upper.val) = e.upper.val
      have hu := e.upper.isLt
      omega

theorem endFromColors_endToColors (c : Fin (K + 1)) (e : EndChainData K c.val) :
    endFromColors (endToColors c e) = e := by
  cases e with
  | inl i => simp only [endFromColors, endToColors, endPeak, dif_pos rfl]; rfl
  | inr p =>
      have hp := p.1.isLt
      have hc := c.isLt
      have hn : endPeak c (.inr p) ≠ c := by
        intro he
        have hv := congrArg Fin.val he
        change K - p.1.val = c.val at hv
        omega
      simp only [endFromColors, endToColors, hn, dif_neg]
      apply congrArg Sum.inr
      apply Sigma.ext
      · apply Fin.ext
        change K - (K - p.1.val) = p.1.val
        omega
      · apply (Fin.heq_ext_iff (by
          change K - (K - (K - p.1.val)) = K - p.1.val
          omega)).2
        rfl

def endColorsEquiv (c : Fin (K + 1)) : EndChainData K c.val ≃ LiteralEndColors K c where
  toFun := endToColors c
  invFun := endFromColors
  left_inv := endFromColors_endToColors c
  right_inv := endToColors_endFromColors

def endColorsDirection {c : Fin (K + 1)} (e : LiteralEndColors K c) : Bool :=
  decide (e.upper = c)

theorem endColorsDirection_toColors (c : Fin (K + 1)) (e : EndChainData K c.val) :
    endColorsDirection (endToColors c e) = endChainIsDecreasing e := by
  cases e with
  | inl i => simp [endColorsDirection, endToColors, endPeak, endChainIsDecreasing]
  | inr p =>
      have hp := p.1.isLt
      have hn : endPeak c (.inr p) ≠ c := by
        intro he
        have hv := congrArg Fin.val he
        change K - p.1.val = c.val at hv
        omega
      simp only [endColorsDirection, endToColors, hn, decide_false,
        endChainIsDecreasing]

theorem endFromColors_corners {c : Fin (K + 1)} (e : LiteralEndColors K c) :
    endChainCorners (endFromColors e) = endCorners c.val e.upper.val e.lower.val := by
  unfold endFromColors
  split_ifs with h
  · simp [endChainCorners, endCorners, h]
  · have hn : e.upper.val ≠ c.val := fun he => h (Fin.ext he)
    have hu : K - (K - e.upper.val) = e.upper.val := by
      have he := e.upper.isLt
      omega
    simp only [endChainCorners, endCorners, hu, if_neg (Ne.symm hn)]

/-- The endpoint condition uses the two original outward steps. -/
def EndpointSpec {L : ℕ} (w : Word K L) (x y : Fin (K + 1)) (a b : Bool) : Prop :=
  0 < L ∧ w 0 = x ∧ w (Fin.last L) = y ∧
    (if a then w.extend 0 = w.extend 1 + 1 else w.extend 1 = w.extend 0 + 1) ∧
    (if b then w.extend L = w.extend (L - 1) + 1
      else w.extend (L - 1) = w.extend L + 1)

abbrev EndpointUnitWords (K L : ℕ) (x y : Fin (K + 1)) (a b : Bool) :=
  {w : UnitWords K L // EndpointSpec w.val x y a b}

abbrev PositiveDirectCodes (K : ℕ) := Σ L : {L : ℕ // 0 < L}, DirectCode K L.val

def directCodeWord (D : PositiveDirectCodes K) : DirectWords K := by
  letI : NeZero D.1.val := ⟨Nat.ne_of_gt D.1.property⟩
  exact Ribbon.OpenChainCornerLists.directWord D.2

abbrev EndpointDirectCodes (K : ℕ) (x y : Fin (K + 1)) (a b : Bool) :=
  {D : PositiveDirectCodes K // EndpointSpec (directCodeWord D).val.2 x y a b}

def endpointDirectCodeToData {x y : Fin (K + 1)} {a b : Bool}
    (D : EndpointDirectCodes K x y a b) : DirectChainData K x y a b :=
  ⟨directCodeWord D.val, D.property.2.1, D.property.2.2.1,
    D.property.1, D.property.2.2.2⟩

private theorem blockList_eq_of_colors_eq {r L : ℕ} [NeZero L]
    {B C : BlockList K r L} (h : B.colors = C.colors) : B = C := by
  have hr : B.toRankedWord = C.toRankedWord := RankedWord.ext h
  have he := congrArg RankedWord.toBlockList hr
  simpa only [BlockList.toRankedWord_toBlockList] using he

private theorem directCode_eq_of_colors_eq {L : ℕ} [NeZero L]
    {D E : DirectCode K L} (h : D.2.colors = E.2.colors) : D = E := by
  rcases D with ⟨⟨r, hr⟩, B⟩
  rcases E with ⟨⟨s, hs⟩, C⟩
  have he := congrArg (fun w : Word K L => (lowerPositions w).card) h
  have hrs : r = s := by
    simpa only [BlockList.colors_lower_card] using he
  subst s
  have hBC : B = C := blockList_eq_of_colors_eq h
  cases hBC
  rfl

theorem directCodeWord_injective : Function.Injective (directCodeWord (K := K)) := by
  rintro ⟨⟨L, hL⟩, D⟩ ⟨⟨M, hM⟩, E⟩ h
  have hLM := congrArg (fun q : DirectWords K => q.val.1) h
  change L = M at hLM
  subst M
  letI : NeZero L := ⟨Nat.ne_of_gt hL⟩
  have hw := congrArg Subtype.val h
  change (⟨L, D.2.colors⟩ : Σ L, Word K L) = ⟨L, E.2.colors⟩ at hw
  have hc : D.2.colors = E.2.colors := eq_of_heq (Sigma.mk.inj hw).2
  have hDE : D = E := directCode_eq_of_colors_eq hc
  cases hDE
  rfl

def directDataRawCode {x y : Fin (K + 1)} {a b : Bool}
    (q : DirectChainData K x y a b) : PositiveDirectCodes K := by
  let L := q.val.val.1
  have hL : 0 < L := q.property.2.2.1
  letI : NeZero L := ⟨Nat.ne_of_gt hL⟩
  let r := (lowerPositions q.val.val.2).card
  have hr : r ≤ 1 := (atMostOneLowerTurn_iff_card q.val.val.2).mp q.val.property.2
  let W : RankedWord K r L := ⟨q.val.val.2, q.val.property.1, rfl⟩
  exact ⟨⟨L, hL⟩, ⟨⟨r, by omega⟩, W.toBlockList⟩⟩

theorem directDataRawCode_word {x y : Fin (K + 1)} {a b : Bool}
    (q : DirectChainData K x y a b) : directCodeWord (directDataRawCode q) = q.val := by
  letI : NeZero q.val.val.1 := ⟨Nat.ne_of_gt q.property.2.2.1⟩
  apply Subtype.ext
  change (⟨q.val.val.1,
    (⟨q.val.val.2, q.val.property.1, rfl⟩ :
      RankedWord K (lowerPositions q.val.val.2).card q.val.val.1).toBlockList.colors⟩ :
      Σ L, Word K L) = q.val.val
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    exact RankedWord.toBlockList_colors _

def directDataToEndpointCode {x y : Fin (K + 1)} {a b : Bool}
    (q : DirectChainData K x y a b) : EndpointDirectCodes K x y a b :=
  ⟨directDataRawCode q, by
    rw [directDataRawCode_word]
    exact ⟨q.property.2.2.1, q.property.1, q.property.2.1, q.property.2.2.2⟩⟩

theorem endpointDirectCodeToData_toCode {x y : Fin (K + 1)} {a b : Bool}
    (q : DirectChainData K x y a b) :
    endpointDirectCodeToData (directDataToEndpointCode q) = q := by
  apply Subtype.ext
  exact directDataRawCode_word q

/-- The direct code fibre is exactly the positive-length literal direct data. -/
def endpointDirectEquiv (x y : Fin (K + 1)) (a b : Bool) :
    EndpointDirectCodes K x y a b ≃ DirectChainData K x y a b where
  toFun := endpointDirectCodeToData
  invFun := directDataToEndpointCode
  right_inv := endpointDirectCodeToData_toCode
  left_inv D := by
    apply Subtype.ext
    apply directCodeWord_injective
    exact congrArg Subtype.val (endpointDirectCodeToData_toCode (endpointDirectCodeToData D))

@[simp] theorem blockList_colors_zero {r L : ℕ} [NeZero L] (B : BlockList K r L) :
    B.colors 0 = B.endpointColor 0 := by
  apply Fin.ext
  have h := B.colors_cut 0
  simpa only [B.partition.zero, Word.extend_zero] using h

@[simp] theorem blockList_colors_last {r L : ℕ} [NeZero L] (B : BlockList K r L) :
    B.colors (Fin.last L) = B.endpointColor (Fin.last (r + 1)) := by
  apply Fin.ext
  have h := B.colors_cut (Fin.last (r + 1))
  simpa only [B.partition.last, Word.extend_last] using h

/-- Both signs are outward: equality of the end peak and retained color
means that the adjacent original vertex is lower. -/
theorem blockList_endpointSpec_iff {r L : ℕ} [NeZero L] (B : BlockList K r L)
    (x y : Fin (K + 1)) (a b : Bool) :
    EndpointSpec B.colors x y a b ↔
      B.endpointColor 0 = x ∧ B.endpointColor (Fin.last (r + 1)) = y ∧
      decide (B.peakColor 0 = B.endpointColor 0) = a ∧
      decide (B.peakColor (Fin.last r) = B.endpointColor (Fin.last (r + 1))) = b := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  constructor
  · rintro ⟨_, hx, hy, ha, hb⟩
    refine ⟨by simpa only [blockList_colors_zero] using hx,
      by simpa only [blockList_colors_last] using hy, ?_, ?_⟩
    · cases a with
      | false =>
          rw [decide_eq_false_iff_not]
          intro h
          have hd := B.colors_initial_down_iff.mpr h
          simp only [Bool.false_eq_true, ↓reduceIte] at ha
          omega
      | true =>
          rw [decide_eq_true_eq]
          exact B.colors_initial_down_iff.mp ha
    · cases b with
      | false =>
          rw [decide_eq_false_iff_not]
          intro h
          have hu := B.colors_final_up_iff.mpr h
          simp only [Bool.false_eq_true, ↓reduceIte] at hb
          omega
      | true =>
          rw [decide_eq_true_eq]
          exact B.colors_final_up_iff.mp hb
  · rintro ⟨hx, hy, ha, hb⟩
    refine ⟨hL, by simpa only [blockList_colors_zero] using hx,
      by simpa only [blockList_colors_last] using hy, ?_, ?_⟩
    · cases a with
      | false =>
          have hn := (decide_eq_false_iff_not.mp ha)
          have hs := B.colors_unitSteps 0 hL
          have hd : ¬ B.colors.extend 0 = B.colors.extend 1 + 1 :=
            fun h => hn (B.colors_initial_down_iff.mp h)
          change B.colors.extend 1 = B.colors.extend 0 + 1
          simp only [Nat.zero_add] at hs
          rcases hs with hs | hs <;> omega
      | true => exact B.colors_initial_down_iff.mpr (of_decide_eq_true ha)
    · cases b with
      | false =>
          have hn := (decide_eq_false_iff_not.mp hb)
          have hs := B.colors_unitSteps (L - 1) (by omega)
          have hu : ¬ B.colors.extend L = B.colors.extend (L - 1) + 1 :=
            fun h => hn (B.colors_final_up_iff.mp h)
          have he : L - 1 + 1 = L := by omega
          rw [he] at hs
          change B.colors.extend (L - 1) = B.colors.extend L + 1
          rcases hs with hs | hs <;> omega
      | true => exact B.colors_final_up_iff.mpr (of_decide_eq_true hb)

abbrev DirectionalEndColors (K : ℕ) (c : Fin (K + 1)) (a : Bool) :=
  {e : LiteralEndColors K c // endColorsDirection e = a}

def directionalEndColorsEquiv (c : Fin (K + 1)) (a : Bool) :
    DirectionalEndData K c.val a ≃ DirectionalEndColors K c a where
  toFun e := ⟨endToColors c e.val, by rw [endColorsDirection_toColors]; exact e.property⟩
  invFun e := ⟨endFromColors e.val, by
    rw [← endColorsDirection_toColors c, endToColors_endFromColors]
    exact e.property⟩
  left_inv e := Subtype.ext (endFromColors_endToColors c e.val)
  right_inv e := Subtype.ext (endToColors_endFromColors e.val)

/-- A block-coded edge contains two independent actual outward ends and
all middle lower and upper choices. -/
abbrev ExteriorChainData (K : ℕ) (x y : Fin (K + 1)) (a b : Bool) :=
  Σ left : DirectionalEndData K x.val a,
    Σ right : DirectionalEndData K y.val b,
      LiteralMiddleChain K (endChainTerminalFin (Nat.le_of_lt_succ x.isLt) left.val)
        (endChainTerminalFin (Nat.le_of_lt_succ y.isLt) right.val)

abbrev ExteriorColorData (K : ℕ) (x y : Fin (K + 1)) (a b : Bool) :=
  Σ left : DirectionalEndColors K x a,
    Σ right : DirectionalEndColors K y b,
      LiteralMiddleChain K left.val.lower right.val.lower

def exteriorEndColorsEquiv (x y : Fin (K + 1)) (a b : Bool) :
    ExteriorChainData K x y a b ≃ ExteriorColorData K x y a b :=
  Equiv.sigmaCongr (directionalEndColorsEquiv x a) (fun _ =>
    Equiv.sigmaCongr (directionalEndColorsEquiv y b) (fun _ => Equiv.refl _))

private theorem cons_snoc_rebuild {β : Type*} {n : ℕ} (lower : Fin (n + 2) → β) :
    Fin.cons (lower 0) (Fin.snoc (fun t : Fin n => lower t.succ.castSucc)
      (lower (Fin.last (n + 1)))) = lower := by
  funext q
  refine Fin.cases ?_ (fun s => ?_) q
  · simp only [Fin.cons_zero]
  · refine Fin.lastCases ?_ (fun t => ?_) s
    · simp only [Fin.cons_snoc_eq_snoc_cons, Fin.succ_last,
        Fin.snoc_last]
    · simp only [Fin.cons_succ, Fin.snoc_castSucc,
        Fin.castSucc_succ]

private theorem middleLower_rebuild {n : ℕ} (lower : Fin (n + 2) → Fin K) :
    literalMiddleLower (lower 0) (lower (Fin.last (n + 1)))
      (fun t : Fin n => lower t.succ.castSucc) = lower :=
  cons_snoc_rebuild lower

private theorem cons_snoc_rebuild_of_ends {β : Type*} {n : ℕ}
    (f : Fin (n + 2) → β) (x y : β) (hx : f 0 = x)
    (hy : f (Fin.last (n + 1)) = y) :
    Fin.cons x (Fin.snoc (fun t : Fin n => f t.succ.castSucc) y) = f := by
  subst x
  subst y
  exact cons_snoc_rebuild f

def middleFromBlockList {n L : ℕ} [NeZero L] (B : BlockList K (n + 2) L) :
    LiteralMiddleChain K (B.lowerColor 0) (B.lowerColor (Fin.last (n + 1))) where
  turns := n
  inside t := B.lowerColor t.succ.castSucc
  upper t := ⟨B.peakColor t.succ.castSucc, by
    rw [middleLower_rebuild]
    exact max_lt_iff.mp (B.middle_peak_gt t)⟩

@[simp] theorem middleFromBlockList_lower {n L : ℕ} [NeZero L]
    (B : BlockList K (n + 2) L) : (middleFromBlockList B).lower = B.lowerColor :=
  middleLower_rebuild B.lowerColor

abbrev PositiveExteriorCodes (K : ℕ) :=
  Σ L : {L : ℕ // 0 < L}, ExteriorCode K L.val

def exteriorCodeWord (E : PositiveExteriorCodes K) : UnitWords K E.1.val := by
  letI : NeZero E.1.val := ⟨Nat.ne_of_gt E.1.property⟩
  exact ⟨E.2.2.colors, E.2.2.colors_unitSteps⟩

abbrev EndpointExteriorCodes (K : ℕ) (x y : Fin (K + 1)) (a b : Bool) :=
  {E : PositiveExteriorCodes K // EndpointSpec (exteriorCodeWord E).val x y a b}

def endpointExteriorToColors {x y : Fin (K + 1)} {a b : Bool}
    (E : EndpointExteriorCodes K x y a b) : ExteriorColorData K x y a b := by
  letI : NeZero E.val.1.val := ⟨Nat.ne_of_gt E.val.1.property⟩
  let B := E.val.2.2
  have hs := (blockList_endpointSpec_iff B x y a b).mp E.property
  let left : DirectionalEndColors K x a := ⟨{
    lower := B.lowerColor 0
    upper := B.peakColor 0
    base_le := by simpa only [Fin.castSucc_zero, hs.1] using B.peak_left 0
    lower_lt := B.peak_right_strict 0 (by simp)
  }, by simpa only [endColorsDirection, hs.1] using hs.2.2.1⟩
  let right : DirectionalEndColors K y b := ⟨{
    lower := B.lowerColor (Fin.last (E.val.2.1 + 1))
    upper := B.peakColor (Fin.last (E.val.2.1 + 2))
    base_le := by simpa only [Fin.succ_last, hs.2.1] using
      B.peak_right (Fin.last (E.val.2.1 + 2))
    lower_lt := B.peak_left_strict (Fin.last (E.val.2.1 + 2)) (by simp)
  }, by simpa only [endColorsDirection, hs.2.1] using hs.2.2.2⟩
  exact ⟨left, right, middleFromBlockList B⟩

namespace ExteriorColorData

variable {x y : Fin (K + 1)} {a b : Bool}

def endpointColors (D : ExteriorColorData K x y a b) :
    Fin (D.2.2.turns + 4) → Fin (K + 1) :=
  Fin.cons x (Fin.snoc (fun q => (D.2.2.lower q).castSucc) y)

def peakColors (D : ExteriorColorData K x y a b) :
    Fin (D.2.2.turns + 3) → Fin (K + 1) :=
  Fin.cons D.1.val.upper (Fin.snoc (fun q => (D.2.2.upper q).val) D.2.1.val.upper)

@[simp] theorem endpoint_zero (D : ExteriorColorData K x y a b) :
    D.endpointColors 0 = x := rfl

@[simp] theorem endpoint_inner (D : ExteriorColorData K x y a b)
    (q : Fin (D.2.2.turns + 2)) :
    D.endpointColors q.succ.castSucc = (D.2.2.lower q).castSucc := by
  simp only [endpointColors, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]

@[simp] theorem endpoint_last (D : ExteriorColorData K x y a b) :
    D.endpointColors (Fin.last (D.2.2.turns + 3)) = y := by
  simp only [endpointColors, Fin.cons_snoc_eq_snoc_cons, Fin.snoc_last]

@[simp] theorem peak_zero (D : ExteriorColorData K x y a b) :
    D.peakColors 0 = D.1.val.upper := rfl

@[simp] theorem peak_inner (D : ExteriorColorData K x y a b)
    (q : Fin (D.2.2.turns + 1)) :
    D.peakColors q.succ.castSucc = (D.2.2.upper q).val := by
  simp only [peakColors, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]

@[simp] theorem peak_last (D : ExteriorColorData K x y a b) :
    D.peakColors (Fin.last (D.2.2.turns + 2)) = D.2.1.val.upper := by
  simp only [peakColors, Fin.cons_snoc_eq_snoc_cons, Fin.snoc_last]

theorem peak_bounds (D : ExteriorColorData K x y a b)
    (t : Fin (D.2.2.turns + 3)) :
    (D.endpointColors t.castSucc).val ≤ (D.peakColors t).val ∧
    (D.endpointColors t.succ).val ≤ (D.peakColors t).val ∧
    (0 < t.val → (D.endpointColors t.castSucc).val < (D.peakColors t).val) ∧
    (t.val < D.2.2.turns + 2 →
      (D.endpointColors t.succ).val < (D.peakColors t).val) := by
  refine Fin.cases ?_ (fun q => ?_) t
  · rw [Fin.castSucc_zero, show (0 : Fin (D.2.2.turns + 3)).succ =
        (0 : Fin (D.2.2.turns + 2)).succ.castSucc from rfl,
      endpoint_zero, endpoint_inner, peak_zero, LiteralMiddleChain.first]
    exact ⟨D.1.val.base_le, D.1.val.lower_lt.le,
      (by simp), fun _ => D.1.val.lower_lt⟩
  · refine Fin.lastCases ?_ (fun s => ?_) q
    · rw [show (Fin.last (D.2.2.turns + 1)).succ =
          Fin.last (D.2.2.turns + 2) from rfl,
        show (Fin.last (D.2.2.turns + 2)).castSucc =
          (Fin.last (D.2.2.turns + 1)).succ.castSucc from rfl,
        show (Fin.last (D.2.2.turns + 2)).succ =
          Fin.last (D.2.2.turns + 3) from rfl,
        endpoint_inner D (Fin.last (D.2.2.turns + 1)), endpoint_last, peak_last,
        LiteralMiddleChain.last]
      exact ⟨D.2.1.val.lower_lt.le, D.2.1.val.base_le,
        fun _ => D.2.1.val.lower_lt, by simp⟩
    · rw [endpoint_inner D s.castSucc,
        show s.castSucc.succ.succ = s.succ.succ.castSucc from Fin.ext rfl,
        endpoint_inner D s.succ,
        show s.castSucc.succ = s.succ.castSucc from (Fin.castSucc_succ s).symm,
        peak_inner]
      exact ⟨(D.2.2.upper s).property.1.le, (D.2.2.upper s).property.2.le,
        fun _ => (D.2.2.upper s).property.1,
        fun _ => (D.2.2.upper s).property.2⟩

def edgeLength (D : ExteriorColorData K x y a b) : ℕ :=
  ∑ t : Fin (D.2.2.turns + 3),
    canonicalLength (D.endpointColors t.castSucc).val (D.endpointColors t.succ).val
      (D.peakColors t).val

theorem blockLength_pos (D : ExteriorColorData K x y a b)
    (t : Fin (D.2.2.turns + 3)) :
    0 < canonicalLength (D.endpointColors t.castSucc).val
      (D.endpointColors t.succ).val (D.peakColors t).val := by
  have h := D.peak_bounds t
  by_cases hz : t.val = 0
  · have hs := h.2.2.2 (by omega)
    unfold canonicalLength
    omega
  · have hs := h.2.2.1 (by omega)
    unfold canonicalLength
    omega

theorem edgeLength_pos (D : ExteriorColorData K x y a b) : 0 < D.edgeLength := by
  calc
    0 < canonicalLength (D.endpointColors (0 : Fin (D.2.2.turns + 3)).castSucc).val
        (D.endpointColors (0 : Fin (D.2.2.turns + 3)).succ).val (D.peakColors 0).val :=
      D.blockLength_pos 0
    _ ≤ D.edgeLength := by
      unfold edgeLength
      exact Finset.single_le_sum
        (f := fun t : Fin (D.2.2.turns + 3) =>
          canonicalLength (D.endpointColors t.castSucc).val
            (D.endpointColors t.succ).val (D.peakColors t).val)
        (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (0 : Fin (D.2.2.turns + 3)))

def blockList (D : ExteriorColorData K x y a b) :
    BlockList K (D.2.2.turns + 2) D.edgeLength where
  endpointColor := D.endpointColors
  peakColor := D.peakColors
  peak_left t := (D.peak_bounds t).1
  peak_right t := (D.peak_bounds t).2.1
  peak_left_strict t := (D.peak_bounds t).2.2.1
  peak_right_strict t := (D.peak_bounds t).2.2.2
  length_pos := D.blockLength_pos
  length_sum := rfl

def toEndpointCode (D : ExteriorColorData K x y a b) :
    EndpointExteriorCodes K x y a b := by
  letI : NeZero D.edgeLength := ⟨Nat.ne_of_gt D.edgeLength_pos⟩
  refine ⟨⟨⟨D.edgeLength, D.edgeLength_pos⟩, D.2.2.turns, D.blockList⟩, ?_⟩
  apply (blockList_endpointSpec_iff D.blockList x y a b).mpr
  refine ⟨D.endpoint_zero, D.endpoint_last, ?_, ?_⟩
  · change decide (D.peakColors 0 = D.endpointColors 0) = a
    rw [peak_zero, endpoint_zero]
    exact D.1.property
  · change decide (D.peakColors (Fin.last (D.2.2.turns + 2)) =
      D.endpointColors (Fin.last (D.2.2.turns + 3))) = b
    rw [peak_last, endpoint_last]
    exact D.2.1.property

end ExteriorColorData

theorem ExteriorColorData.ext {x y : Fin (K + 1)} {a b : Bool}
    {D E : ExteriorColorData K x y a b}
    (hl : D.1 = E.1) (hr : D.2.1 = E.2.1)
    (hn : D.2.2.turns = E.2.2.turns) (hi : D.2.2.inside ≍ E.2.2.inside)
    (hu : ∀ t s, t.val = s.val → (D.2.2.upper t).val = (E.2.2.upper s).val) :
    D = E := by
  rcases D with ⟨left, right, ⟨n, inside, upper⟩⟩
  rcases E with ⟨left', right', ⟨n', inside', upper'⟩⟩
  dsimp at hl hr hn hi hu
  cases hl
  cases hr
  cases hn
  have he : inside = inside' := eq_of_heq hi
  cases he
  have he : upper = upper' := by
    funext t
    exact Subtype.ext (hu t t rfl)
  cases he
  rfl

private theorem positiveExteriorCodes_ext {E F : PositiveExteriorCodes K}
    (hn : E.2.1 = F.2.1) (he : E.2.2.endpointColor ≍ F.2.2.endpointColor)
    (hp : E.2.2.peakColor ≍ F.2.2.peakColor) : E = F := by
  rcases E with ⟨⟨L, hL⟩, n, B⟩
  rcases F with ⟨⟨M, hM⟩, m, C⟩
  change n = m at hn
  subst m
  have hend : B.endpointColor = C.endpointColor := eq_of_heq he
  have hpeak : B.peakColor = C.peakColor := eq_of_heq hp
  have hLM : L = M := by
    calc
      L = ∑ t, canonicalLength (B.endpointColor t.castSucc).val
          (B.endpointColor t.succ).val (B.peakColor t).val := B.length_sum.symm
      _ = ∑ t, canonicalLength (C.endpointColor t.castSucc).val
          (C.endpointColor t.succ).val (C.peakColor t).val := by rw [hend, hpeak]
      _ = M := C.length_sum
  subst M
  letI : NeZero L := ⟨Nat.ne_of_gt hL⟩
  have hBC : B = C := BlockList.ext hend hpeak
  cases hBC
  rfl

theorem endpointExteriorToColors_endpointColors {x y : Fin (K + 1)} {a b : Bool}
    (E : EndpointExteriorCodes K x y a b) :
    (endpointExteriorToColors E).endpointColors = E.val.2.2.endpointColor := by
  letI : NeZero E.val.1.val := ⟨Nat.ne_of_gt E.val.1.property⟩
  let B := E.val.2.2
  have hs := (blockList_endpointSpec_iff B x y a b).mp E.property
  change Fin.cons x (Fin.snoc
    (fun q => ((middleFromBlockList B).lower q).castSucc) y) = B.endpointColor
  rw [middleFromBlockList_lower]
  have hf : (fun q => (B.lowerColor q).castSucc) =
      (fun q => B.endpointColor q.succ.castSucc) := by
    funext q
    apply Fin.ext
    rfl
  erw [hf]
  exact cons_snoc_rebuild_of_ends B.endpointColor x y hs.1 hs.2.1

theorem endpointExteriorToColors_peakColors {x y : Fin (K + 1)} {a b : Bool}
    (E : EndpointExteriorCodes K x y a b) :
    (endpointExteriorToColors E).peakColors = E.val.2.2.peakColor := by
  letI : NeZero E.val.1.val := ⟨Nat.ne_of_gt E.val.1.property⟩
  let B := E.val.2.2
  change Fin.cons (B.peakColor 0)
    (Fin.snoc (fun t => B.peakColor t.succ.castSucc)
      (B.peakColor (Fin.last (E.val.2.1 + 2)))) = B.peakColor
  exact cons_snoc_rebuild B.peakColor

theorem exteriorColorCode_toColors {x y : Fin (K + 1)} {a b : Bool}
    (D : ExteriorColorData K x y a b) :
    endpointExteriorToColors D.toEndpointCode = D := by
  apply ExteriorColorData.ext
  · apply Subtype.ext
    apply LiteralEndColors.ext
    · apply Fin.ext
      change (D.endpointColors (0 : Fin (D.2.2.turns + 2)).succ.castSucc).val = _
      rw [ExteriorColorData.endpoint_inner, LiteralMiddleChain.first]
      rfl
    · rfl
  · apply Subtype.ext
    apply LiteralEndColors.ext
    · apply Fin.ext
      change (D.endpointColors (Fin.last (D.2.2.turns + 1)).succ.castSucc).val = _
      rw [ExteriorColorData.endpoint_inner, LiteralMiddleChain.last]
      rfl
    · exact D.peak_last
  · rfl
  · change (fun t : Fin D.2.2.turns => D.blockList.lowerColor t.succ.castSucc) ≍
      D.2.2.inside
    apply heq_of_eq
    funext t
    apply Fin.ext
    change (D.endpointColors t.succ.castSucc.succ.castSucc).val = _
    rw [ExteriorColorData.endpoint_inner]
    simp only [LiteralMiddleChain.lower, literalMiddleLower,
      Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]
    rfl
  · intro t s hts
    have h : t = s := Fin.ext hts
    subst s
    exact D.peak_inner t

theorem exteriorColors_toEndpointCode {x y : Fin (K + 1)} {a b : Bool}
    (E : EndpointExteriorCodes K x y a b) :
    (endpointExteriorToColors E).toEndpointCode = E := by
  apply Subtype.ext
  refine positiveExteriorCodes_ext
    (E := (endpointExteriorToColors E).toEndpointCode.val) (F := E.val) ?_ ?_ ?_
  · rfl
  · exact heq_of_eq (endpointExteriorToColors_endpointColors E)
  · exact heq_of_eq (endpointExteriorToColors_peakColors E)

def endpointExteriorColorsEquiv (x y : Fin (K + 1)) (a b : Bool) :
    EndpointExteriorCodes K x y a b ≃ ExteriorColorData K x y a b where
  toFun := endpointExteriorToColors
  invFun := ExteriorColorData.toEndpointCode
  left_inv := exteriorColors_toEndpointCode
  right_inv := exteriorColorCode_toColors

/-- The exterior fibre contains the two genuine directional end records;
its middle has `n+1` blocks and `n` intermediate lower occurrences. -/
def endpointExteriorEquiv (x y : Fin (K + 1)) (a b : Bool) :
    EndpointExteriorCodes K x y a b ≃ ExteriorChainData K x y a b :=
  (endpointExteriorColorsEquiv x y a b).trans (exteriorEndColorsEquiv x y a b).symm

def positiveWordCodesEquiv (K : ℕ) :
    (Σ L : {L : ℕ // 0 < L}, UnitWords K L.val) ≃
      PositiveDirectCodes K ⊕ PositiveExteriorCodes K :=
  (positiveUnitWordsEquivDirectOrExterior K).trans
    (Equiv.sigmaSumDistrib (fun L : {L : ℕ // 0 < L} => DirectCode K L.val)
      (fun L : {L : ℕ // 0 < L} => ExteriorCode K L.val))

abbrev PositiveEndpointUnitWords (K : ℕ) (x y : Fin (K + 1)) (a b : Bool) :=
  {q : (Σ L : {L : ℕ // 0 < L}, UnitWords K L.val) // EndpointSpec q.2.val x y a b}

def endpointWordsCodesEquiv (x y : Fin (K + 1)) (a b : Bool) :
    PositiveEndpointUnitWords K x y a b ≃
      EndpointDirectCodes K x y a b ⊕ EndpointExteriorCodes K x y a b := by
  let P : PositiveDirectCodes K ⊕ PositiveExteriorCodes K → Prop :=
    Sum.elim (fun D => EndpointSpec (directCodeWord D).val.2 x y a b)
      (fun E => EndpointSpec (exteriorCodeWord E).val x y a b)
  have hp : ∀ q : (Σ L : {L : ℕ // 0 < L}, UnitWords K L.val),
      EndpointSpec q.2.val x y a b ↔ P (positiveWordCodesEquiv K q) := by
    rintro ⟨L, w⟩
    letI : NeZero L.val := ⟨Nat.ne_of_gt L.property⟩
    change EndpointSpec w.val x y a b ↔ P
      (Equiv.sigmaSumDistrib (fun L : {L : ℕ // 0 < L} => DirectCode K L.val)
        (fun L : {L : ℕ // 0 < L} => ExteriorCode K L.val)
        ⟨L, unitWordsEquivDirectOrExterior K L.val w⟩)
    cases hc : unitWordsEquivDirectOrExterior K L.val w with
    | inl D =>
        change EndpointSpec w.val x y a b ↔ EndpointSpec D.2.colors x y a b
        have hw := congrArg Subtype.val
          ((unitWordsEquivDirectOrExterior K L.val).symm_apply_apply w)
        rw [hc] at hw
        change D.2.colors = w.val at hw
        exact Iff.of_eq (congrArg (fun z => EndpointSpec z x y a b) hw.symm)
    | inr E =>
        change EndpointSpec w.val x y a b ↔ EndpointSpec E.2.colors x y a b
        have hw := congrArg Subtype.val
          ((unitWordsEquivDirectOrExterior K L.val).symm_apply_apply w)
        rw [hc] at hw
        change E.2.colors = w.val at hw
        exact Iff.of_eq (congrArg (fun z => EndpointSpec z x y a b) hw.symm)
  exact ((positiveWordCodesEquiv K).subtypeEquiv hp).trans (Equiv.subtypeSum (p := P))

/-- The original positive word fibre, with both outward signs fixed, splits
into actual direct words and actual pairs of ends with a literal middle. -/
def endpointWordsDataEquiv (x y : Fin (K + 1)) (a b : Bool) :
    PositiveEndpointUnitWords K x y a b ≃
      DirectChainData K x y a b ⊕ ExteriorChainData K x y a b :=
  (endpointWordsCodesEquiv x y a b).trans
    (Equiv.sumCongr (endpointDirectEquiv x y a b) (endpointExteriorEquiv x y a b))

theorem actualCorners_endpointDirect {x y : Fin (K + 1)} {a b : Bool}
    (D : EndpointDirectCodes K x y a b) :
    actualCorners (directCodeWord D.val).val.2 =
      directWordCorners (endpointDirectEquiv x y a b D).val :=
  actualCorners_eq_directCorners _

@[simp] theorem middleFromBlockList_corners {n L : ℕ} [NeZero L]
    (B : BlockList K (n + 2) L) : (middleFromBlockList B).corners = middleCorners B := by
  unfold LiteralMiddleChain.corners middleCorners
  rw [middleFromBlockList_lower]
  rfl

def exteriorColorCorners {x y : Fin (K + 1)} {a b : Bool}
    (D : ExteriorColorData K x y a b) : List Corner :=
  endCorners x.val D.1.val.upper.val D.1.val.lower.val ++ D.2.2.corners ++
    (endCorners y.val D.2.1.val.upper.val D.2.1.val.lower.val).reverse

def exteriorChainCorners {x y : Fin (K + 1)} {a b : Bool}
    (D : ExteriorChainData K x y a b) : List Corner :=
  endChainCorners D.1.val ++ D.2.2.corners ++ (endChainCorners D.2.1.val).reverse

theorem endToColors_corners (c : Fin (K + 1)) (e : EndChainData K c.val) :
    endChainCorners e =
      endCorners c.val (endToColors c e).upper.val (endToColors c e).lower.val := by
  have h := endFromColors_corners (endToColors c e)
  rw [endFromColors_endToColors] at h
  exact h

theorem exteriorEndColorsEquiv_corners {x y : Fin (K + 1)} {a b : Bool}
    (D : ExteriorChainData K x y a b) :
    exteriorColorCorners (exteriorEndColorsEquiv x y a b D) = exteriorChainCorners D := by
  change endCorners x.val (endToColors x D.1.val).upper.val
      (endToColors x D.1.val).lower.val ++ D.2.2.corners ++
      (endCorners y.val (endToColors y D.2.1.val).upper.val
        (endToColors y D.2.1.val).lower.val).reverse = _
  rw [← endToColors_corners, ← endToColors_corners]
  rfl

theorem actualCorners_endpointExteriorColors {x y : Fin (K + 1)} {a b : Bool}
    (E : EndpointExteriorCodes K x y a b) :
    actualCorners (exteriorCodeWord E.val).val = exteriorColorCorners (endpointExteriorToColors E) := by
  letI : NeZero E.val.1.val := ⟨Nat.ne_of_gt E.val.1.property⟩
  let B := E.val.2.2
  have hs := (blockList_endpointSpec_iff B x y a b).mp E.property
  have hc := actualCorners_exterior B
  change actualCorners B.colors =
    endCorners x.val (B.peakColor 0).val (B.lowerColor 0).val ++
      (middleFromBlockList B).corners ++
      (endCorners y.val (B.peakColor (Fin.last (E.val.2.1 + 2))).val
        (B.lowerColor (Fin.last (E.val.2.1 + 1))).val).reverse
  simpa only [firstEndCorners, lastEndCorners, hs.1, hs.2.1,
    middleFromBlockList_corners] using hc

/-- The complete right end is reversed, including its terminal lower
occurrence.  Both retained endpoints stay excluded from this list. -/
theorem actualCorners_endpointExterior {x y : Fin (K + 1)} {a b : Bool}
    (E : EndpointExteriorCodes K x y a b) :
    actualCorners (exteriorCodeWord E.val).val =
      exteriorChainCorners (endpointExteriorEquiv x y a b E) := by
  rw [actualCorners_endpointExteriorColors]
  have h := exteriorEndColorsEquiv_corners
    ((exteriorEndColorsEquiv x y a b).symm (endpointExteriorToColors E))
  rw [Equiv.apply_symm_apply] at h
  exact h

end LiteralOpenChainCoding
end
end GinibreProducts.Decorations
