import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finite.Defs
import Lean.Elab.Tactic.Omega

/-! Finite colour chains between successive lower turns.  A unit chain takes
steps of size one in the integer interval `0,...,K`.  The absence of an internal
lower turn forces one increasing run followed by one decreasing run.  In
particular it has at most `2*K` edges.  Allowing one lower turn gives at most
`4*K` edges.  These statements concern the actual local turn condition. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.ColorChain

/-- Unit steps along the first `L` edges of a natural-valued sequence. -/
def UnitSteps (c : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ i, i < L → c (i + 1) = c i + 1 ∨ c i = c (i + 1) + 1

/-- Both neighbours of the middle colour are one larger. -/
def LowerTurn (c : ℕ → ℕ) (i : ℕ) : Prop :=
  c i = c (i + 1) + 1 ∧ c (i + 2) = c (i + 1) + 1

/-- No internal local minimum in the first `L` edges. -/
def ValleyFree (c : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ i, i + 2 ≤ L → ¬ LowerTurn c i

/-- At most one internal local minimum in the first `L` edges. -/
def AtMostOneLowerTurn (c : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ i j, i + 2 ≤ L → j + 2 ≤ L → LowerTurn c i → LowerTurn c j → i = j

/-- Colours stay in the finite interval `0,...,K`. -/
def BoundedColors (c : ℕ → ℕ) (K L : ℕ) : Prop :=
  ∀ i, i ≤ L → c i ≤ K

theorem UnitSteps.prefix {c : ℕ → ℕ} {a b : ℕ}
    (h : UnitSteps c b) (hab : a ≤ b) : UnitSteps c a := by
  intro i hi
  exact h i (by omega)

theorem ValleyFree.prefix {c : ℕ → ℕ} {a b : ℕ}
    (h : ValleyFree c b) (hab : a ≤ b) : ValleyFree c a := by
  intro i hi
  exact h i (by omega)

theorem BoundedColors.prefix {c : ℕ → ℕ} {K a b : ℕ}
    (h : BoundedColors c K b) (hab : a ≤ b) : BoundedColors c K a := by
  intro i hi
  exact h i (by omega)

theorem UnitSteps.segment {c : ℕ → ℕ} {L a b : ℕ}
    (h : UnitSteps c L) (hab : a + b ≤ L) :
    UnitSteps (fun i => c (a + i)) b := by
  intro i hi
  simpa only [Nat.add_assoc] using h (a + i) (by omega)

theorem BoundedColors.segment {c : ℕ → ℕ} {K L a b : ℕ}
    (h : BoundedColors c K L) (hab : a + b ≤ L) :
    BoundedColors (fun i => c (a + i)) K b := by
  intro i hi
  exact h (a + i) (by omega)

/-- Every chain without lower turns has exactly one upper peak.  The first
formula describes its increasing run, and the second its decreasing run. -/
theorem exists_peak {c : ℕ → ℕ} {L : ℕ}
    (hstep : UnitSteps c L) (hfree : ValleyFree c L) :
    ∃ p, p ≤ L ∧
      (∀ i, i ≤ p → c i = c 0 + i) ∧
      (∀ i, p ≤ i → i ≤ L → c i + (i - p) = c p) := by
  induction L with
  | zero => exact ⟨0, le_rfl, by simp, by simp⟩
  | succ L ih =>
      obtain ⟨p, hp, hup, hdown⟩ :=
        ih (hstep.prefix (by omega)) (hfree.prefix (by omega))
      rcases hstep L (by omega) with hlast | hlast
      · have hpL : p = L := by
          by_contra hpL
          have hprev := hdown (L - 1) (by omega) (by omega)
          have hend := hdown L hp le_rfl
          apply hfree (L - 1) (by omega)
          rw [LowerTurn, show L - 1 + 1 = L by omega, show L - 1 + 2 = L + 1 by omega]
          exact ⟨by omega, hlast⟩
        refine ⟨L + 1, le_rfl, ?_, ?_⟩
        · intro i hi
          by_cases hiL : i ≤ L
          · exact hup i (by omega)
          · have hiEq : i = L + 1 := by omega
            have hend := hup L (by omega)
            rw [hiEq]
            omega
        · intro i hi hi'
          simp [show i = L + 1 by omega]
      · refine ⟨p, by omega, hup, ?_⟩
        intro i hpi hi
        by_cases hiL : i ≤ L
        · exact hdown i hpi hiL
        · have hiEq : i = L + 1 := by omega
          have hend := hdown L hp le_rfl
          rw [hiEq]
          omega

/-- The upper peak is attained only once. -/
theorem exists_unique_maximum {c : ℕ → ℕ} {L : ℕ}
    (hstep : UnitSteps c L) (hfree : ValleyFree c L) :
    ∃ p, p ≤ L ∧ ∀ i, i ≤ L → (c i ≤ c p ∧ (c i = c p ↔ i = p)) := by
  obtain ⟨p, hp, hup, hdown⟩ := exists_peak hstep hfree
  refine ⟨p, hp, ?_⟩
  intro i hi
  by_cases hip : i ≤ p
  · have hiEq := hup i hip
    have hpEq := hup p le_rfl
    omega
  · have hiEq := hdown i (by omega) hi
    omega

/-- The two endpoint colours and the length determine twice the peak colour. -/
theorem exists_peak_length_identity {c : ℕ → ℕ} {L : ℕ}
    (hstep : UnitSteps c L) (hfree : ValleyFree c L) :
    ∃ p, p ≤ L ∧ L + c 0 + c L = 2 * c p := by
  obtain ⟨p, hp, hup, hdown⟩ := exists_peak hstep hfree
  have hstart := hup p le_rfl
  have hend := hdown L hp le_rfl
  exact ⟨p, hp, by omega⟩

/-- A chain between two lower turns has at most `2*K` edges. -/
theorem length_le_two_mul {c : ℕ → ℕ} {K L : ℕ}
    (hstep : UnitSteps c L) (hbound : BoundedColors c K L)
    (hfree : ValleyFree c L) : L ≤ 2 * K := by
  obtain ⟨p, hp, hlen⟩ := exists_peak_length_identity hstep hfree
  have hpeak := hbound p hp
  omega

/-- A colour is the attained maximum of the finite chain. -/
def HasPeakColor (c : ℕ → ℕ) (L m : ℕ) : Prop :=
  (∃ p, p ≤ L ∧ c p = m) ∧ ∀ i, i ≤ L → c i ≤ m

theorem exists_peak_color {c : ℕ → ℕ} {L : ℕ}
    (hstep : UnitSteps c L) (hfree : ValleyFree c L) :
    ∃ m, HasPeakColor c L m := by
  obtain ⟨p, hp, hmax⟩ := exists_unique_maximum hstep hfree
  exact ⟨c p, ⟨p, hp, rfl⟩, fun i hi => (hmax i hi).1⟩

private theorem attained_peak_eq {c : ℕ → ℕ} {L m p : ℕ} (hp : p ≤ L)
    (hup : ∀ i, i ≤ p → c i = c 0 + i)
    (hdown : ∀ i, p ≤ i → i ≤ L → c i + (i - p) = c p)
    (hpeak : HasPeakColor c L m) : c p = m := by
  obtain ⟨⟨q, hq, hqm⟩, hbound⟩ := hpeak
  have hple := hbound p hp
  by_cases hqp : q ≤ p
  · have hqEq := hup q hqp
    have hpEq := hup p le_rfl
    omega
  · have hqEq := hdown q (by omega) hq
    omega

/-- With its upper colour specified, the chain has a literal canonical shape.
Its increasing run ends at index `m-c 0`; the remaining colours decrease. -/
theorem color_eq_canonical {c : ℕ → ℕ} {L m i : ℕ}
    (hstep : UnitSteps c L) (hfree : ValleyFree c L)
    (hpeak : HasPeakColor c L m) (hi : i ≤ L) :
    c i = if i ≤ m - c 0 then c 0 + i else 2 * m - c 0 - i := by
  obtain ⟨p, hp, hup, hdown⟩ := exists_peak hstep hfree
  have hpm := attained_peak_eq hp hup hdown hpeak
  have hpEq := hup p le_rfl
  have hpIndex : p = m - c 0 := by omega
  by_cases hip : i ≤ m - c 0
  · rw [if_pos hip]
    exact hup i (by omega)
  · rw [if_neg hip]
    have hiEq := hdown i (by omega) hi
    omega

/-- The length is fixed by the two endpoint colours and the upper colour. -/
theorem length_identity_of_peak_color {c : ℕ → ℕ} {L m : ℕ}
    (hstep : UnitSteps c L) (hfree : ValleyFree c L)
    (hpeak : HasPeakColor c L m) : L + c 0 + c L = 2 * m := by
  obtain ⟨p, hp, hup, hdown⟩ := exists_peak hstep hfree
  have hpm := attained_peak_eq hp hup hdown hpeak
  have hstart := hup p le_rfl
  have hend := hdown L hp le_rfl
  omega

/-- Endpoints and the upper colour determine the entire finite chain,
including its edge length.  Values after the final endpoint are irrelevant. -/
theorem ext_of_endpoints_peak {c d : ℕ → ℕ} {L M m : ℕ}
    (hcstep : UnitSteps c L) (hcfree : ValleyFree c L)
    (hdstep : UnitSteps d M) (hdfree : ValleyFree d M)
    (hcpeak : HasPeakColor c L m) (hdpeak : HasPeakColor d M m)
    (hstart : c 0 = d 0) (hend : c L = d M) :
    L = M ∧ ∀ i, i ≤ L → c i = d i := by
  have hcLen := length_identity_of_peak_color hcstep hcfree hcpeak
  have hdLen := length_identity_of_peak_color hdstep hdfree hdpeak
  have hLM : L = M := by omega
  refine ⟨hLM, ?_⟩
  intro i hi
  rw [color_eq_canonical hcstep hcfree hcpeak hi,
    color_eq_canonical hdstep hdfree hdpeak (by omega), hstart]

/-- Split a chain with one specified lower turn into two valley-free chains. -/
theorem split_at_only_lower_turn {c : ℕ → ℕ} {L i : ℕ}
    (hone : AtMostOneLowerTurn c L) (hi : i + 2 ≤ L)
    (hturn : LowerTurn c i) :
    ValleyFree c (i + 1) ∧
      ValleyFree (fun j => c (i + 1 + j)) (L - (i + 1)) := by
  constructor
  · intro j hj hturn'
    have hji := hone j i (by omega) hi hturn' hturn
    omega
  · intro j hj hturn'
    have hturn'' : LowerTurn c (i + 1 + j) := by
      simpa only [LowerTurn, Nat.add_assoc] using hturn'
    have hji := hone (i + 1 + j) i (by omega) hi hturn'' hturn
    omega

/-- A direct chain with at most one lower turn has at most `4*K` edges. -/
theorem length_le_four_mul {c : ℕ → ℕ} {K L : ℕ}
    (hstep : UnitSteps c L) (hbound : BoundedColors c K L)
    (hone : AtMostOneLowerTurn c L) : L ≤ 4 * K := by
  classical
  by_cases hturn : ∃ i, i + 2 ≤ L ∧ LowerTurn c i
  · obtain ⟨i, hi, hturn⟩ := hturn
    obtain ⟨hleft, hright⟩ := split_at_only_lower_turn hone hi hturn
    have hleftBound := length_le_two_mul
      (hstep.prefix (by omega)) (hbound.prefix (by omega)) hleft
    have hrightBound := length_le_two_mul
      (hstep.segment (a := i + 1) (b := L - (i + 1)) (by omega))
      (hbound.segment (a := i + 1) (b := L - (i + 1)) (by omega)) hright
    omega
  · have hfree : ValleyFree c L := by
      intro i hi hti
      exact hturn ⟨i, hi, hti⟩
    have h := length_le_two_mul hstep hbound hfree
    omega

/-- The actual finite word of colours, including its two endpoints. -/
abbrev Word (K L : ℕ) := Fin (L + 1) → Fin (K + 1)

/-- Extend a finite word constantly after its final endpoint.  Only values at
indices at most `L` occur in the chain conditions. -/
def Word.extend {K L : ℕ} (w : Word K L) (i : ℕ) : ℕ :=
  (w ⟨min i L, by omega⟩).val

@[simp] theorem Word.extend_fin {K L : ℕ} (w : Word K L)
    (i : Fin (L + 1)) : w.extend i.val = (w i).val := by
  have hi : i.val ≤ L := Nat.le_of_lt_succ i.isLt
  simp only [Word.extend, Nat.min_eq_left hi]

@[simp] theorem Word.extend_zero {K L : ℕ} (w : Word K L) :
    w.extend 0 = (w 0).val := by
  simpa using w.extend_fin (0 : Fin (L + 1))

@[simp] theorem Word.extend_last {K L : ℕ} (w : Word K L) :
    w.extend L = (w (Fin.last L)).val := by
  simpa using w.extend_fin (Fin.last L)

theorem Word.extend_bounded {K L : ℕ} (w : Word K L) :
    BoundedColors w.extend K L := by
  intro i _
  have h := (w ⟨min i L, by omega⟩).isLt
  exact Nat.le_of_lt_succ h

theorem Word.length_le_two_mul {K L : ℕ} (w : Word K L)
    (hstep : UnitSteps w.extend L) (hfree : ValleyFree w.extend L) :
    L ≤ 2 * K :=
  GinibreProducts.Ribbon.ColorChain.length_le_two_mul hstep w.extend_bounded hfree

theorem Word.length_le_four_mul {K L : ℕ} (w : Word K L)
    (hstep : UnitSteps w.extend L) (hone : AtMostOneLowerTurn w.extend L) :
    L ≤ 4 * K :=
  GinibreProducts.Ribbon.ColorChain.length_le_four_mul hstep w.extend_bounded hone

/-- All words with a fixed upper bound on their edge lengths. -/
def BoundedWords (K B : ℕ) := {q : Σ L : ℕ, Word K L // q.1 ≤ B}

private def boundedWordsCode {K B : ℕ} (q : BoundedWords K B) :
    Fin (B + 1) × (Fin (B + 1) → Fin (K + 1)) :=
  (⟨q.val.1, by have h := q.property; omega⟩,
    fun i => q.val.2 ⟨min i.val q.val.1, by omega⟩)

private theorem boundedWordsCode_injective {K B : ℕ} :
    Function.Injective (boundedWordsCode (K := K) (B := B)) := by
  rintro ⟨⟨m, u⟩, hm⟩ ⟨⟨n, v⟩, hn⟩ h
  have hmn : m = n := congrArg (fun z => z.1.val) h
  subst n
  apply Subtype.ext
  apply congrArg (Sigma.mk m)
  funext i
  have hi : i.val ≤ m := by have hit := i.isLt; omega
  have hm' : m ≤ B := hm
  have hiB : i.val < B + 1 := by omega
  have hh := congrFun (congrArg Prod.snd h) ⟨i.val, hiB⟩
  simpa only [boundedWordsCode, Nat.min_eq_left hi] using hh

instance boundedWords_finite (K B : ℕ) : Finite (BoundedWords K B) :=
  Finite.of_injective boundedWordsCode boundedWordsCode_injective

/-- All finite unit chains with no lower turn; the length is not bounded in
this definition.  Its finiteness follows from the proved length bound. -/
def ValleyFreeWords (K : ℕ) :=
  {q : Σ L : ℕ, Word K L // UnitSteps q.2.extend q.1 ∧ ValleyFree q.2.extend q.1}

/-- The unique upper colour selected from its existence theorem. -/
noncomputable def ValleyFreeWords.peakColor {K : ℕ} (q : ValleyFreeWords K) : ℕ :=
  Classical.choose (exists_peak_color q.property.1 q.property.2)

theorem ValleyFreeWords.has_peakColor {K : ℕ} (q : ValleyFreeWords K) :
    HasPeakColor q.val.2.extend q.val.1 q.peakColor :=
  Classical.choose_spec (exists_peak_color q.property.1 q.property.2)

theorem ValleyFreeWords.peakColor_le {K : ℕ} (q : ValleyFreeWords K) :
    q.peakColor ≤ K := by
  obtain ⟨⟨p, hp, hpeak⟩, _⟩ := q.has_peakColor
  have hb := q.val.2.extend_bounded p hp
  omega

/-- The two endpoint colours and one upper colour encode a whole block. -/
noncomputable def ValleyFreeWords.endpointPeakCode {K : ℕ} (q : ValleyFreeWords K) :
    Fin (K + 1) × Fin (K + 1) × Fin (K + 1) :=
  (q.val.2 0, q.val.2 (Fin.last q.val.1), ⟨q.peakColor, by have h := q.peakColor_le; omega⟩)

/-- In particular, a fixed pair of endpoints permits at most `K+1` blocks.
This injectivity is the precise finite encoding used in reconstruction. -/
theorem ValleyFreeWords.endpointPeakCode_injective {K : ℕ} :
    Function.Injective (endpointPeakCode (K := K)) := by
  intro x y h
  have hstart : x.val.2.extend 0 = y.val.2.extend 0 := by
    simpa only [Word.extend_zero, endpointPeakCode] using
      congrArg (fun z => z.1.val) h
  have hend : x.val.2.extend x.val.1 = y.val.2.extend y.val.1 := by
    simpa only [Word.extend_last, endpointPeakCode] using
      congrArg (fun z => z.2.1.val) h
  have hpeak : x.peakColor = y.peakColor :=
    congrArg (fun z => z.2.2.val) h
  have hyPeak : HasPeakColor y.val.2.extend y.val.1 x.peakColor := by
    rw [hpeak]
    exact y.has_peakColor
  have hext := ext_of_endpoints_peak x.property.1 x.property.2
    y.property.1 y.property.2 x.has_peakColor hyPeak hstart hend
  rcases x with ⟨⟨m, u⟩, hx⟩
  rcases y with ⟨⟨n, v⟩, hy⟩
  change m = n ∧ _ at hext
  obtain ⟨hmn, hext⟩ := hext
  subst n
  apply Subtype.ext
  apply congrArg (Sigma.mk m)
  funext i
  apply Fin.ext
  have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  simpa only [Word.extend_fin] using hext i.val hi

/-- All finite unit chains with at most one lower turn. -/
def OneLowerTurnWords (K : ℕ) :=
  {q : Σ L : ℕ, Word K L //
    UnitSteps q.2.extend q.1 ∧ AtMostOneLowerTurn q.2.extend q.1}

instance valleyFreeWords_finite (K : ℕ) : Finite (ValleyFreeWords K) := by
  let f : ValleyFreeWords K → BoundedWords K (2 * K) := fun q =>
    ⟨q.val, q.val.2.length_le_two_mul q.property.1 q.property.2⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  exact congrArg (fun q : BoundedWords K (2 * K) => q.val) h

instance oneLowerTurnWords_finite (K : ℕ) : Finite (OneLowerTurnWords K) := by
  let f : OneLowerTurnWords K → BoundedWords K (4 * K) := fun q =>
    ⟨q.val, q.val.2.length_le_four_mul q.property.1 q.property.2⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  exact congrArg (fun q : BoundedWords K (4 * K) => q.val) h

end GinibreProducts.Ribbon.ColorChain

namespace GinibreProducts.Ribbon.OpenChainBlocks

/-- A finite colour word with a unit step across every edge. -/
def UnitWords (K L : ℕ) := {w : ColorChain.Word K L // ColorChain.UnitSteps w.extend L}

end GinibreProducts.Ribbon.OpenChainBlocks
