import GinibreProducts.Ribbon.RibbonColoredContours
import GinibreProducts.Ribbon.OwnedCornerSeries

/-!
# Actual ribbon rows graded by their peak occurrences

The unit levels determine every phase, residual length and terminal test.
Changing periods to peaks keeps the literal finite matching.  A closed
interval mark keeps its position, including the upper terminal at the
length.  No contour, row, or counting identity is an input.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section
attribute [local instance] Classical.propDecidable

open Series.TreeContour

private def rowRawMarkCongr {K : ℕ} [NeZero K]
    {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L') :
    PartialColorKMark K phase L ≃ PartialColorKMark K phase' L' := by
  subst phase'
  subst L'
  exact Equiv.refl _

private theorem rowRawMarkCongr_position {K : ℕ} [NeZero K]
    {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L') (p : PartialColorKMark K phase L) :
    (rowRawMarkCongr hp hL p).val.val = p.val.val := by
  subst phase'
  subst L'
  rfl

private def rowSplitPosition {K L : ℕ} [NeZero K]
    {phase : ZMod (2 * K)} {A : Type}
    (p : PartialColorKMark K phase L ⊕ A) : ℕ :=
  match p with
  | .inl q => q.val.val
  | .inr _ => L

private def rowClosedSplitEquiv (K L : ℕ) [NeZero K] (phase : ZMod (2 * K)) :
    PartialColorKMark K phase (L + 1) ≃
      PartialColorKMark K phase L ⊕
        {_u : PUnit.{1} // phase + (L : ZMod (2 * K)) = (K : ZMod (2 * K))} where
  toFun i := if hi : i.val.val < L then
      Sum.inl ⟨⟨i.val.val, hi⟩, i.property⟩
    else Sum.inr ⟨PUnit.unit, by
      have he : i.val.val = L := by have := i.val.isLt; omega
      simpa only [he] using i.property⟩
  invFun
    | .inl i => ⟨i.val.castSucc, i.property⟩
    | .inr u => ⟨Fin.last L, u.property⟩
  left_inv i := by
    dsimp only
    split_ifs with hi
    · rfl
    · apply Subtype.ext
      apply Fin.ext
      have := i.val.isLt
      change L = i.val.val
      omega
  right_inv i := by
    rcases i with i | u
    · dsimp only
      simp only [Fin.val_castSucc]
      rw [dif_pos i.val.isLt]
    · dsimp only
      simp only [Fin.val_last]
      rw [dif_neg (Nat.lt_irrefl L)]

private theorem rowClosedSplitEquiv_position (K L : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (p : PartialColorKMark K phase (L + 1)) :
    rowSplitPosition (rowClosedSplitEquiv K L phase p) = p.val.val := by
  have hp (h : ¬ p.val.val < L) :
      phase + (L : ZMod (2 * K)) = (K : ZMod (2 * K)) := by
    have he : p.val.val = L := by have := p.val.isLt; omega
    simpa only [he] using p.property
  change rowSplitPosition
    (if h : p.val.val < L then
      Sum.inl (⟨⟨p.val.val, h⟩, p.property⟩ : PartialColorKMark K phase L)
    else Sum.inr (⟨PUnit.unit, hp h⟩ :
      {_u : PUnit.{1} // phase + (L : ZMod (2 * K)) = (K : ZMod (2 * K))})) = p.val.val
  split_ifs with h
  · rfl
  · change L = p.val.val
    have := p.val.isLt
    omega

private def rowDropTerminal {K L : ℕ} [NeZero K]
    {phase : ZMod (2 * K)} {P : Prop} (h : ¬ P) :
    (PartialColorKMark K phase L ⊕ {_u : PUnit.{1} // P}) ≃
      PartialColorKMark K phase L where
  toFun
    | .inl p => p
    | .inr p => False.elim (h p.property)
  invFun := Sum.inl
  left_inv p := by
    cases p with
    | inl p => rfl
    | inr p => exact False.elim (h p.property)
  right_inv _ := rfl

private def rowSplitCornerMarkEquiv {K : ℕ} [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (m L : ℕ)
    (T : CornerContourAtPeaks K phase c
      (match c.passage with | .upper => m + 1 | _ => m))
    (hc : CornerFactors.Admissible K c)
    (hl : c.passage = .lower → phase = ((2 * K - c.color : ℕ) : ZMod (2 * K)))
    (hu : c.passage = .upper → phase = (c.color : ZMod (2 * K)))
    (hL : L = match c.passage with
      | .monotone => 2 * K * m
      | .lower => 2 * c.color + 2 * K * m
      | .upper => 2 * (K - c.color) + 2 * K * m) :
    (PartialColorKMark K phase L ⊕ {_u : PUnit.{1} // c.color = K}) ≃
      OwnedCornerSeries.CornerMark K phase c
        (match c.passage with | .upper => m + 1 | _ => m) T := by
  rcases c with ⟨i, p⟩
  cases p with
  | monotone =>
      change 0 < i ∧ i < K at hc
      exact (rowDropTerminal (K := K) (L := L) (phase := phase)
        (P := i = K) (ne_of_lt hc.2)).trans (rowRawMarkCongr rfl hL)
  | lower =>
      change i < K at hc
      exact (rowDropTerminal (K := K) (L := L) (phase := phase)
        (P := i = K) (ne_of_lt hc)).trans (rowRawMarkCongr (hl rfl) hL)
  | upper =>
      exact Equiv.sumCongr (rowRawMarkCongr (hu rfl) hL) (Equiv.refl _)

private theorem rowSplitCornerMarkEquiv_position {K : ℕ} [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (m L : ℕ)
    (T : CornerContourAtPeaks K phase c
      (match c.passage with | .upper => m + 1 | _ => m))
    (hc : CornerFactors.Admissible K c)
    (hl : c.passage = .lower → phase = ((2 * K - c.color : ℕ) : ZMod (2 * K)))
    (hu : c.passage = .upper → phase = (c.color : ZMod (2 * K)))
    (hL : L = match c.passage with
      | .monotone => 2 * K * m
      | .lower => 2 * c.color + 2 * K * m
      | .upper => 2 * (K - c.color) + 2 * K * m)
    (x : PartialColorKMark K phase L ⊕ {_u : PUnit.{1} // c.color = K}) :
    OwnedCornerSeries.cornerMarkPosition K phase c
        (match c.passage with | .upper => m + 1 | _ => m) T
        (rowSplitCornerMarkEquiv phase c m L T hc hl hu hL x) = rowSplitPosition x := by
  rcases c with ⟨i, p⟩
  cases p with
  | monotone =>
      cases x with
      | inl q => exact rowRawMarkCongr_position rfl hL q
      | inr q =>
          change 0 < i ∧ i < K at hc
          exact (ne_of_lt hc.2 q.property).elim
  | lower =>
      cases x with
      | inl q => exact rowRawMarkCongr_position (hl rfl) hL q
      | inr q =>
          change i < K at hc
          exact (ne_of_lt hc q.property).elim
  | upper =>
      cases x with
      | inl q => exact rowRawMarkCongr_position (hu rfl) hL q
      | inr q =>
          change 2 * (K - i) + 2 * K * m = L
          exact hL.symm

private def rowCornerMarkCongr {K : ℕ} [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) {n n' : ℕ}
    (hn : n = n') (T : CornerContourAtPeaks K phase c n)
    (T' : CornerContourAtPeaks K phase c n') :
    OwnedCornerSeries.CornerMark K phase c n T ≃
      OwnedCornerSeries.CornerMark K phase c n' T' := by
  subst n'
  rcases c with ⟨i, passage⟩
  cases passage with
  | monotone => exact Equiv.refl _
  | lower => exact Equiv.refl _
  | upper => cases n <;> exact Equiv.refl _

private theorem rowCornerMarkCongr_position {K : ℕ} [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) {n n' : ℕ}
    (hn : n = n') (T : CornerContourAtPeaks K phase c n)
    (T' : CornerContourAtPeaks K phase c n')
    (p : OwnedCornerSeries.CornerMark K phase c n T) :
    OwnedCornerSeries.cornerMarkPosition K phase c n' T'
        (rowCornerMarkCongr phase c hn T T' p) =
      OwnedCornerSeries.cornerMarkPosition K phase c n T p := by
  subst n'
  rcases c with ⟨i, passage⟩
  cases passage with
  | monotone => rfl
  | lower => rfl
  | upper => cases n <;> rfl

/-- A signed bounded level has phase K exactly at level K. -/
theorem signedLevelPhase_eq_top_iff (K i : ℕ) [NeZero K] (down : Bool) (hi : i ≤ K) :
    (if down then -(i : ZMod (2 * K)) else (i : ZMod (2 * K))) =
        (K : ZMod (2 * K)) ↔ i = K := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have heq : (i : ZMod (2 * K)) = (K : ZMod (2 * K)) ↔ i = K := by
    constructor
    · intro h
      have hv := congrArg (fun p : ZMod (2 * K) => p.val) h
      simpa only [ZMod.val_natCast_of_lt (by omega : i < 2 * K),
        ZMod.val_natCast_of_lt (by omega : K < 2 * K)] using hv
    · intro h
      rw [h]
  have hnegK : -(K : ZMod (2 * K)) = (K : ZMod (2 * K)) := by
    have hz : (K : ZMod (2 * K)) + (K : ZMod (2 * K)) = 0 := by
      rw [← Nat.cast_add, show K + K = 2 * K by omega, ZMod.natCast_self]
    calc
      -(K : ZMod (2 * K)) = -(K : ZMod (2 * K)) +
          ((K : ZMod (2 * K)) + (K : ZMod (2 * K))) := by rw [hz, add_zero]
      _ = (K : ZMod (2 * K)) := by abel
  cases down with
  | false => exact heq
  | true =>
      simp only [↓reduceIte]
      constructor
      · intro h
        apply heq.mp
        have hn := congrArg Neg.neg h
        simpa only [neg_neg, hnegK] using hn
      · intro h
        rw [h, hnegK]

/-- Upper degree zero is empty; every other degree keeps its actual contour. -/
def cornerPeriodGradeEquiv (K : ℕ) [NeZero K] (phase : ZMod (2 * K))
    (c : CornerFactors.Corner) :
    (Sigma fun m => CornerContourAtPeaks K phase c
      (match c.passage with | .upper => m + 1 | _ => m)) ≃
        (Sigma fun n => CornerContourAtPeaks K phase c n) := by
  rcases c with ⟨i, p⟩
  cases p with
  | monotone => exact Equiv.refl _
  | lower => exact Equiv.refl _
  | upper =>
      exact {
        toFun := fun T => ⟨T.1 + 1, T.2⟩
        invFun := fun ⟨n, T⟩ => match n with
          | 0 => PEmpty.elim T
          | q + 1 => ⟨q, T⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨n, T⟩ => by
          cases n with
          | zero => exact PEmpty.elim T
          | succ q => rfl }

@[simp] theorem cornerPeriodGradeEquiv_grade (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner)
    (T : Sigma fun m => CornerContourAtPeaks K phase c
      (match c.passage with | .upper => m + 1 | _ => m)) :
    (cornerPeriodGradeEquiv K phase c T).1 =
      (match c.passage with | .upper => T.1 + 1 | _ => T.1) := by
  rcases c with ⟨i, p⟩
  cases p <;> rfl

theorem cornerPeriodGradeEquiv_contour (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner)
    (T : Sigma fun m => CornerContourAtPeaks K phase c
      (match c.passage with | .upper => m + 1 | _ => m)) :
    HEq (cornerPeriodGradeEquiv K phase c T).2 T.2 := by
  rcases c with ⟨i, p⟩
  cases p <;> rfl

@[simp] theorem cornerPeriodGradeEquiv_symm_periods (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner)
    (T : Sigma fun n => CornerContourAtPeaks K phase c n) :
    ((cornerPeriodGradeEquiv K phase c).symm T).1 =
      (match c.passage with | .upper => T.1 - 1 | _ => T.1) := by
  rcases c with ⟨i, p⟩
  cases p with
  | monotone => rfl
  | lower => rfl
  | upper =>
      rcases T with ⟨n, T⟩
      cases n with
      | zero => exact PEmpty.elim T
      | succ q => rfl

/-- The raw slot length represented by a peak-graded corner contour. -/
def cornerContourLength (K : ℕ) (c : CornerFactors.Corner) (n : ℕ) : ℕ :=
  match c.passage with
  | .monotone => 2 * K * n
  | .lower => 2 * c.color + 2 * K * n
  | .upper => match n with
    | 0 => 0
    | q + 1 => 2 * (K - c.color) + 2 * K * q

/-- Extract the literal finite matching, without changing any slot. -/
def cornerContourMatching (K : ℕ) [NeZero K] (phase : ZMod (2 * K))
    (c : CornerFactors.Corner) (n : ℕ) :
    CornerContourAtPeaks K phase c n → LinearMatching (cornerContourLength K c n) :=
  match c with
  | ⟨_, .monotone⟩ => fun T => T.val
  | ⟨_, .lower⟩ => fun T => T.val
  | ⟨_, .upper⟩ => match n with
    | 0 => PEmpty.elim
    | _ + 1 => fun T => T.val

def cornerPeriodPhase (K : ℕ) (phase : ZMod (2 * K)) (c : CornerFactors.Corner) :
    ZMod (2 * K) :=
  match c.passage with
  | .monotone => phase
  | .lower => ((2 * K - c.color : ℕ) : ZMod (2 * K))
  | .upper => (c.color : ZMod (2 * K))

def cornerPeriodLength (K : ℕ) (c : CornerFactors.Corner) (m : ℕ) : ℕ :=
  match c.passage with
  | .monotone => 2 * K * m
  | .lower => 2 * c.color + 2 * K * m
  | .upper => 2 * (K - c.color) + 2 * K * m

def cornerPeakGrade (c : CornerFactors.Corner) (m : ℕ) : ℕ :=
  match c.passage with | .upper => m + 1 | _ => m

private def rowPhaseEquiv {K L : ℕ} [NeZero K] {phase phase' : ZMod (2 * K)}
    (h : phase = phase') :
    PartialGinibreContour K phase L ≃ PartialGinibreContour K phase' L := by
  subst phase'
  exact Equiv.refl _

private theorem rowPhaseEquiv_matching {K L : ℕ} [NeZero K]
    {phase phase' : ZMod (2 * K)} (h : phase = phase')
    (T : PartialGinibreContour K phase L) : (rowPhaseEquiv h T).val = T.val := by
  subst phase'
  rfl

/-- The row formulas give a literal identity on the finite matching. -/
def canonicalCornerContourEquiv (K : ℕ) [NeZero K] (phase : ZMod (2 * K))
    (c : CornerFactors.Corner) (m : ℕ) :
    PartialGinibreContour K (cornerPeriodPhase K phase c) (cornerPeriodLength K c m) ≃
      CornerContourAtPeaks K phase c (cornerPeakGrade c m) :=
  match c with
  | ⟨_, .monotone⟩ => Equiv.refl _
  | ⟨_, .lower⟩ => Equiv.refl _
  | ⟨_, .upper⟩ => Equiv.refl _

theorem canonicalCornerContourEquiv_matching (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (m : ℕ)
    (T : PartialGinibreContour K (cornerPeriodPhase K phase c) (cornerPeriodLength K c m)) :
    HEq (cornerContourMatching K phase c (cornerPeakGrade c m)
      (canonicalCornerContourEquiv K phase c m T)) T.val := by
  rcases c with ⟨i, passage⟩
  cases passage <;> rfl

/-- Formula-based local transport, with no counting or equivalence premise. -/
def closedContourCornerMarkEquiv {K : ℕ} [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (m L : ℕ)
    (T : CornerContourAtPeaks K phase c
      (match c.passage with | .upper => m + 1 | _ => m))
    (hc : CornerFactors.Admissible K c)
    (hl : c.passage = .lower → phase = ((2 * K - c.color : ℕ) : ZMod (2 * K)))
    (hu : c.passage = .upper → phase = (c.color : ZMod (2 * K)))
    (hL : L = match c.passage with
      | .monotone => 2 * K * m
      | .lower => 2 * c.color + 2 * K * m
      | .upper => 2 * (K - c.color) + 2 * K * m)
    (ht : phase + (L : ZMod (2 * K)) = (K : ZMod (2 * K)) ↔ c.color = K) :
    PartialColorKMark K phase (L + 1) ≃
      OwnedCornerSeries.CornerMark K phase c
        (match c.passage with | .upper => m + 1 | _ => m) T :=
  (rowClosedSplitEquiv K L phase).trans
    ((Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquiv (Equiv.refl PUnit.{1}) (fun _ => ht))).trans
        (rowSplitCornerMarkEquiv phase c m L T hc hl hu hL))

theorem closedContourCornerMarkEquiv_position {K : ℕ} [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (m L : ℕ)
    (T : CornerContourAtPeaks K phase c
      (match c.passage with | .upper => m + 1 | _ => m))
    (hc : CornerFactors.Admissible K c)
    (hl : c.passage = .lower → phase = ((2 * K - c.color : ℕ) : ZMod (2 * K)))
    (hu : c.passage = .upper → phase = (c.color : ZMod (2 * K)))
    (hL : L = match c.passage with
      | .monotone => 2 * K * m
      | .lower => 2 * c.color + 2 * K * m
      | .upper => 2 * (K - c.color) + 2 * K * m)
    (ht : phase + (L : ZMod (2 * K)) = (K : ZMod (2 * K)) ↔ c.color = K)
    (p : PartialColorKMark K phase (L + 1)) :
    OwnedCornerSeries.cornerMarkPosition K phase c
        (match c.passage with | .upper => m + 1 | _ => m) T
        (closedContourCornerMarkEquiv phase c m L T hc hl hu hL ht p) = p.val.val := by
  let e : {_u : PUnit.{1} // phase + (L : ZMod (2 * K)) = (K : ZMod (2 * K))} ≃
      {_u : PUnit.{1} // c.color = K} :=
    Equiv.subtypeEquiv (Equiv.refl PUnit.{1}) (fun _ => ht)
  have hs (x : PartialColorKMark K phase L ⊕
      {_u : PUnit.{1} // phase + (L : ZMod (2 * K)) = (K : ZMod (2 * K))}) :
      rowSplitPosition ((Equiv.sumCongr (Equiv.refl _) e) x) = rowSplitPosition x := by
    cases x <;> rfl
  exact (rowSplitCornerMarkEquiv_position phase c m L T hc hl hu hL
    ((Equiv.sumCongr (Equiv.refl _) e) (rowClosedSplitEquiv K L phase p))).trans
      ((hs _).trans (rowClosedSplitEquiv_position K L phase p))

namespace RibbonColoredContours.LevelData

variable {F : FiniteOrientedRibbon} {K : ℕ} [NeZero K] (D : LevelData F K)

/-- Periods are not shifted except at an upper corner's fixed peak. -/
def periodsOfGrade (a : F.orientation.StartFlag) (n : ℕ) : ℕ :=
  match D.passage a with
  | .upper => n - 1
  | _ => n

omit [NeZero K] in
@[simp] theorem periodsOfGrade_peaks (a : F.orientation.StartFlag) (m : ℕ) :
    D.periodsOfGrade a (D.peaks a m) = m := by
  cases h : D.passage a <;> simp [periodsOfGrade, peaks, h]

abbrev RowContour (a : F.orientation.StartFlag) :=
  Sigma fun m => PartialGinibreContour K (D.incomingPhase a) (D.residualLength a m)

abbrev GradedRowContour (a : F.orientation.StartFlag) :=
  Sigma fun n => CornerContourAtPeaks K (D.incomingPhase a) (D.corner a) n

omit [NeZero K] in
theorem incomingPhase_eq_cornerPeriodPhase (a : F.orientation.StartFlag) :
    D.incomingPhase a = cornerPeriodPhase K (D.incomingPhase a) (D.corner a) := by
  cases h : D.passage a with
  | monotone => simp only [cornerPeriodPhase, corner, h]
  | lower => simpa only [cornerPeriodPhase, corner, h] using D.incomingPhase_lower a h
  | upper => simpa only [cornerPeriodPhase, corner, h] using D.incomingPhase_upper a h

/-- A phase cast followed by the actual row identity; all inputs are derived. -/
def rowCornerContourEquiv (a : F.orientation.StartFlag) (m : ℕ) :
    PartialGinibreContour K (D.incomingPhase a) (D.residualLength a m) ≃
      CornerContourAtPeaks K (D.incomingPhase a) (D.corner a) (D.peaks a m) :=
  (rowPhaseEquiv (D.incomingPhase_eq_cornerPeriodPhase a)).trans
    (canonicalCornerContourEquiv K (D.incomingPhase a) (D.corner a) m)

private def periodGradeEquiv (a : F.orientation.StartFlag) :
    (Sigma fun m => CornerContourAtPeaks K (D.incomingPhase a)
      (D.corner a) (D.peaks a m)) ≃ D.GradedRowContour a :=
  cornerPeriodGradeEquiv K (D.incomingPhase a) (D.corner a)

/-- An actual row in periods is the same matching in its peak grading. -/
def rowContourEquiv (a : F.orientation.StartFlag) :
    D.RowContour a ≃ D.GradedRowContour a :=
  (Equiv.sigmaCongrRight fun m => D.rowCornerContourEquiv a m).trans (D.periodGradeEquiv a)

@[simp] theorem rowContourEquiv_grade (a : F.orientation.StartFlag) (T : D.RowContour a) :
    (D.rowContourEquiv a T).1 = D.peaks a T.1 :=
  cornerPeriodGradeEquiv_grade K (D.incomingPhase a) (D.corner a)
    ⟨T.1, D.rowCornerContourEquiv a T.1 T.2⟩

theorem rowContourEquiv_contour (a : F.orientation.StartFlag) (T : D.RowContour a) :
    HEq (D.rowContourEquiv a T).2 (D.rowCornerContourEquiv a T.1 T.2) :=
  cornerPeriodGradeEquiv_contour K (D.incomingPhase a) (D.corner a)
    ⟨T.1, D.rowCornerContourEquiv a T.1 T.2⟩

@[simp] theorem rowContourEquiv_symm_periods (a : F.orientation.StartFlag)
    (T : D.GradedRowContour a) :
    ((D.rowContourEquiv a).symm T).1 = D.periodsOfGrade a T.1 :=
  cornerPeriodGradeEquiv_symm_periods K (D.incomingPhase a) (D.corner a) T

omit [NeZero K] in
@[simp] theorem cornerContourLength_peaks (a : F.orientation.StartFlag) (m : ℕ) :
    cornerContourLength K (D.corner a) (D.peaks a m) = D.residualLength a m := by
  cases h : D.passage a <;> simp only [cornerContourLength, corner, peaks, residualLength, h]

theorem rowCornerContourEquiv_matching (a : F.orientation.StartFlag) (m : ℕ)
    (T : PartialGinibreContour K (D.incomingPhase a) (D.residualLength a m)) :
    HEq (cornerContourMatching K (D.incomingPhase a) (D.corner a) (D.peaks a m)
      (D.rowCornerContourEquiv a m T)) T.val :=
  (canonicalCornerContourEquiv_matching K (D.incomingPhase a) (D.corner a) m
    (rowPhaseEquiv (D.incomingPhase_eq_cornerPeriodPhase a) T)).trans
      (heq_of_eq (rowPhaseEquiv_matching (D.incomingPhase_eq_cornerPeriodPhase a) T))

theorem rowContourEquiv_length (a : F.orientation.StartFlag) (T : D.RowContour a) :
    cornerContourLength K (D.corner a) (D.rowContourEquiv a T).1 =
      D.residualLength a T.1 := by
  rw [D.rowContourEquiv_grade, D.cornerContourLength_peaks]

theorem rowContourEquiv_matching (a : F.orientation.StartFlag) (T : D.RowContour a) :
    HEq (cornerContourMatching K (D.incomingPhase a) (D.corner a)
      (D.rowContourEquiv a T).1 (D.rowContourEquiv a T).2) T.2.val := by
  have hc := D.rowContourEquiv_contour a T
  have hn := D.rowContourEquiv_grade a T
  have he : D.rowContourEquiv a T = ⟨D.peaks a T.1, D.rowCornerContourEquiv a T.1 T.2⟩ :=
    Sigma.ext hn hc
  rw [he]
  exact D.rowCornerContourEquiv_matching a T.1 T.2

theorem rowContourEquiv_castMatching (a : F.orientation.StartFlag) (T : D.RowContour a) :
    castLinearMatching (D.rowContourEquiv_length a T)
        (cornerContourMatching K (D.incomingPhase a) (D.corner a)
          (D.rowContourEquiv a T).1 (D.rowContourEquiv a T).2) = T.2.val := by
  have hh {L M : ℕ} (h : L = M) (S : LinearMatching L) :
      HEq (castLinearMatching h S) S := by cases h; rfl
  exact eq_of_heq ((hh _ _).trans (D.rowContourEquiv_matching a T))

/-- The mate has exactly its original finite slot value after the length cast. -/
theorem rowContourEquiv_partner (a : F.orientation.StartFlag) (T : D.RowContour a)
    (i : Fin (cornerContourLength K (D.corner a) (D.rowContourEquiv a T).1)) :
    ((cornerContourMatching K (D.incomingPhase a) (D.corner a)
        (D.rowContourEquiv a T).1 (D.rowContourEquiv a T).2).partner i).val =
      (T.2.val.partner (Fin.cast (D.rowContourEquiv_length a T) i)).val := by
  have h := congrArg
    (fun S : LinearMatching (D.residualLength a T.1) =>
      (S.partner (Fin.cast (D.rowContourEquiv_length a T) i)).val)
    (D.rowContourEquiv_castMatching a T)
  simpa only [castLinearMatching_partner, Fin.val_cast] using h

/-- The endpoint of a row is eligible exactly at the actual top level. -/
theorem row_terminal_eligible_iff (a : F.orientation.StartFlag) (m : ℕ) :
    D.incomingPhase a + (D.residualLength a m : ZMod (2 * K)) =
        (K : ZMod (2 * K)) ↔ (D.startLevel a).val = K := by
  rw [D.incomingPhase_add_residualLength]
  exact signedLevelPhase_eq_top_iff K (D.startLevel a).val (D.down a)
    (Nat.le_of_lt_succ (D.startLevel a).isLt)

/-- All phase-K positions in the literal closed row, terminal included. -/
abbrev ClosedPeakMark (a : F.orientation.StartFlag) (m : ℕ) :=
  PartialColorKMark K (D.incomingPhase a) (D.residualLength a m + 1)

/-- Closed positions are the actual corner marks of the same contour. -/
def rowClosedMarkEquiv (a : F.orientation.StartFlag) (m : ℕ)
    (T : PartialGinibreContour K (D.incomingPhase a) (D.residualLength a m)) :
    D.ClosedPeakMark a m ≃
      OwnedCornerSeries.CornerMark K (D.incomingPhase a) (D.corner a)
        (D.peaks a m) (D.cornerContourEquiv a m T) :=
  closedContourCornerMarkEquiv (D.incomingPhase a) (D.corner a) m (D.residualLength a m)
    (D.cornerContourEquiv a m T) (D.corner_admissible a)
    (D.incomingPhase_lower a) (D.incomingPhase_upper a) rfl (D.row_terminal_eligible_iff a m)

theorem rowClosedMarkEquiv_position (a : F.orientation.StartFlag) (m : ℕ)
    (T : PartialGinibreContour K (D.incomingPhase a) (D.residualLength a m))
    (p : D.ClosedPeakMark a m) :
    OwnedCornerSeries.cornerMarkPosition K (D.incomingPhase a) (D.corner a)
        (D.peaks a m) (D.cornerContourEquiv a m T) (D.rowClosedMarkEquiv a m T p) =
      p.val.val :=
  closedContourCornerMarkEquiv_position (D.incomingPhase a) (D.corner a) m
    (D.residualLength a m) (D.cornerContourEquiv a m T) (D.corner_admissible a)
    (D.incomingPhase_lower a) (D.incomingPhase_upper a) rfl (D.row_terminal_eligible_iff a m) p

abbrev PointedRowContour (a : F.orientation.StartFlag) :=
  Sigma fun T : D.RowContour a => D.ClosedPeakMark a T.1

abbrev PointedGradedRowContour (a : F.orientation.StartFlag) :=
  Sigma fun T : D.GradedRowContour a =>
    OwnedCornerSeries.CornerMark K (D.incomingPhase a) (D.corner a) T.1 T.2

def rowGradedMarkEquiv (a : F.orientation.StartFlag) (T : D.RowContour a) :
    D.ClosedPeakMark a T.1 ≃
      OwnedCornerSeries.CornerMark K (D.incomingPhase a) (D.corner a)
        (D.rowContourEquiv a T).1 (D.rowContourEquiv a T).2 :=
  (D.rowClosedMarkEquiv a T.1 T.2).trans
    (rowCornerMarkCongr (D.incomingPhase a) (D.corner a)
      (D.rowContourEquiv_grade a T).symm _ _)

theorem rowGradedMarkEquiv_position (a : F.orientation.StartFlag) (T : D.RowContour a)
    (p : D.ClosedPeakMark a T.1) :
    OwnedCornerSeries.cornerMarkPosition K (D.incomingPhase a) (D.corner a)
        (D.rowContourEquiv a T).1 (D.rowContourEquiv a T).2
        (D.rowGradedMarkEquiv a T p) = p.val.val :=
  (rowCornerMarkCongr_position (D.incomingPhase a) (D.corner a)
    (D.rowContourEquiv_grade a T).symm _ _ (D.rowClosedMarkEquiv a T.1 T.2 p)).trans
      (D.rowClosedMarkEquiv_position a T.1 T.2 p)

/-- Pointing and period-to-peak grading commute on literal occurrences. -/
def pointedRowContourEquiv (a : F.orientation.StartFlag) :
    D.PointedRowContour a ≃ D.PointedGradedRowContour a :=
  Equiv.sigmaCongr (D.rowContourEquiv a) (D.rowGradedMarkEquiv a)

@[simp] theorem pointedRowContourEquiv_grade (a : F.orientation.StartFlag)
    (T : D.PointedRowContour a) :
    (D.pointedRowContourEquiv a T).1.1 = D.peaks a T.1.1 :=
  D.rowContourEquiv_grade a T.1

theorem pointedRowContourEquiv_position (a : F.orientation.StartFlag)
    (T : D.PointedRowContour a) :
    OwnedCornerSeries.cornerMarkPosition K (D.incomingPhase a) (D.corner a)
        (D.pointedRowContourEquiv a T).1.1 (D.pointedRowContourEquiv a T).1.2
        (D.pointedRowContourEquiv a T).2 = T.2.val.val :=
  D.rowGradedMarkEquiv_position a T.1 T.2

theorem pointedRowContourEquiv_symm_position (a : F.orientation.StartFlag)
    (T : D.PointedGradedRowContour a) :
    ((D.pointedRowContourEquiv a).symm T).2.val.val =
      OwnedCornerSeries.cornerMarkPosition K (D.incomingPhase a) (D.corner a) T.1.1 T.1.2 T.2 := by
  have h := D.pointedRowContourEquiv_position a ((D.pointedRowContourEquiv a).symm T)
  have he := congrArg (fun U : D.PointedGradedRowContour a =>
    OwnedCornerSeries.cornerMarkPosition K (D.incomingPhase a) (D.corner a) U.1.1 U.1.2 U.2)
    ((D.pointedRowContourEquiv a).apply_symm_apply T)
  exact h.symm.trans he

/-- The explicit dependent product/sigma rearrangement keeps every row. -/
def periodRowsEquiv :
    (Sigma fun m : F.orientation.StartFlag → ℕ => D.IndependentContours m) ≃
      (∀ a, D.RowContour a) where
  toFun T a := ⟨T.1 a, T.2 a⟩
  invFun T := ⟨fun a => (T a).1, fun a => (T a).2⟩
  left_inv T := by rcases T with ⟨m, T⟩; rfl
  right_inv T := by funext a; dsimp only

/-- Independent arbitrary-degree ribbon rows retain their actual contours. -/
def independentRowsEquiv :
    (Sigma fun m : F.orientation.StartFlag → ℕ => D.IndependentContours m) ≃
      (∀ a, D.GradedRowContour a) :=
  D.periodRowsEquiv.trans (Equiv.piCongrRight fun a => D.rowContourEquiv a)

@[simp] theorem independentRowsEquiv_grade
    (T : Sigma fun m : F.orientation.StartFlag → ℕ => D.IndependentContours m)
    (a : F.orientation.StartFlag) :
    (D.independentRowsEquiv T a).1 = D.peaks a (T.1 a) :=
  D.rowContourEquiv_grade a ⟨T.1 a, T.2 a⟩

@[simp] theorem independentRowsEquiv_symm_periods (T : ∀ a, D.GradedRowContour a)
    (a : F.orientation.StartFlag) :
    ((D.independentRowsEquiv).symm T).1 a = D.periodsOfGrade a (T a).1 :=
  D.rowContourEquiv_symm_periods a (T a)

end RibbonColoredContours.LevelData
end
end GinibreProducts.Ribbon
