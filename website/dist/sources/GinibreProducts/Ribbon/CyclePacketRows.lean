import GinibreProducts.Ribbon.CyclePacketFaces
import GinibreProducts.Ribbon.RibbonContourRowEquiv

/-!
# Actual cycle packets as marked peak-graded corner rows

The row conversion retains each finite matching. Whole-face marks retain
their original row and position. Their actual cardinalities identify the
decoder powers with the sums of the actual corner grades.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.CyclePacketRows
noncomputable section
attribute [local instance] Classical.propDecidable

open CycleColoredContours CycleTraceDecoding CyclePacketFaces SignedPairing
open OwnedCornerSeries Series.TreeContour

variable {K N : ℕ} [NeZero K]

abbrev RowContour (W : HeightWord K N) (i : Fin N) :=
  Sigma fun m : ℕ =>
    PartialGinibreContour K (W.incomingPhase i) (W.residualLength i m)

abbrev GradedRow (W : HeightWord K N) (i : Fin N) :=
  Sigma fun n : ℕ => CornerContourAtPeaks K (W.incomingPhase i) (W.corner i) n

def rowContourEquiv (W : HeightWord K N) (i : Fin N) :
    RowContour W i ≃ GradedRow W i :=
  (Equiv.sigmaCongrRight fun m => W.cornerContourEquiv i m).trans
    (cornerPeriodGradeEquiv K (W.incomingPhase i) (W.corner i))

theorem rowContourEquiv_grade (W : HeightWord K N) (i : Fin N) (T : RowContour W i) :
    (rowContourEquiv W i T).1 = W.peaks i T.1 :=
  cornerPeriodGradeEquiv_grade K (W.incomingPhase i) (W.corner i)
    ⟨T.1, W.cornerContourEquiv i T.1 T.2⟩

abbrev RowData (W : HeightWord K N) :=
  Sigma fun sizes : CycleColoredContours.Coordinate N → ℕ => W.IndependentContours sizes

abbrev GradedData (W : HeightWord K N) := (a : CycleColoredContours.Coordinate N) → GradedRow W a.1

def periodRowsEquiv (W : HeightWord K N) : RowData W ≃ ((a : CycleColoredContours.Coordinate N) → RowContour W a.1) where
  toFun T a := ⟨T.1 a, T.2 a⟩
  invFun T := ⟨fun a => (T a).1, fun a => (T a).2⟩
  left_inv T := by cases T; rfl
  right_inv T := by funext a; rfl

def rowsEquiv (W : HeightWord K N) : RowData W ≃ GradedData W :=
  (periodRowsEquiv W).trans (Equiv.piCongrRight fun a => rowContourEquiv W a.1)

theorem rowsEquiv_grade (W : HeightWord K N) (T : RowData W) (a : CycleColoredContours.Coordinate N) :
    (rowsEquiv W T a).1 = W.peaks a.1 (T.1 a) :=
  rowContourEquiv_grade W a.1 ⟨T.1 a, T.2 a⟩

theorem terminal_eligible_iff (W : HeightWord K N) (i : Fin N) (m : ℕ) :
    W.incomingPhase i + (W.residualLength i m : ZMod (2 * K)) =
        (K : ZMod (2 * K)) ↔ (W.corner i).color = K := by
  rw [W.incomingPhase_add_residualLength]
  exact signedLevelPhase_eq_top_iff K (W.level i).val (W.down i)
    (Nat.le_of_lt_succ (W.level i).isLt)

def rowClosedMarkEquiv (W : HeightWord K N) (i : Fin N) (m : ℕ)
    (T : PartialGinibreContour K (W.incomingPhase i) (W.residualLength i m)) :
    PartialColorKMark K (W.incomingPhase i) (W.residualLength i m + 1) ≃
      CornerMark K (W.incomingPhase i) (W.corner i) (W.peaks i m)
        (W.cornerContourEquiv i m T) :=
  closedContourCornerMarkEquiv (W.incomingPhase i) (W.corner i) m (W.residualLength i m)
    (W.cornerContourEquiv i m T) (W.corner_admissible i)
    (W.incomingPhase_lower i) (W.incomingPhase_upper i) rfl (terminal_eligible_iff W i m)

theorem rowClosedMarkEquiv_position (W : HeightWord K N) (i : Fin N) (m : ℕ)
    (T : PartialGinibreContour K (W.incomingPhase i) (W.residualLength i m))
    (p : PartialColorKMark K (W.incomingPhase i) (W.residualLength i m + 1)) :
    cornerMarkPosition K (W.incomingPhase i) (W.corner i) (W.peaks i m)
        (W.cornerContourEquiv i m T) (rowClosedMarkEquiv W i m T p) = p.val.val :=
  closedContourCornerMarkEquiv_position (W.incomingPhase i) (W.corner i) m
    (W.residualLength i m) (W.cornerContourEquiv i m T) (W.corner_admissible i)
    (W.incomingPhase_lower i) (W.incomingPhase_upper i) rfl (terminal_eligible_iff W i m) p

private def markRegrade {phase : ZMod (2 * K)} {c : CornerFactors.Corner}
    {n n' : ℕ} (h : n = n')
    (T : CornerContourAtPeaks K phase c n) (T' : CornerContourAtPeaks K phase c n') :
    CornerMark K phase c n T ≃ CornerMark K phase c n' T' := by
  subst n'
  rcases c with ⟨i, passage⟩
  cases passage with
  | monotone => exact Equiv.refl _
  | lower => exact Equiv.refl _
  | upper => cases n <;> exact Equiv.refl _

private theorem markRegrade_position {phase : ZMod (2 * K)} {c : CornerFactors.Corner}
    {n n' : ℕ} (h : n = n')
    (T : CornerContourAtPeaks K phase c n) (T' : CornerContourAtPeaks K phase c n')
    (p : CornerMark K phase c n T) :
    cornerMarkPosition K phase c n' T' (markRegrade h T T' p) =
      cornerMarkPosition K phase c n T p := by
  subst n'
  rcases c with ⟨i, passage⟩
  cases passage with
  | monotone => rfl
  | lower => rfl
  | upper => cases n <;> rfl

def rowOutputMarkEquiv (W : HeightWord K N) (i : Fin N) (T : RowContour W i) :
    PartialColorKMark K (W.incomingPhase i) (W.residualLength i T.1 + 1) ≃
      CornerMark K (W.incomingPhase i) (W.corner i)
        (rowContourEquiv W i T).1 (rowContourEquiv W i T).2 :=
  (rowClosedMarkEquiv W i T.1 T.2).trans
    (markRegrade (rowContourEquiv_grade W i T).symm _ _)

theorem rowOutputMarkEquiv_position (W : HeightWord K N) (i : Fin N) (T : RowContour W i)
    (p : PartialColorKMark K (W.incomingPhase i) (W.residualLength i T.1 + 1)) :
    cornerMarkPosition K (W.incomingPhase i) (W.corner i)
        (rowContourEquiv W i T).1 (rowContourEquiv W i T).2
        (rowOutputMarkEquiv W i T p) = p.val.val :=
  (markRegrade_position (rowContourEquiv_grade W i T).symm _ _
    (rowClosedMarkEquiv W i T.1 T.2 p)).trans (rowClosedMarkEquiv_position W i T.1 T.2 p)

def owner (W : HeightWord K N) (τ : Bool) (a : CycleColoredContours.Coordinate N) : Fin (faceCount τ) :=
  faceLabel W τ (W.startEquiv τ a)

def ownerFibreEquiv (W : HeightWord K N) (τ : Bool) (j : Fin (faceCount τ)) :
    {f : (W.orientation τ).StartFlag // faceLabel W τ f = j} ≃
      OwnerFibre (owner W τ) j :=
  (W.startEquiv τ).symm.subtypeEquiv fun f => by
    simp only [owner, Equiv.apply_symm_apply]

/-- A whole-face mark is exactly its actual corner occurrence and local mark. -/
def boundaryMarkEquiv (W : HeightWord K N) (τ : Bool) (T : RowData W)
    (j : Fin (faceCount τ)) :
    OwnedBoundaryMark (W.length τ T.1) (W.phase τ) (faceLabel W τ) j ≃
      (Sigma fun a : OwnerFibre (owner W τ) j =>
        CornerMark K (W.incomingPhase a.val.1) (W.corner a.val.1)
          (rowsEquiv W T a.val).1 (rowsEquiv W T a.val).2) :=
  (ownedBoundaryMarkPositionEquiv (W.length τ T.1) (W.phase τ) (faceLabel W τ) j).trans
    (Equiv.sigmaCongr (ownerFibreEquiv W τ j) fun f =>
      rowOutputMarkEquiv W ((W.startEquiv τ).symm f.val).1
        ⟨T.1 ((W.startEquiv τ).symm f.val), T.2 ((W.startEquiv τ).symm f.val)⟩)

theorem boundaryMarkEquiv_position (W : HeightWord K N) (τ : Bool) (T : RowData W)
    (j : Fin (faceCount τ))
    (p : OwnedBoundaryMark (W.length τ T.1) (W.phase τ) (faceLabel W τ) j) :
    let p' := boundaryMarkEquiv W τ T j p
    cornerMarkPosition K (W.incomingPhase p'.1.val.1) (W.corner p'.1.val.1)
      (rowsEquiv W T p'.1.val).1 (rowsEquiv W T p'.1.val).2 p'.2 = p.val.2.val := by
  exact rowOutputMarkEquiv_position W ((W.startEquiv τ).symm p.val.1).1
    ⟨T.1 ((W.startEquiv τ).symm p.val.1), T.2 ((W.startEquiv τ).symm p.val.1)⟩
    ⟨p.val.2, p.property.2⟩

private def ownerGradeSum {A I : Type*} [Fintype A]
    (owner : A → I) (d : A → ℕ) (i : I) : ℕ :=
  ∑ a : OwnerFibre owner i, d a.val

private theorem natCard_gradedMarks {A I : Type*} [Fintype A]
    (owner : A → I) (phase : A → ZMod (2 * K)) (c : A → CornerFactors.Corner)
    (D : (a : A) → Sigma (CornerContourAtPeaks K (phase a) (c a))) (i : I)
    (hc : ∀ a, CornerFactors.Admissible K (c a)) :
    Nat.card (Sigma fun a : OwnerFibre owner i =>
      CornerMark K (phase a.val) (c a.val) (D a.val).1 (D a.val).2) =
      ownerGradeSum owner (fun a => (D a).1) i := by
  unfold ownerGradeSum
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro a _
  exact natCard_cornerMark K _ _ _ _ (hc a.val)

theorem boundaryPowers_eq_sum_grades (W : HeightWord K N) (τ : Bool) (T : RowData W)
    (j : Fin (faceCount τ)) :
    boundaryPowers W τ T.1 j =
      ownerGradeSum (owner W τ) (fun a => (rowsEquiv W T a).1) j := by
  rw [boundaryPowers, Nat.card_congr (boundaryMarkEquiv W τ T j)]
  exact natCard_gradedMarks (owner W τ) (fun a => W.incomingPhase a.1)
    (fun a => W.corner a.1) (rowsEquiv W T) j (fun a => W.corner_admissible a.1)

abbrev FixedRows (W : HeightWord K N) (τ : Bool) (n : Fin (faceCount τ) → ℕ) :=
  {T : RowData W // boundaryPowers W τ T.1 = n}

def fixedRowsEquivOwned (W : HeightWord K N) (τ : Bool)
    (n : Fin (faceCount τ) → ℕ) :
    FixedRows W τ n ≃
      OwnedContours K (owner W τ) (fun a => W.incomingPhase a.1)
        (fun a => W.corner a.1) n :=
  (rowsEquiv W).subtypeEquiv fun T => by
    constructor
    · intro h j
      change ownerGradeSum (owner W τ) (fun a => (rowsEquiv W T a).1) j = n j
      rw [← boundaryPowers_eq_sum_grades]
      exact congrFun h j
    · intro h
      funext j
      rw [boundaryPowers_eq_sum_grades]
      exact h j

abbrev MarkedFixedRows (W : HeightWord K N) (τ : Bool) (n : Fin (faceCount τ) → ℕ) :=
  Sigma fun T : FixedRows W τ n => Marks W τ T.val.1

def packetAtEquivFixedRows (W : HeightWord K N) (τ : Bool)
    (n : Fin (faceCount τ) → ℕ) : PacketAt W τ n ≃ MarkedFixedRows W τ n where
  toFun P := ⟨⟨⟨P.val.sizes, P.val.contours⟩, by
    funext j
    exact (packet_powers_eq_boundaryPowers P.val j).symm.trans
      (congrFun P.property j)⟩, P.val.marks⟩
  invFun T := ⟨⟨T.1.val.1, T.1.val.2, T.2⟩, by
    funext j
    exact (packet_powers_eq_boundaryPowers (W := W) (τ := τ)
      ⟨T.1.val.1, T.1.val.2, T.2⟩ j).trans
      (congrFun T.1.property j)⟩
  left_inv P := by rcases P with ⟨⟨m, T, p⟩, h⟩; rfl
  right_inv T := by rcases T with ⟨⟨⟨m, T⟩, h⟩, p⟩; rfl

/-- Full packet regrading, with every whole-face mark retained. -/
def packetAtEquivPointedOwned (W : HeightWord K N) (τ : Bool)
    (n : Fin (faceCount τ) → ℕ) :
    PacketAt W τ n ≃
      PointedOwnedContours K (owner W τ) (fun a => W.incomingPhase a.1)
        (fun a => W.corner a.1) n id :=
  (packetAtEquivFixedRows W τ n).trans
    (Equiv.sigmaCongr (fixedRowsEquivOwned W τ n) fun T =>
      Equiv.piCongrRight fun j => boundaryMarkEquiv W τ T.val j)

theorem packetAtEquivPointedOwned_mark_position (W : HeightWord K N) (τ : Bool)
    (n : Fin (faceCount τ) → ℕ) (P : PacketAt W τ n) (j : Fin (faceCount τ)) :
    sideMarkPosition (packetAtEquivPointedOwned W τ n P).1 j
        ((packetAtEquivPointedOwned W τ n P).2 j) = (P.val.marks j).val.2.val :=
  boundaryMarkEquiv_position W τ ⟨P.val.sizes, P.val.contours⟩ j (P.val.marks j)

end
end GinibreProducts.Ribbon.CyclePacketRows
