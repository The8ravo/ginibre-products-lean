import GinibreProducts.Ribbon.SuppressedForestDecoder
import GinibreProducts.Ribbon.RibbonContourRowEquiv
import GinibreProducts.Estimates.FaceLattice

/-!
# Actual suppressed forest packets grouped by their side owners

The decoder power counts its literal phase-K positions.  Splitting those
positions into closed rows gives the sum of the actual row peak grades.
Grouping the rows by the suppression owner then gives the literal side
counts.  A marked row retains its original corner and finite position.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.SuppressedForestGrading
noncomputable section
attribute [local instance] Classical.propDecidable

open Series.TreeContour SuppressedForestDecoder ActualMapClass
open Limits.ActualModerateGraphSum OwnedCornerSeries Estimates

/-- Use the same finite row enumeration throughout the grouping formulas. -/
abbrev startFintype (F : FiniteOrientedRibbon) : Fintype F.orientation.StartFlag :=
  Fintype.ofFinite _

attribute [local instance] startFintype

variable {E s V K : ℕ} [NeZero K] {q : Classes E s V}
    {F : FiniteOrientedRibbon}

-- OwnedCornerSeries uses the classical equality test on its generic
-- owner type.  Keep that same test for the concrete side subtype sums.
local instance sideSlotDecidableEq (d : Fin s → ℕ) : DecidableEq (FaceSide d) :=
  Classical.decEq _

/-- The actual rows over one face, indexed instead by their side owner. -/
def faceOwnerRowEquiv (A : Frame q F) (j : Fin s) :
    (Σ i : Option (Fin ((markedSideData q).d j)),
      OwnerFibre A.owner ⟨j, i⟩) ≃ {a : F.orientation.StartFlag // A.label a = j} :=
  Equiv.ofBijective
    (fun t => ⟨t.2.val,
      (A.owner_face t.2.val).symm.trans (congrArg Sigma.fst t.2.property)⟩)
    ⟨by
      rintro ⟨i, ⟨a, ha⟩⟩ ⟨k, ⟨b, hb⟩⟩ h
      have hab : a = b := congrArg Subtype.val h
      subst b
      have hik : i = k := eq_of_heq (Sigma.mk.inj_iff.mp (ha.symm.trans hb)).2
      subst k
      rfl,
    by
      rintro ⟨a, ha⟩
      rcases howner : A.owner a with ⟨f, i⟩
      have hf : f = j := by
        simpa only [howner] using (A.owner_face a).trans ha
      subst f
      exact ⟨⟨i, ⟨a, howner⟩⟩, rfl⟩⟩

/-- Regrouping uses only the proved same-face property of the actual owner. -/
theorem sum_owner_rows (A : Frame q F) (g : F.orientation.StartFlag → ℕ)
    (j : Fin s) :
    (∑ i : Option (Fin ((markedSideData q).d j)),
      ∑ a : OwnerFibre A.owner ⟨j, i⟩, g a.val) =
        ∑ a : {a : F.orientation.StartFlag // A.label a = j}, g a.val := by
  calc
    _ = ∑ t : (Σ i : Option (Fin ((markedSideData q).d j)),
        OwnerFibre A.owner ⟨j, i⟩), g t.2.val :=
      (Fintype.sum_sigma (fun t : (Σ i : Option (Fin ((markedSideData q).d j)),
        OwnerFibre A.owner ⟨j, i⟩) => g t.2.val)).symm
    _ = _ := Fintype.sum_equiv (faceOwnerRowEquiv A j) _ _ (fun _ => rfl)

namespace Packet

variable {A : Frame q F} {D : RibbonColoredContours.LevelData F K}
    (P : SuppressedForestDecoder.Packet A D)

def rowGrades (a : F.orientation.StartFlag) : ℕ := D.peaks a (P.periods a)

def sideGrades (b : FaceSide (markedSideData q).d) : ℕ :=
  ∑ a : OwnerFibre A.owner b, rowGrades P a.val

/-- Each actual top occurrence belongs to precisely one closed contour row. -/
def facePeakEquivRows (j : Fin s) :
    {x : P.data.Face j // P.data.facePhase j x = (K : ZMod (2 * K))} ≃
      (Σ a : {a : F.orientation.StartFlag // A.label a = j},
        D.ClosedPeakMark a.val (P.periods a.val)) where
  toFun x := ⟨⟨x.val.val.1, x.val.property⟩, ⟨x.val.val.2, x.property⟩⟩
  invFun x := ⟨⟨⟨x.1.val, x.2.val⟩, x.1.property⟩, x.2.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv x := by
    rcases x with ⟨⟨a, ha⟩, ⟨i, hi⟩⟩
    rfl

/-- The count of eligible closed-row positions is derived from the local
position-preserving row equivalence, including the upper terminal. -/
theorem natCard_closedPeakMark (a : F.orientation.StartFlag) :
    Nat.card (D.ClosedPeakMark a (P.periods a)) = rowGrades P a := by
  rw [Nat.card_congr (D.rowClosedMarkEquiv a (P.periods a) (P.contours a))]
  exact natCard_cornerMark K (D.incomingPhase a) (D.corner a)
    (D.peaks a (P.periods a)) (D.cornerContourEquiv a (P.periods a) (P.contours a))
    (D.corner_admissible a)

/-- Decoder powers are sums of the actual row grades, with no grading
identity supplied as an input. -/
theorem powers_eq_sum_rowGrades (j : Fin s) :
    P.powers j =
      ∑ a : {a : F.orientation.StartFlag // A.label a = j}, rowGrades P a.val := by
  change Nat.card {x : P.data.Face j //
    P.data.facePhase j x = (K : ZMod (2 * K))} = _
  rw [Nat.card_congr (facePeakEquivRows P j), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro a _
  exact natCard_closedPeakMark P a.val

theorem face_sum_sideGrades (j : Fin s) :
    (∑ i : Option (Fin ((markedSideData q).d j)), sideGrades P ⟨j, i⟩) =
      P.powers j := by
  exact (sum_owner_rows A (rowGrades P) j).trans (powers_eq_sum_rowGrades P j).symm

/-- The side-count fibre is obtained from the packet, not prescribed. -/
def literalSideCounts : LiteralSideCounts (markedSideData q).d P.powers :=
  ⟨sideGrades P, face_sum_sideGrades P⟩

end Packet

/-- A packet written as its actual period-graded rows and original marks. -/
abbrev MarkedRows (A : Frame q F) (D : RibbonColoredContours.LevelData F K) :=
  Sigma fun R : ∀ a, D.RowContour a =>
    SignedPairing.OwnedBoundaryMarkChoices
      (fun a => D.residualLength a (R a).1) D.incomingPhase A.owner A.marked

def packetEquivMarkedRows (A : Frame q F) (D : RibbonColoredContours.LevelData F K) :
    SuppressedForestDecoder.Packet A D ≃ MarkedRows A D where
  toFun P := ⟨fun a => ⟨P.periods a, P.contours a⟩, P.marks⟩
  invFun R := ⟨fun a => (R.1 a).1, fun a => (R.1 a).2, R.2⟩
  left_inv P := by cases P; rfl
  right_inv R := by
    rcases R with ⟨R, marks⟩
    have hR : (fun a => (⟨(R a).1, (R a).2⟩ : D.RowContour a)) = R := by
      funext a
      cases R a
      rfl
    exact Sigma.ext hR HEq.rfl

abbrev GradedMark (A : Frame q F) (D : RibbonColoredContours.LevelData F K)
    (G : ∀ a, D.GradedRowContour a) (b : FaceSide (markedSideData q).d) :=
  Sigma fun a : OwnerFibre A.owner b =>
    CornerMark K (D.incomingPhase a.val) (D.corner a.val) (G a.val).1 (G a.val).2

abbrev MarkedGradedRows (A : Frame q F) (D : RibbonColoredContours.LevelData F K) :=
  Sigma fun G : ∀ a, D.GradedRowContour a => ∀ j : Fin s, GradedMark A D G (A.marked j)

/-- Owner restriction keeps the very same row and local finite position. -/
def rowMarksEquiv (A : Frame q F) (D : RibbonColoredContours.LevelData F K)
    (R : ∀ a, D.RowContour a) (j : Fin s) :
    SignedPairing.OwnedBoundaryMark
      (fun a => D.residualLength a (R a).1) D.incomingPhase A.owner (A.marked j) ≃
        GradedMark A D (fun a => D.rowContourEquiv a (R a)) (A.marked j) :=
  (SignedPairing.ownedBoundaryMarkPositionEquiv
    (fun a => D.residualLength a (R a).1) D.incomingPhase A.owner (A.marked j)).trans
      (Equiv.sigmaCongrRight fun a => D.rowGradedMarkEquiv a.val (R a.val))

@[simp] theorem rowMarksEquiv_corner (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) (R : ∀ a, D.RowContour a) (j : Fin s)
    (p : SignedPairing.OwnedBoundaryMark
      (fun a => D.residualLength a (R a).1) D.incomingPhase A.owner (A.marked j)) :
    (rowMarksEquiv A D R j p).1.val = p.val.1 := rfl

theorem rowMarksEquiv_position (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) (R : ∀ a, D.RowContour a) (j : Fin s)
    (p : SignedPairing.OwnedBoundaryMark
      (fun a => D.residualLength a (R a).1) D.incomingPhase A.owner (A.marked j)) :
    cornerMarkPosition K (D.incomingPhase (rowMarksEquiv A D R j p).1.val)
      (D.corner (rowMarksEquiv A D R j p).1.val)
      (D.rowContourEquiv (rowMarksEquiv A D R j p).1.val
        (R (rowMarksEquiv A D R j p).1.val)).1
      (D.rowContourEquiv (rowMarksEquiv A D R j p).1.val
        (R (rowMarksEquiv A D R j p).1.val)).2
      (rowMarksEquiv A D R j p).2 = p.val.2.val :=
  D.rowGradedMarkEquiv_position p.val.1 (R p.val.1) ⟨p.val.2, p.property.2⟩

def markedRowsEquivGraded (A : Frame q F) (D : RibbonColoredContours.LevelData F K) :
    MarkedRows A D ≃ MarkedGradedRows A D :=
  Equiv.sigmaCongr (Equiv.piCongrRight fun a => D.rowContourEquiv a)
    (fun R => Equiv.piCongrRight fun j => rowMarksEquiv A D R j)

/-- Recording each owner total is an invertible regrouping of the same rows. -/
def markedGradedRowsEquivOwned (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) :
    MarkedGradedRows A D ≃
      (Σ m : FaceSide (markedSideData q).d → ℕ,
        PointedOwnedContours K A.owner D.incomingPhase D.corner m A.marked) where
  toFun G := ⟨fun b => ∑ a : OwnerFibre A.owner b, (G.1 a.val).1,
    ⟨⟨G.1, fun _ => rfl⟩, G.2⟩⟩
  invFun G := ⟨G.2.1.val, G.2.2⟩
  left_inv G := by cases G; rfl
  right_inv G := by
    rcases G with ⟨m, ⟨⟨G, hG⟩, marks⟩⟩
    have hm : (fun b => ∑ a : OwnerFibre A.owner b, (G a.val).1) = m := funext hG
    cases hm
    rfl

/-- The unrestricted packet equivalence retains all actual row matchings,
owner totals, original marked corners and local finite positions. -/
def packetEquivPointedOwnedTotals (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) :
    SuppressedForestDecoder.Packet A D ≃
      (Σ m : FaceSide (markedSideData q).d → ℕ,
        PointedOwnedContours K A.owner D.incomingPhase D.corner m A.marked) :=
  (packetEquivMarkedRows A D).trans
    ((markedRowsEquivGraded A D).trans (markedGradedRowsEquivOwned A D))

@[simp] theorem packetEquivPointedOwnedTotals_grade (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) (P : SuppressedForestDecoder.Packet A D)
    (a : F.orientation.StartFlag) :
    (((packetEquivPointedOwnedTotals A D P).2.1.val a).1) =
      Packet.rowGrades P a :=
  D.rowContourEquiv_grade a ⟨P.periods a, P.contours a⟩

theorem packetEquivPointedOwnedTotals_matching (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) (P : SuppressedForestDecoder.Packet A D)
    (a : F.orientation.StartFlag) :
    HEq (cornerContourMatching K (D.incomingPhase a) (D.corner a)
      ((packetEquivPointedOwnedTotals A D P).2.1.val a).1
      ((packetEquivPointedOwnedTotals A D P).2.1.val a).2) (P.contours a).val :=
  D.rowContourEquiv_matching a ⟨P.periods a, P.contours a⟩

@[simp] theorem packetEquivPointedOwnedTotals_corner (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) (P : SuppressedForestDecoder.Packet A D)
    (j : Fin s) :
    ((packetEquivPointedOwnedTotals A D P).2.2 j).1.val = (P.marks j).val.1 := rfl

theorem packetEquivPointedOwnedTotals_position (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) (P : SuppressedForestDecoder.Packet A D)
    (j : Fin s) :
    sideMarkPosition (packetEquivPointedOwnedTotals A D P).2.1 (A.marked j)
      ((packetEquivPointedOwnedTotals A D P).2.2 j) = (P.marks j).val.2.val :=
  rowMarksEquiv_position A D (fun a => ⟨P.periods a, P.contours a⟩) j (P.marks j)

theorem packetEquivPointedOwnedTotals_counts (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) (P : SuppressedForestDecoder.Packet A D) :
    (packetEquivPointedOwnedTotals A D P).1 = Packet.sideGrades P := by
  funext b
  change (∑ a : OwnerFibre A.owner b,
    (D.rowContourEquiv a.val ⟨P.periods a.val, P.contours a.val⟩).1) = _
  apply Finset.sum_congr rfl
  intro a _
  exact D.rowContourEquiv_grade a.val ⟨P.periods a.val, P.contours a.val⟩

theorem packetEquivPointedOwnedTotals_face (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) (P : SuppressedForestDecoder.Packet A D)
    (j : Fin s) :
    (∑ i : Option (Fin ((markedSideData q).d j)),
      (packetEquivPointedOwnedTotals A D P).1 ⟨j, i⟩) = P.powers j := by
  rw [packetEquivPointedOwnedTotals_counts]
  exact Packet.face_sum_sideGrades P j

/-- A fixed original power vector is exactly the literal side-count fibre
of the actual owner-grouped pointed corner contours. -/
def packetAtEquivPointedOwnedContours (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) (n : Fin s → ℕ) :
    PacketAt A D n ≃
      (Σ m : LiteralSideCounts (markedSideData q).d n,
        PointedOwnedContours K A.owner D.incomingPhase D.corner m.val A.marked) :=
  ((packetEquivPointedOwnedTotals A D).subtypeEquiv
    (p := fun P => P.powers = n)
    (q := fun T => ∀ j,
      (∑ i : Option (Fin ((markedSideData q).d j)), T.1 ⟨j, i⟩) = n j)
    (fun P => by
    constructor
    · intro h j
      exact (packetEquivPointedOwnedTotals_face A D P j).trans (congrFun h j)
    · intro h
      funext j
      exact (packetEquivPointedOwnedTotals_face A D P j).symm.trans (h j))).trans
    (Equiv.subtypeSigmaEquiv
      (fun m => PointedOwnedContours K A.owner D.incomingPhase D.corner m A.marked)
      (fun m => ∀ j, (∑ i : Option (Fin ((markedSideData q).d j)), m ⟨j, i⟩) = n j))

@[simp] theorem packetAtEquivPointedOwnedContours_grade (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) (n : Fin s → ℕ) (P : PacketAt A D n)
    (a : F.orientation.StartFlag) :
    (((packetAtEquivPointedOwnedContours A D n P).2.1.val a).1) =
      Packet.rowGrades P.val a :=
  packetEquivPointedOwnedTotals_grade A D P.val a

theorem packetAtEquivPointedOwnedContours_matching (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) (n : Fin s → ℕ) (P : PacketAt A D n)
    (a : F.orientation.StartFlag) :
    HEq (cornerContourMatching K (D.incomingPhase a) (D.corner a)
      ((packetAtEquivPointedOwnedContours A D n P).2.1.val a).1
      ((packetAtEquivPointedOwnedContours A D n P).2.1.val a).2) (P.val.contours a).val :=
  packetEquivPointedOwnedTotals_matching A D P.val a

@[simp] theorem packetAtEquivPointedOwnedContours_counts (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) (n : Fin s → ℕ) (P : PacketAt A D n) :
    (packetAtEquivPointedOwnedContours A D n P).1.val = Packet.sideGrades P.val :=
  packetEquivPointedOwnedTotals_counts A D P.val

@[simp] theorem packetAtEquivPointedOwnedContours_corner (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) (n : Fin s → ℕ) (P : PacketAt A D n)
    (j : Fin s) :
    ((packetAtEquivPointedOwnedContours A D n P).2.2 j).1.val =
      (P.val.marks j).val.1 := rfl

theorem packetAtEquivPointedOwnedContours_position (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) (n : Fin s → ℕ) (P : PacketAt A D n)
    (j : Fin s) :
    sideMarkPosition (packetAtEquivPointedOwnedContours A D n P).2.1 (A.marked j)
      ((packetAtEquivPointedOwnedContours A D n P).2.2 j) =
        (P.val.marks j).val.2.val :=
  packetEquivPointedOwnedTotals_position A D P.val j

theorem packetAtEquivPointedOwnedContours_symm_corner (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) (n : Fin s → ℕ)
    (T : Σ m : LiteralSideCounts (markedSideData q).d n,
      PointedOwnedContours K A.owner D.incomingPhase D.corner m.val A.marked)
    (j : Fin s) :
    (((packetAtEquivPointedOwnedContours A D n).symm T).val.marks j).val.1 =
      (T.2.2 j).1.val := by
  have h := packetAtEquivPointedOwnedContours_corner A D n
    ((packetAtEquivPointedOwnedContours A D n).symm T) j
  have he := congrArg (fun U : Σ m : LiteralSideCounts (markedSideData q).d n,
    PointedOwnedContours K A.owner D.incomingPhase D.corner m.val A.marked =>
      (U.2.2 j).1.val) ((packetAtEquivPointedOwnedContours A D n).apply_symm_apply T)
  exact h.symm.trans he

theorem packetAtEquivPointedOwnedContours_symm_position (A : Frame q F)
    (D : RibbonColoredContours.LevelData F K) (n : Fin s → ℕ)
    (T : Σ m : LiteralSideCounts (markedSideData q).d n,
      PointedOwnedContours K A.owner D.incomingPhase D.corner m.val A.marked)
    (j : Fin s) :
    (((packetAtEquivPointedOwnedContours A D n).symm T).val.marks j).val.2.val =
      sideMarkPosition T.2.1 (A.marked j) (T.2.2 j) := by
  have h := packetAtEquivPointedOwnedContours_position A D n
    ((packetAtEquivPointedOwnedContours A D n).symm T) j
  have he := congrArg (fun U : Σ m : LiteralSideCounts (markedSideData q).d n,
    PointedOwnedContours K A.owner D.incomingPhase D.corner m.val A.marked =>
      sideMarkPosition U.2.1 (A.marked j) (U.2.2 j))
    ((packetAtEquivPointedOwnedContours A D n).apply_symm_apply T)
  exact h.symm.trans he

end
end GinibreProducts.Ribbon.SuppressedForestGrading
