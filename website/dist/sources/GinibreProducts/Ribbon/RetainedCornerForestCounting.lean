import GinibreProducts.Ribbon.RetainedCornerForestDecoder
import GinibreProducts.Ribbon.FixedCornerPointings
import GinibreProducts.Ribbon.RibbonContourRowEquiv

/-!
# Exact counts with every retained marked corner fixed

These are arbitrary oriented ribbons, including marked bivalent vertices.
Each mark stays in its specified corner and retains its literal position.
Grading by corner peaks is finite at every prescribed face power vector.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.RetainedCornerForestDecoder
noncomputable section
attribute [local instance] Classical.propDecidable

open Series.TreeContour OwnedCornerSeries PowerSeries

local instance startFintype (F : FiniteOrientedRibbon) :
    Fintype F.orientation.StartFlag := Fintype.ofFinite _

variable {F : FiniteOrientedRibbon} {s K : ℕ} [NeZero K]

abbrev PacketAt (A : Frame F s) (D : RibbonColoredContours.LevelData F K)
    (n : Fin s → ℕ) := {P : Packet A D // P.powers = n}

namespace Packet

variable {A : Frame F s} {D : RibbonColoredContours.LevelData F K} (P : Packet A D)

def rowGrades (a : F.orientation.StartFlag) : ℕ := D.peaks a (P.periods a)

/-- The actual global top occurrences split into their prescribed corner rows. -/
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

theorem natCard_closedPeakMark (a : F.orientation.StartFlag) :
    Nat.card (D.ClosedPeakMark a (P.periods a)) = rowGrades P a := by
  rw [Nat.card_congr (D.rowClosedMarkEquiv a (P.periods a) (P.contours a))]
  exact natCard_cornerMark K (D.incomingPhase a) (D.corner a)
    (D.peaks a (P.periods a)) (D.cornerContourEquiv a (P.periods a) (P.contours a))
    (D.corner_admissible a)

theorem powers_eq_sum_rowGrades (j : Fin s) :
    P.powers j =
      ∑ a : {a : F.orientation.StartFlag // A.label a = j}, rowGrades P a.val := by
  change Nat.card {x : P.data.Face j //
    P.data.facePhase j x = (K : ZMod (2 * K))} = _
  rw [Nat.card_congr (facePeakEquivRows P j), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro a _
  exact natCard_closedPeakMark P a.val

end Packet

abbrev MarkedRows (A : Frame F s) (D : RibbonColoredContours.LevelData F K) :=
  Sigma fun R : ∀ a, D.RowContour a =>
    SignedPairing.OwnedBoundaryMarkChoices
      (fun a => D.residualLength a (R a).1) D.incomingPhase (fun a => a) A.mark

def packetEquivMarkedRows (A : Frame F s) (D : RibbonColoredContours.LevelData F K) :
    Packet A D ≃ MarkedRows A D where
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

abbrev MarkedGradedRows (A : Frame F s) (D : RibbonColoredContours.LevelData F K) :=
  Sigma fun G : ∀ a, D.GradedRowContour a =>
    (j : Fin s) → CornerMark K (D.incomingPhase (A.mark j)) (D.corner (A.mark j))
      (G (A.mark j)).1 (G (A.mark j)).2

/-- Identity ownership is an occurrence-level restriction to one corner. -/
def preciseMarkPositionEquiv (A : Frame F s) (D : RibbonColoredContours.LevelData F K)
    (R : ∀ a, D.RowContour a) (j : Fin s) :
    SignedPairing.OwnedBoundaryMark
      (fun a => D.residualLength a (R a).1) D.incomingPhase (fun a => a) (A.mark j) ≃
        D.ClosedPeakMark (A.mark j) (R (A.mark j)).1 where
  toFun x := by
    rcases x with ⟨⟨a, i⟩, ha, hi⟩
    change a = A.mark j at ha
    subst a
    exact ⟨i, hi⟩
  invFun i := ⟨⟨A.mark j, i.val⟩, rfl, i.property⟩
  left_inv x := by
    rcases x with ⟨⟨a, i⟩, ha, hi⟩
    change a = A.mark j at ha
    subst a
    rfl
  right_inv _ := rfl

theorem preciseMarkPositionEquiv_position (A : Frame F s)
    (D : RibbonColoredContours.LevelData F K) (R : ∀ a, D.RowContour a)
    (j : Fin s)
    (p : SignedPairing.OwnedBoundaryMark
      (fun a => D.residualLength a (R a).1) D.incomingPhase (fun a => a) (A.mark j)) :
    (preciseMarkPositionEquiv A D R j p).val.val = p.val.2.val := by
  rcases p with ⟨⟨a, i⟩, ha, hi⟩
  change a = A.mark j at ha
  subst a
  rfl

def rowMarksEquiv (A : Frame F s) (D : RibbonColoredContours.LevelData F K)
    (R : ∀ a, D.RowContour a) (j : Fin s) :
    SignedPairing.OwnedBoundaryMark
      (fun a => D.residualLength a (R a).1) D.incomingPhase (fun a => a) (A.mark j) ≃
        CornerMark K (D.incomingPhase (A.mark j)) (D.corner (A.mark j))
          (D.rowContourEquiv (A.mark j) (R (A.mark j))).1
          (D.rowContourEquiv (A.mark j) (R (A.mark j))).2 :=
  (preciseMarkPositionEquiv A D R j).trans
    (D.rowGradedMarkEquiv (A.mark j) (R (A.mark j)))

theorem rowMarksEquiv_position (A : Frame F s)
    (D : RibbonColoredContours.LevelData F K) (R : ∀ a, D.RowContour a)
    (j : Fin s)
    (p : SignedPairing.OwnedBoundaryMark
      (fun a => D.residualLength a (R a).1) D.incomingPhase (fun a => a) (A.mark j)) :
    cornerMarkPosition K (D.incomingPhase (A.mark j)) (D.corner (A.mark j))
      (D.rowContourEquiv (A.mark j) (R (A.mark j))).1
      (D.rowContourEquiv (A.mark j) (R (A.mark j))).2
      (rowMarksEquiv A D R j p) = p.val.2.val :=
  (D.rowGradedMarkEquiv_position (A.mark j) (R (A.mark j))
    (preciseMarkPositionEquiv A D R j p)).trans
    (preciseMarkPositionEquiv_position A D R j p)

def markedRowsEquivGraded (A : Frame F s) (D : RibbonColoredContours.LevelData F K) :
    MarkedRows A D ≃ MarkedGradedRows A D :=
  Equiv.sigmaCongr (Equiv.piCongrRight fun a => D.rowContourEquiv a)
    (fun R => Equiv.piCongrRight fun j => rowMarksEquiv A D R j)

def gradedRowsEquivFixedCornerGrades (A : Frame F s)
    (D : RibbonColoredContours.LevelData F K) :
    MarkedGradedRows A D ≃
      (Σ m : F.orientation.StartFlag → ℕ,
        FixedCornerPointings K D.incomingPhase D.corner m A.mark) where
  toFun G := ⟨fun a => (G.1 a).1, ⟨fun a => (G.1 a).2, G.2⟩⟩
  invFun G := ⟨fun a => ⟨G.1 a, G.2.1 a⟩, G.2.2⟩
  left_inv G := by
    rcases G with ⟨G, marks⟩
    have hG : (fun a => (⟨(G a).1, (G a).2⟩ : D.GradedRowContour a)) = G := by
      funext a
      cases G a
      rfl
    exact Sigma.ext hG HEq.rfl
  right_inv G := by rcases G with ⟨m, T, marks⟩; rfl

/-- No side grouping or secondary suppression enters this equivalence. -/
def packetEquivFixedCornerGrades (A : Frame F s)
    (D : RibbonColoredContours.LevelData F K) :
    Packet A D ≃
      (Σ m : F.orientation.StartFlag → ℕ,
        FixedCornerPointings K D.incomingPhase D.corner m A.mark) :=
  (packetEquivMarkedRows A D).trans
    ((markedRowsEquivGraded A D).trans (gradedRowsEquivFixedCornerGrades A D))

@[simp] theorem packetEquivFixedCornerGrades_grade (A : Frame F s)
    (D : RibbonColoredContours.LevelData F K) (P : Packet A D)
    (a : F.orientation.StartFlag) :
    (packetEquivFixedCornerGrades A D P).1 a = Packet.rowGrades P a :=
  D.rowContourEquiv_grade a ⟨P.periods a, P.contours a⟩

theorem packetEquivFixedCornerGrades_position (A : Frame F s)
    (D : RibbonColoredContours.LevelData F K) (P : Packet A D) (j : Fin s) :
    cornerMarkPosition K (D.incomingPhase (A.mark j)) (D.corner (A.mark j))
      ((packetEquivFixedCornerGrades A D P).1 (A.mark j))
      ((packetEquivFixedCornerGrades A D P).2.1 (A.mark j))
      ((packetEquivFixedCornerGrades A D P).2.2 j) = (P.marks j).val.2.val :=
  rowMarksEquiv_position A D (fun a => ⟨P.periods a, P.contours a⟩) j (P.marks j)

theorem packetEquivFixedCornerGrades_face (A : Frame F s)
    (D : RibbonColoredContours.LevelData F K) (P : Packet A D) (j : Fin s) :
    (∑ a : {a : F.orientation.StartFlag // A.label a = j},
      (packetEquivFixedCornerGrades A D P).1 a.val) = P.powers j := by
  simp only [packetEquivFixedCornerGrades_grade]
  exact (Packet.powers_eq_sum_rowGrades P j).symm

/-- The finite corner-grade lattice for the original prescribed trace powers. -/
def CornerGrades (A : Frame F s) (n : Fin s → ℕ) :=
  {m : F.orientation.StartFlag → ℕ //
    ∀ j, (∑ a : {a : F.orientation.StartFlag // A.label a = j}, m a.val) = n j}

theorem cornerGrade_le (A : Frame F s) (n : Fin s → ℕ) (m : CornerGrades A n)
    (a : F.orientation.StartFlag) : m.val a ≤ n (A.label a) := by
  calc
    m.val a ≤ ∑ b : {b : F.orientation.StartFlag // A.label b = A.label a}, m.val b.val :=
      Finset.single_le_sum (fun b _ => Nat.zero_le (m.val b.val))
        (Finset.mem_univ (⟨a, rfl⟩ : {b : F.orientation.StartFlag // A.label b = A.label a}))
    _ = _ := m.property (A.label a)

instance cornerGradesFinite (A : Frame F s) (n : Fin s → ℕ) :
    Finite (CornerGrades A n) := by
  let f : CornerGrades A n → ((a : F.orientation.StartFlag) → Fin (n (A.label a) + 1)) :=
    fun m a => ⟨m.val a, Nat.lt_succ_iff.mpr (cornerGrade_le A n m a)⟩
  exact Finite.of_injective f (by
    intro m₁ m₂ h
    apply Subtype.ext
    funext a
    exact congrArg Fin.val (congrFun h a))

instance cornerGradesFintype (A : Frame F s) (n : Fin s → ℕ) :
    Fintype (CornerGrades A n) := Fintype.ofFinite _

def packetAtEquivCornerGrades (A : Frame F s)
    (D : RibbonColoredContours.LevelData F K) (n : Fin s → ℕ) :
    PacketAt A D n ≃
      (Σ m : CornerGrades A n,
        FixedCornerPointings K D.incomingPhase D.corner m.val A.mark) :=
  ((packetEquivFixedCornerGrades A D).subtypeEquiv
    (p := fun P => P.powers = n)
    (q := fun T => ∀ j,
      (∑ a : {a : F.orientation.StartFlag // A.label a = j}, T.1 a.val) = n j)
    (fun P => by
      constructor
      · intro h j
        exact (packetEquivFixedCornerGrades_face A D P j).trans (congrFun h j)
      · intro h
        funext j
        exact (packetEquivFixedCornerGrades_face A D P j).symm.trans (h j))).trans
    (Equiv.subtypeSigmaEquiv
      (fun m => FixedCornerPointings K D.incomingPhase D.corner m A.mark)
      (fun m => ∀ j,
        (∑ a : {a : F.orientation.StartFlag // A.label a = j}, m a.val) = n j))

instance packetAtFinite (A : Frame F s) (D : RibbonColoredContours.LevelData F K)
    (n : Fin s → ℕ) : Finite (PacketAt A D n) :=
  Finite.of_equiv
    (Σ m : CornerGrades A n,
      FixedCornerPointings K D.incomingPhase D.corner m.val A.mark)
    (packetAtEquivCornerGrades A D n).symm

/-- Fixed marked corners supply their own grades, never whole-side grades. -/
theorem natCard_packetAt (A : Frame F s) (D : RibbonColoredContours.LevelData F K)
    (n : Fin s → ℕ) :
    Nat.card (PacketAt A D n) =
      ∑ m : CornerGrades A n,
        (∏ j : Fin s, m.val (A.mark j)) *
          ∏ a : F.orientation.StartFlag,
            coeff (m.val a) (CornerFactors.sideFactor K X (fussCatalanSeries K) (D.corner a)) := by
  rw [Nat.card_congr (packetAtEquivCornerGrades A D n), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro m _
  exact natCard_fixedCornerPointings K D.incomingPhase D.corner m.val A.mark D.corner_admissible

end
end GinibreProducts.Ribbon.RetainedCornerForestDecoder
