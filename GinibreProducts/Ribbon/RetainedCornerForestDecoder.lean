import GinibreProducts.Ribbon.OwnedBoundaryDecoding
import GinibreProducts.Ribbon.TraceCornerRowChart
import GinibreProducts.Ribbon.TraceRetainedMarkedCore
import GinibreProducts.Ribbon.OwnedCornerSeries
import GinibreProducts.Ribbon.RibbonContourRowEquiv
import GinibreProducts.Series.FiberAllocations

/-!
# Restoring and counting forests at prescribed retained corners

Each indexed mark belongs to one specified corner of an arbitrary oriented
ribbon. Its allowed positions are restricted to that corner's contour,
including the eligible terminal occurrence. The finite grades count the
top-color occurrences in these same rows.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.RetainedCornerForestDecoder
noncomputable section

open TraceExpansion Series.TreeContour
attribute [local instance] Classical.propDecidable

local instance cornerStartFintype (F : FiniteOrientedRibbon) :
    Fintype F.orientation.StartFlag := Fintype.ofFinite _

/-- Fixing the owner to the corner itself leaves one literal row of positions. -/
private def fixedOwnedMarkEquiv {α : Type*} {K : ℕ} [NeZero K]
    (length : α → ℕ) (phase : α → ZMod (2 * K)) (a : α) :
    SignedPairing.OwnedBoundaryMark length phase (fun x => x) a ≃
      {i : Fin (length a + 1) // phase a + (i.val : ZMod (2 * K)) = (K : ZMod (2 * K))} :=
  (SignedPairing.ownedBoundaryMarkPositionEquiv length phase (fun x => x) a).trans
    (@Equiv.uniqueSigma {x : α // x = a}
      (fun x => {i : Fin (length x.val + 1) //
        phase x.val + (i.val : ZMod (2 * K)) = (K : ZMod (2 * K))}) (Unique.subtypeEq a))

/-- Only the actual face circuits and the indexed retained corners are fixed. -/
structure Frame (F : FiniteOrientedRibbon) (s : ℕ) where
  label : F.orientation.StartFlag → Fin s
  label_next : ∀ a, label (F.orientation.boundaryStep a) = label a
  label_cycle : ∀ a b, label a = label b → F.orientation.boundaryStep.SameCycle a b
  mark : Fin s → F.orientation.StartFlag
  mark_label : ∀ j, label (mark j) = j
  connected : F.graph.Connected

namespace Frame

variable {F : FiniteOrientedRibbon} {s K : ℕ} [NeZero K]
    (A : Frame F s) (D : RibbonColoredContours.LevelData F K)

/-- Identity ownership fixes the precise corner, rather than a reduced side. -/
def decoder (m : F.orientation.StartFlag → ℕ) :
    SignedPairing.OwnedBoundaryDecoder D.corePairing F.orientation.boundaryStep
      (fun a => D.residualLength a (m a)) D.incomingPhase D.coreColor
      (fun a => a) A.mark where
  label := A.label
  label_next := A.label_next
  label_cycle := A.label_cycle
  ownerFace := A.label
  owner_face _ := rfl
  marked_face := A.mark_label
  seam := D.phase_seam m
  terminal := D.terminal_letter m
  core_compatible := D.coreColor_partner
  core_connected := D.corePresentation.incidenceEquiv.connected_map A.connected

end Frame

variable {F : FiniteOrientedRibbon} {s K : ℕ} [NeZero K]

/-- Independent local contours and original marks at the prescribed corners. -/
structure Packet (A : Frame F s) (D : RibbonColoredContours.LevelData F K) where
  periods : F.orientation.StartFlag → ℕ
  contours : D.IndependentContours periods
  marks : SignedPairing.OwnedBoundaryMarkChoices
    (fun a => D.residualLength a (periods a)) D.incomingPhase (fun a => a) A.mark

namespace Packet

variable {A : Frame F s} {D : RibbonColoredContours.LevelData F K} (P : Packet A D)

def data := (A.decoder D P.periods).data P.marks

def powers : Fin s → ℕ := P.data.powers

def chart := (A.decoder D P.periods).chart P.contours P.marks

def matching : Probability.PerfectMatching (MixedTraceSlots K P.powers) :=
  (A.decoder D P.periods).matching P.contours P.marks

theorem powers_pos (j : Fin s) : 0 < P.powers j := P.data.powers_pos j

theorem matching_compatible : WickQuotient.traceColorCompatible K P.powers P.matching :=
  (A.decoder D P.periods).matching_compatible P.contours P.marks

theorem matching_connected : (traceGraph K P.powers P.matching).Connected :=
  (A.decoder D P.periods).matching_connected P.contours P.marks

theorem matching_defect : (traceGraph K P.powers P.matching).defect = F.graph.defect :=
  ((A.decoder D P.periods).matching_defect P.contours P.marks).trans
    D.corePresentation.incidenceEquiv.defect_eq.symm

/-- The owner is the specified retained corner itself. -/
theorem mark_corner (j : Fin s) : (P.marks j).val.1 = A.mark j :=
  (P.marks j).property.1

theorem chart_mark (j : Fin s) : P.chart.slots (P.marks j).val = P.data.markSlot j :=
  (A.decoder D P.periods).chart_mark P.contours P.marks j

theorem chosen_mark_index (j : Fin s) : (P.chart.slots (P.marks j).val).2.val = K := by
  rw [P.chart_mark]
  rfl

theorem chosen_mark_face (j : Fin s) : (P.chart.slots (P.marks j).val).1 = j := by
  rw [P.chart_mark]
  rfl

/-- The two maps preserve the exact local occurrence, including a terminal. -/
def markPositionEquiv (j : Fin s) :
    SignedPairing.OwnedBoundaryMark
        (fun a => D.residualLength a (P.periods a)) D.incomingPhase
        (fun a => a) (A.mark j) ≃
      {i : Fin (D.residualLength (A.mark j) (P.periods (A.mark j)) + 1) //
        D.incomingPhase (A.mark j) + (i.val : ZMod (2 * K)) = (K : ZMod (2 * K))} :=
  fixedOwnedMarkEquiv (fun a => D.residualLength a (P.periods a)) D.incomingPhase (A.mark j)

end Packet

end
end GinibreProducts.Ribbon.RetainedCornerForestDecoder

namespace GinibreProducts.Ribbon.TraceCorePruning
noncomputable section

open TraceExpansion

variable {s K : ℕ} [NeZero K] {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceCorePruning K n M)

/-- The extracted original peak belongs to the marked core corner. -/
theorem expandedPeak_coreMark (hn : ∀ j, 0 < n j) (j : Fin s) :
    (D.expandedPeak hn j).1.val = D.corePeakMark (NeZero.pos K) hn j := by
  have h := D.transport.expansionStartEquiv_ownedStart D.history.contractsDeletedSides
    (D.expandedPeak hn j)
  rw [D.expandedPeak_original hn j] at h
  change D.core.orientation.cornerStartEquiv
    (D.transport.corners (Quotient.mk (traceFlagMap K n M).cornerSetoid
      (D.firstPeakStart hn j).val)) = (D.expandedPeak hn j).1 at h
  have hfirst : Quotient.mk (traceFlagMap K n M).cornerSetoid (D.firstPeakStart hn j).val =
      D.firstPeakCorner hn j :=
    (traceFiniteOrientedRibbon K n M).orientation.cornerStartEquiv.symm_apply_apply _
  have hpeak : D.firstPeakCorner hn j = Quotient.mk (traceFlagMap K n M).cornerSetoid
      (tracePeakMark K n j (NeZero.pos K) (hn j)) :=
    traceLevelKCornerEquiv_zero_eq_tracePeakMark K n M D.compatible j (NeZero.pos K) (hn j)
  rw [hfirst, hpeak] at h
  exact congrArg Subtype.val h.symm

end
end GinibreProducts.Ribbon.TraceCorePruning

namespace GinibreProducts.Ribbon
noncomputable section
open OwnedCornerSeries PowerSeries Series.TreeContour

variable {A J : Type*} [Fintype A] [Fintype J]

/-- Independent corner restorations with labelled points in fixed corners. -/
abbrev FixedCornerPointings (K : ℕ) [NeZero K]
    (phase : A → ZMod (2 * K)) (c : A → CornerFactors.Corner)
    (n : A → ℕ) (markedCorner : J → A) :=
  Sigma fun T : ((a : A) → CornerContourAtPeaks K (phase a) (c a) (n a)) =>
    (j : J) → CornerMark K (phase (markedCorner j)) (c (markedCorner j))
      (n (markedCorner j)) (T (markedCorner j))

instance fixedCornerPointingsFintype (K : ℕ) [NeZero K]
    (phase : A → ZMod (2 * K)) (c : A → CornerFactors.Corner)
    (n : A → ℕ) (markedCorner : J → A) :
    Fintype (FixedCornerPointings K phase c n markedCorner) := by
  classical
  unfold FixedCornerPointings
  infer_instance

/-- Each marked corner contributes its own grade; no whole-side factor
is inserted. This remains valid when different labels share a corner. -/
theorem natCard_fixedCornerPointings (K : ℕ) [NeZero K]
    (phase : A → ZMod (2 * K)) (c : A → CornerFactors.Corner)
    (n : A → ℕ) (markedCorner : J → A)
    (hc : ∀ a, CornerFactors.Admissible K (c a)) :
    Nat.card (FixedCornerPointings K phase c n markedCorner) =
      (∏ j, n (markedCorner j)) *
        ∏ a, coeff (n a) (CornerFactors.sideFactor K X (fussCatalanSeries K) (c a)) := by
  classical
  have hmark (a : A) (T : CornerContourAtPeaks K (phase a) (c a) (n a)) :
      Nat.card (CornerMark K (phase a) (c a) (n a) T) = n a :=
    natCard_cornerMark K _ _ _ _ (hc a)
  unfold FixedCornerPointings
  rw [Nat.card_sigma]
  simp_rw [Nat.card_pi, hmark]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    natCard_cornerContourFamily K phase c n hc, Nat.mul_comm]
  simp only [Nat.cast_id]

end
end GinibreProducts.Ribbon

namespace GinibreProducts.Ribbon.RetainedCornerForestDecoder
noncomputable section
attribute [local instance] Classical.propDecidable

open Series.TreeContour OwnedCornerSeries PowerSeries
open GinibreProducts.Series.GradedFiniteProducts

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
  simp only [natCard_closedPeakMark]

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
    rfl

abbrev MarkedGradedRows (A : Frame F s) (D : RibbonColoredContours.LevelData F K) :=
  Sigma fun G : ∀ a, D.GradedRowContour a =>
    (j : Fin s) → CornerMark K (D.incomingPhase (A.mark j)) (D.corner (A.mark j))
      (G (A.mark j)).1 (G (A.mark j)).2

def rowMarksEquiv (A : Frame F s) (D : RibbonColoredContours.LevelData F K)
    (R : ∀ a, D.RowContour a) (j : Fin s) :
    SignedPairing.OwnedBoundaryMark
      (fun a => D.residualLength a (R a).1) D.incomingPhase (fun a => a) (A.mark j) ≃
        CornerMark K (D.incomingPhase (A.mark j)) (D.corner (A.mark j))
          (D.rowContourEquiv (A.mark j) (R (A.mark j))).1
          (D.rowContourEquiv (A.mark j) (R (A.mark j))).2 :=
  (fixedOwnedMarkEquiv (fun a => D.residualLength a (R a).1) D.incomingPhase (A.mark j)).trans
    (D.rowGradedMarkEquiv (A.mark j) (R (A.mark j)))

def gradedRowsEquivFixedCornerGrades (A : Frame F s)
    (D : RibbonColoredContours.LevelData F K) :
    MarkedGradedRows A D ≃
      (Σ m : F.orientation.StartFlag → ℕ,
        FixedCornerPointings K D.incomingPhase D.corner m A.mark) where
  toFun G := ⟨fun a => (G.1 a).1, ⟨fun a => (G.1 a).2, G.2⟩⟩
  invFun G := ⟨fun a => ⟨G.1 a, G.2.1 a⟩, G.2.2⟩
  left_inv G := by
    rcases G with ⟨G, marks⟩
    rfl
  right_inv G := by rcases G with ⟨m, T, marks⟩; rfl

/-- No side grouping or secondary suppression enters this equivalence. -/
def packetEquivFixedCornerGrades (A : Frame F s)
    (D : RibbonColoredContours.LevelData F K) :
    Packet A D ≃
      (Σ m : F.orientation.StartFlag → ℕ,
        FixedCornerPointings K D.incomingPhase D.corner m A.mark) :=
  (packetEquivMarkedRows A D).trans <|
    (Equiv.sigmaCongr (Equiv.piCongrRight fun a => D.rowContourEquiv a)
      (fun R => Equiv.piCongrRight fun j => rowMarksEquiv A D R j)).trans
        (gradedRowsEquivFixedCornerGrades A D)

@[simp] theorem packetEquivFixedCornerGrades_grade (A : Frame F s)
    (D : RibbonColoredContours.LevelData F K) (P : Packet A D)
    (a : F.orientation.StartFlag) :
    (packetEquivFixedCornerGrades A D P).1 a = Packet.rowGrades P a :=
  D.rowContourEquiv_grade a ⟨P.periods a, P.contours a⟩

theorem packetEquivFixedCornerGrades_face (A : Frame F s)
    (D : RibbonColoredContours.LevelData F K) (P : Packet A D) (j : Fin s) :
    (∑ a : {a : F.orientation.StartFlag // A.label a = j},
      (packetEquivFixedCornerGrades A D P).1 a.val) = P.powers j := by
  simp only [packetEquivFixedCornerGrades_grade]
  exact (Packet.powers_eq_sum_rowGrades P j).symm

/-- The finite corner-grade lattice for the original prescribed trace powers. -/
abbrev CornerGrades (A : Frame F s) (n : Fin s → ℕ) := FiberAllocation A.label n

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
      rw [funext_iff]
      simp only [packetEquivFixedCornerGrades_face A D P])).trans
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
