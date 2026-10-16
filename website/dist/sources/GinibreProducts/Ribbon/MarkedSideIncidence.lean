import GinibreProducts.Decorations.GraphFaceCoefficientEnvelope
import GinibreProducts.Decorations.PairEndpoints
import GinibreProducts.Decorations.VertexCorners
import GinibreProducts.Ribbon.OrientedCorners
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Actual marked face-side coordinates

The side coordinates are the original quotient classes of raw flags.  The
two Boolean coordinates of a partner orbit enumerate its two side classes,
including twisted strips and loops.  Within each marked face the marked
side is `none`; all remaining original sides receive finite coordinates.
Following-side ownership supplies the compatible retained corner chart.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.MarkedSideIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable {Dart : Type} (P : VertexPresentation.Data Dart)

/-- The two side occurrences over an actual partner orbit. -/
def sideOfPair (p : P.Pair × Bool) : P.flagMap.Side :=
  Quotient.mk P.flagMap.sideSetoid (P.pairRep p.1, p.2)

theorem sideOfPair_injective : Function.Injective (sideOfPair P) := by
  rintro ⟨e, a⟩ ⟨f, b⟩ h
  have hr := Quotient.exact h
  change (P.pairRep e, a) = (P.pairRep f, b) ∨
    P.edgeMove (P.pairRep e, a) = (P.pairRep f, b) at hr
  rcases hr with hr | hr
  · have hef : e = f := by
      simpa only [VertexPresentation.Data.pairOfDart_pairRep] using
        congrArg P.pairOfDart (congrArg Prod.fst hr)
    have hab : a = b := congrArg (fun z : Dart × Bool => z.2) hr
    exact Prod.ext hef hab
  · have hrep : P.partner (P.pairRep e) = P.pairRep f := congrArg Prod.fst hr
    have hef : e = f := by
      simpa only [VertexPresentation.Data.pairOfDart_partner,
        VertexPresentation.Data.pairOfDart_pairRep] using congrArg P.pairOfDart hrep
    subst f
    exact False.elim (P.partner_free (P.pairRep e) hrep)

theorem sideOfPair_surjective : Function.Surjective (sideOfPair P) := by
  intro q
  refine Quotient.inductionOn q ?_
  rintro ⟨d, b⟩
  obtain ⟨⟨e, a⟩, hd⟩ := P.pairEndpoint_surjective d
  cases a with
  | false =>
      refine ⟨(e, b), ?_⟩
      change P.pairRep e = d at hd
      subst d
      rfl
  | true =>
      refine ⟨(e, Bool.xor b (P.twist (P.pairRep e))), ?_⟩
      change P.partner (P.pairRep e) = d at hd
      subst d
      apply Quotient.sound
      apply Or.inr
      change (P.partner (P.pairRep e),
        Bool.xor (Bool.xor b (P.twist (P.pairRep e))) (P.twist (P.pairRep e))) =
          (P.partner (P.pairRep e), b)
      cases b <;> cases P.twist (P.pairRep e) <;> rfl

/-- A literal bijection with the actual side quotient; no side chart is
assumed. The Boolean is a side coordinate at the chosen orbit representative. -/
def sideEquiv : P.Pair × Bool ≃ P.flagMap.Side :=
  Equiv.ofBijective (sideOfPair P)
    ⟨sideOfPair_injective P, sideOfPair_surjective P⟩

@[simp] theorem sideEquiv_apply (e : P.Pair) (b : Bool) :
    sideEquiv P (e, b) =
      Quotient.mk P.flagMap.sideSetoid (P.pairRep e, b) := rfl

@[simp] theorem sideEquiv_edge (p : P.Pair × Bool) :
    P.edgeEquiv (P.flagMap.sideEdge (sideEquiv P p)) = p.1 := by
  rcases p with ⟨e, b⟩
  change P.pairOfDart (P.pairRep e) = e
  exact P.pairOfDart_pairRep e

/-- The only input beyond the actual map and its face orientation is one
literal start flag on each face, with distinct and exhaustive face labels. -/
structure Data (O : FaceOrientation P.flagMap) (s : ℕ) where
  marks : Fin s → P.Flag
  endpoint_false : ∀ j, O.endpoint (marks j) = false
  distinct : ∀ i j : Fin s, i ≠ j → ¬ P.flagMap.faceSetoid (marks i) (marks j)
  exhaustive : ∀ f : P.Flag, ∃ j : Fin s, P.flagMap.faceSetoid f (marks j)

namespace Data

variable {P} {O : FaceOrientation P.flagMap} {s : ℕ} (A : Data P O s)

local instance sideDecidableEq : DecidableEq P.flagMap.Side := Classical.decEq _

def markedFace (j : Fin s) : P.flagMap.Face :=
  Quotient.mk P.flagMap.faceSetoid (A.marks j)

theorem markedFace_injective : Function.Injective A.markedFace := by
  intro i j hij
  by_contra hne
  exact A.distinct i j hne (Quotient.exact hij)

theorem markedFace_surjective : Function.Surjective A.markedFace := by
  intro q
  refine Quotient.inductionOn q ?_
  intro f
  obtain ⟨j, hj⟩ := A.exhaustive f
  exact ⟨j, (Quotient.sound hj).symm⟩

/-- Actual face classes acquire exactly their prescribed mark labels. -/
def faceLabels : P.flagMap.Face ≃ Fin s :=
  (Equiv.ofBijective A.markedFace
    ⟨A.markedFace_injective, A.markedFace_surjective⟩).symm

@[simp] theorem faceLabels_markedFace (j : Fin s) :
    A.faceLabels (A.markedFace j) = j :=
  (Equiv.ofBijective A.markedFace
    ⟨A.markedFace_injective, A.markedFace_surjective⟩).symm_apply_apply j

@[simp] theorem faceLabels_symm_apply (j : Fin s) :
    A.faceLabels.symm j = A.markedFace j := rfl

theorem faceLabels_unique (labels : P.flagMap.Face ≃ Fin s)
    (hlabels : ∀ j, labels (A.markedFace j) = j) : labels = A.faceLabels := by
  apply Equiv.ext
  intro r
  obtain ⟨j, rfl⟩ := A.markedFace_surjective r
  rw [hlabels, A.faceLabels_markedFace]

def markedSide (j : Fin s) : P.flagMap.Side :=
  Quotient.mk P.flagMap.sideSetoid (A.marks j)

def sideLabel (a : P.flagMap.Side) : Fin s := A.faceLabels (P.flagMap.sideFace a)

@[simp] theorem sideLabel_markedSide (j : Fin s) :
    A.sideLabel (A.markedSide j) = j := A.faceLabels_markedFace j

abbrev SideFiber (j : Fin s) := {a : P.flagMap.Side // A.sideLabel a = j}

def markedSideFiber (j : Fin s) : A.SideFiber j :=
  ⟨A.markedSide j, A.sideLabel_markedSide j⟩

/-- The unmarked coordinates are still individual original side classes. -/
abbrev FreeSides (j : Fin s) :=
  {a : A.SideFiber j // a ≠ A.markedSideFiber j}

variable [Fintype Dart]

local instance pairFintype : Fintype P.Pair := Fintype.ofFinite _
local instance rotationFintype : Fintype P.RotationOrbit := Fintype.ofFinite _
local instance cornerFintype : Fintype P.flagMap.Corner := Fintype.ofFinite _
local instance pairDecidableEq : DecidableEq P.Pair := Classical.decEq _

/-- The face dimension omits precisely its marked side. -/
def d (j : Fin s) : ℕ := Nat.card (A.FreeSides j)

def freeSideEquiv (j : Fin s) : A.FreeSides j ≃ Fin (A.d j) :=
  Finite.equivFinOfCardEq rfl

def faceSideEquiv (j : Fin s) : A.SideFiber j ≃ Option (Fin (A.d j)) :=
  (Equiv.optionSubtypeNe (A.markedSideFiber j)).symm.trans
    (Equiv.optionCongr (A.freeSideEquiv j))

@[simp] theorem faceSideEquiv_symm_none (j : Fin s) :
    (A.faceSideEquiv j).symm none = A.markedSideFiber j := rfl

/-- All original sides are reindexed face by face, without quotienting
repeated visits or the two sides of a loop. -/
def sideSlots : P.flagMap.Side ≃ Estimates.FaceSide A.d :=
  (Equiv.sigmaFiberEquiv A.sideLabel).symm.trans
    (Equiv.sigmaCongrRight (fun j => A.faceSideEquiv j))

@[simp] theorem sideSlots_face (a : P.flagMap.Side) :
    (A.sideSlots a).1 = A.faceLabels (P.flagMap.sideFace a) := rfl

@[simp] theorem sideSlots_symm_mark (j : Fin s) :
    A.sideSlots.symm ⟨j, none⟩ = A.markedSide j := rfl

@[simp] theorem sideSlots_mark (j : Fin s) :
    A.sideSlots (A.markedSide j) = ⟨j, none⟩ := by
  apply A.sideSlots.symm.injective
  simp only [Equiv.symm_apply_apply, A.sideSlots_symm_mark]

theorem sideSlots_symm_face (a : Estimates.FaceSide A.d) :
    A.faceLabels (P.flagMap.sideFace (A.sideSlots.symm a)) = a.1 := by
  have h := A.sideSlots_face (A.sideSlots.symm a)
  simpa only [Equiv.apply_symm_apply] using h.symm

/-- The face incidence is constructed from the actual side quotient. -/
def incidence : Estimates.SideIncidence (Edge := P.Pair) A.d where
  sides := (sideEquiv P).trans A.sideSlots

@[simp] theorem incidence_sides (p : P.Pair × Bool) :
    A.incidence.sides p = A.sideSlots (sideEquiv P p) := rfl

@[simp] theorem incidence_mark (j : Fin s) :
    A.incidence.sides ((sideEquiv P).symm (A.markedSide j)) = ⟨j, none⟩ := by
  rw [A.incidence_sides, Equiv.apply_symm_apply, A.sideSlots_mark]

/-- Each edge-side owns the retained corner immediately preceding that
same actual side in the specified face direction. -/
def cornerOwner (_A : Data P O s) : P.Pair × Bool ≃ Dart :=
  (sideEquiv P).trans (O.cornerFollowingSideEquiv.symm.trans P.cornerEquiv)

omit [Fintype Dart] in
@[simp] theorem cornerOwner_corner (p : P.Pair × Bool) :
    P.cornerEquiv.symm (A.cornerOwner p) =
      O.cornerFollowingSideEquiv.symm (sideEquiv P p) := by
  simp only [cornerOwner, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem cornerOwner_face (p : P.Pair × Bool) :
    A.faceLabels (P.flagMap.cornerFace (P.cornerEquiv.symm (A.cornerOwner p))) =
      (A.incidence.sides p).1 := by
  rw [A.cornerOwner_corner, A.incidence_sides, A.sideSlots_face]
  have h := O.cornerFollowingSideEquiv_face
    (O.cornerFollowingSideEquiv.symm (sideEquiv P p))
  simpa only [Equiv.apply_symm_apply] using congrArg A.faceLabels h.symm

omit [Fintype Dart] in
/-- The literal marked flag also identifies its exact retained corner. -/
theorem cornerOwner_markedSide (j : Fin s) :
    A.cornerOwner ((sideEquiv P).symm (A.markedSide j)) =
      P.cornerEquiv (Quotient.mk P.flagMap.cornerSetoid (A.marks j)) := by
  change P.cornerEquiv
    (O.cornerFollowingSideEquiv.symm
      (sideEquiv P ((sideEquiv P).symm (A.markedSide j)))) = _
  rw [Equiv.apply_symm_apply]
  change P.cornerEquiv (O.cornerFollowingSideEquiv.symm
    (Quotient.mk P.flagMap.sideSetoid (A.marks j))) = _
  rw [O.cornerFollowingSideEquiv_symm_mk,
    InvolutionPairColoring.start_of_false P.flagMap.r0 O.endpoint (A.endpoint_false j)]

/-- The coefficient-array ownership contract follows from the constructed
charts, with no side or corner equivalence among the hypotheses. -/
def faceOwnership : Decorations.FaceCompatibleCornerOwnership P A.d A.incidence A.faceLabels where
  owner := A.cornerOwner
  face := A.cornerOwner_face

end Data
end
end GinibreProducts.Ribbon.MarkedSideIncidence
