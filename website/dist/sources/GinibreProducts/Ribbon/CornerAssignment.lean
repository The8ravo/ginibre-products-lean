import GinibreProducts.Ribbon.FlagCorners
import GinibreProducts.Ribbon.SignedPairingQuotients
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.Logic.Equiv.Basic

/-!
# Corner ownership and marked-point choices

The orientation of a polygon assigns its corner to the side immediately
following that corner.  This is an equivalence between actual flag corners
and side occurrences.  In particular, it never identifies the two sides of
an edge merely because they lie on the same face.

The second part records the disjoint locations occupied by retained corners,
chain interiors and attached trees.  The final counting results apply to any
finite ownership function.  They count the choices of marked corners once
the reconstructed corners have been supplied; they do not assert the
reconstruction bijection.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon

noncomputable section
attribute [local instance] Classical.propDecidable

namespace SignedPairing

variable {Side : Type*} (P : SignedPairing Side) (next : Equiv.Perm Side)

/-- A polygon side occurrence is its pair of endpoint flags. -/
def sideOccurrenceEquiv : (P.flagMap next).Side ≃ Side :=
  P.sideEquiv next

/-- Read the side immediately following a flag corner in the oriented
polygon boundary.  Its two representatives are the start of that side
and the end of its predecessor. -/
def cornerOutgoingEquiv : (P.flagMap next).Corner ≃ Side :=
  P.cornerEquiv next

@[simp] theorem sideOccurrenceEquiv_mk (e : Side) (b : Bool) :
    P.sideOccurrenceEquiv next
      (Quotient.mk (P.flagMap next).sideSetoid (e, b)) = e := rfl

@[simp] theorem cornerOutgoingEquiv_start (e : Side) :
    P.cornerOutgoingEquiv next
      (Quotient.mk (P.flagMap next).cornerSetoid (e, false)) = e := rfl

@[simp] theorem cornerOutgoingEquiv_end (e : Side) :
    P.cornerOutgoingEquiv next
      (Quotient.mk (P.flagMap next).cornerSetoid (e, true)) = next e := rfl

/-- The retained-vertex convention is a bijection onto side occurrences. -/
def cornerToFollowingSide : (P.flagMap next).Corner ≃ (P.flagMap next).Side :=
  (P.cornerOutgoingEquiv next).trans (P.sideOccurrenceEquiv next).symm

@[simp] theorem cornerToFollowingSide_start (e : Side) :
    P.cornerToFollowingSide next
      (Quotient.mk (P.flagMap next).cornerSetoid (e, false)) =
      Quotient.mk (P.flagMap next).sideSetoid (e, false) := rfl

@[simp] theorem cornerToFollowingSide_end (e : Side) :
    P.cornerToFollowingSide next
      (Quotient.mk (P.flagMap next).cornerSetoid (e, true)) =
      Quotient.mk (P.flagMap next).sideSetoid (next e, false) := rfl

/-- Ownership keeps the face of the corner. -/
theorem cornerToFollowingSide_face (c : (P.flagMap next).Corner) :
    (P.flagMap next).sideFace (P.cornerToFollowingSide next c) =
      (P.flagMap next).cornerFace c := by
  refine Quotient.inductionOn c ?_
  rintro ⟨e, b⟩
  cases b
  · rfl
  · change Quotient.mk (P.flagMap next).faceSetoid (next e, false) =
      Quotient.mk (P.flagMap next).faceSetoid (e, true)
    exact Quotient.sound
      ((P.flagMap next).faceSetoid.symm
        ((P.flagMap next).face_r1 (e, true)))

/-- Distinct polygon-side occurrences receive distinct retained corners,
even if their supporting face or vertex classes coincide. -/
theorem outgoingCorner_ne {e f : Side} (h : e ≠ f) :
    (P.cornerOutgoingEquiv next).symm e ≠
      (P.cornerOutgoingEquiv next).symm f := by
  intro heq
  exact h ((P.cornerOutgoingEquiv next).symm.injective heq)

end SignedPairing

namespace CornerAssignment

/-- At a fixed reduced side, a corner belongs to exactly one of its three
reconstruction pieces.  A tree corner retains its attachment occurrence. -/
abbrev LocalCorner (Chain Attachment : Type*) (Tree : Attachment → Type*) :=
  Unit ⊕ (Chain ⊕ (Σ a : Attachment, Tree a))

def retainedCorner {Chain Attachment : Type*} {Tree : Attachment → Type*} :
    LocalCorner Chain Attachment Tree := Sum.inl ()

def chainCorner {Chain Attachment : Type*} {Tree : Attachment → Type*}
    (c : Chain) : LocalCorner Chain Attachment Tree := Sum.inr (Sum.inl c)

def treeCorner {Chain Attachment : Type*} {Tree : Attachment → Type*}
    (a : Attachment) (c : Tree a) : LocalCorner Chain Attachment Tree :=
  Sum.inr (Sum.inr ⟨a, c⟩)

/-- Sides remain independent indices, including the two sides of a loop. -/
abbrev ExpandedCorner (Side : Type*) (Chain Attachment : Side → Type*)
    (Tree : ∀ s, Attachment s → Type*) :=
  Σ s : Side, LocalCorner (Chain s) (Attachment s) (Tree s)

def expandedOwner {Side : Type*} {Chain Attachment : Side → Type*}
    {Tree : ∀ s, Attachment s → Type*}
    (c : ExpandedCorner Side Chain Attachment Tree) : Side := c.1

theorem expandedOwner_retained {Side : Type*} {Chain Attachment : Side → Type*}
    {Tree : ∀ s, Attachment s → Type*} (s : Side) :
    expandedOwner (⟨s, retainedCorner⟩ :
      ExpandedCorner Side Chain Attachment Tree) = s := rfl

theorem expandedOwner_chain {Side : Type*} {Chain Attachment : Side → Type*}
    {Tree : ∀ s, Attachment s → Type*} (s : Side) (c : Chain s) :
    expandedOwner (⟨s, chainCorner c⟩ :
      ExpandedCorner Side Chain Attachment Tree) = s := rfl

theorem expandedOwner_tree {Side : Type*} {Chain Attachment : Side → Type*}
    {Tree : ∀ s, Attachment s → Type*} (s : Side)
    (a : Attachment s) (c : Tree s a) :
    expandedOwner (⟨s, treeCorner a c⟩ :
      ExpandedCorner Side Chain Attachment Tree) = s := rfl

/-- The corners assigned to one prescribed side. -/
def CornersOn {Corner Side : Type*} (owner : Corner → Side) (s : Side) :=
  {c : Corner // owner c = s}

noncomputable instance cornersOnFintype {Corner Side : Type*} [Fintype Corner]
    (owner : Corner → Side) (s : Side) : Fintype (CornersOn owner s) := by
  classical
  unfold CornersOn
  infer_instance

def cornerCount {Corner Side : Type*} [Fintype Corner]
    (owner : Corner → Side) (s : Side) : ℕ := by
  classical
  exact Fintype.card (CornersOn owner s)

/-- Pulling out the ownership index loses no corner and duplicates none. -/
def ownershipPartitionEquiv {Corner Side : Type*} (owner : Corner → Side) :
    Corner ≃ Σ s : Side, CornersOn owner s where
  toFun c := ⟨owner c, ⟨c, rfl⟩⟩
  invFun c := c.2.1
  left_inv _ := rfl
  right_inv c := by
    rcases c with ⟨s, c, h⟩
    cases h
    rfl

theorem owner_existsUnique {Corner Side : Type*} (owner : Corner → Side)
    (c : Corner) : ∃! s : Side, owner c = s := by
  refine ⟨owner c, rfl, ?_⟩
  intro s h
  exact h.symm

theorem ownership_disjoint {Corner Side : Type*} (owner : Corner → Side)
    {c : Corner} {s t : Side} (hs : owner c = s) (ht : owner c = t) : s = t :=
  hs.symm.trans ht

/-- The total number of corners is the sum of their independent side counts. -/
theorem sum_cornerCount {Corner Side : Type*} [Fintype Corner] [Fintype Side]
    (owner : Corner → Side) :
    (∑ s : Side, cornerCount owner s) = Fintype.card Corner := by
  classical
  calc
    _ = Fintype.card (Σ s : Side, CornersOn owner s) := by
      simp only [Fintype.card_sigma, cornerCount]
    _ = _ := Fintype.card_congr (ownershipPartitionEquiv owner).symm

/-- Face preservation restricts the side partition to each face separately. -/
def faceCornerPartitionEquiv {Corner Side Face : Type*}
    (owner : Corner → Side) (cornerFace : Corner → Face) (sideFace : Side → Face)
    (compatible : ∀ c, sideFace (owner c) = cornerFace c) (r : Face) :
    (Σ s : {s : Side // sideFace s = r}, CornersOn owner s.val) ≃
      {c : Corner // cornerFace c = r} :=
  Equiv.sigmaSubtypeFiberEquivSubtype owner (by
    intro c
    rw [compatible c])

/-- The side counts obey the face-power sum constraint whenever ownership
preserves faces.  The sum indexes side occurrences rather than edge classes. -/
theorem sum_cornerCount_on_face {Corner Side Face : Type*}
    [Fintype Corner] [Fintype Side]
    (owner : Corner → Side) (cornerFace : Corner → Face) (sideFace : Side → Face)
    (compatible : ∀ c, sideFace (owner c) = cornerFace c) (r : Face) :
    (∑ s : {s : Side // sideFace s = r}, cornerCount owner s.val) =
      Fintype.card {c : Corner // cornerFace c = r} := by
  classical
  calc
    _ = Fintype.card
        (Σ s : {s : Side // sideFace s = r}, CornersOn owner s.val) := by
      simp only [Fintype.card_sigma, cornerCount]
    _ = _ := Fintype.card_congr
      (faceCornerPartitionEquiv owner cornerFace sideFace compatible r)

/-- A face mark is an actual corner assigned to its prescribed reduced side.
Different faces choose their marks independently. -/
abbrev MarkChoices {Corner Side Face : Type*} (owner : Corner → Side)
    (markedSide : Face → Side) := ∀ r : Face, CornersOn owner (markedSide r)

/-- The marked-point multiplier in the manuscript is a cardinality identity
for actual corner choices, including zero counts. -/
theorem card_markChoices {Corner Side Face : Type*}
    [Fintype Corner] [Fintype Face] (owner : Corner → Side)
    (markedSide : Face → Side) :
    Fintype.card (MarkChoices owner markedSide) =
      ∏ r : Face, cornerCount owner (markedSide r) := by
  classical
  simp only [MarkChoices, Fintype.card_pi, cornerCount]

theorem card_markChoices_of_counts {Corner Side Face : Type*}
    [Fintype Corner] [Fintype Face] (owner : Corner → Side)
    (markedSide : Face → Side) (m : Side → ℕ)
    (hm : ∀ s, cornerCount owner s = m s) :
    Fintype.card (MarkChoices owner markedSide) =
      ∏ r : Face, m (markedSide r) := by
  classical
  rw [card_markChoices]
  exact Finset.prod_congr rfl (fun r _ => hm (markedSide r))

/-- The ownership fiber of a side is exactly its disjoint local pieces. -/
def expandedCornerFiberEquiv {Side : Type*} {Chain Attachment : Side → Type*}
    {Tree : ∀ s, Attachment s → Type*} (s : Side) :
    CornersOn (@expandedOwner Side Chain Attachment Tree) s ≃
      LocalCorner (Chain s) (Attachment s) (Tree s) where
  toFun c := c.property ▸ c.val.2
  invFun c := ⟨⟨s, c⟩, rfl⟩
  left_inv c := by
    rcases c with ⟨⟨t, c⟩, h⟩
    change t = s at h
    cases h
    rfl
  right_inv _ := rfl

/-- Each retained corner occurs once; all internal and tree corners retain
their own occurrence indices. -/
theorem expanded_cornerCount {Side : Type*} [Fintype Side]
    {Chain Attachment : Side → Type*} {Tree : ∀ s, Attachment s → Type*}
    [∀ s, Fintype (Chain s)] [∀ s, Fintype (Attachment s)]
    [∀ s a, Fintype (Tree s a)] (s : Side) :
    cornerCount (@expandedOwner Side Chain Attachment Tree) s =
      1 + (Fintype.card (Chain s) +
        ∑ a : Attachment s, Fintype.card (Tree s a)) := by
  classical
  unfold cornerCount
  rw [Fintype.card_congr (expandedCornerFiberEquiv s)]
  simp only [LocalCorner, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]

end CornerAssignment

end
end GinibreProducts.Ribbon
