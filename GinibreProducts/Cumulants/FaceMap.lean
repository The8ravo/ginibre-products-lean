import GinibreProducts.Cumulants.PairingComponents

/-!
# Slots with an arbitrary face map

The dependent-slot presentation is equivalent to a finite slot type together
with any map assigning a face to each slot. Faces with no slots remain present
as isolated components.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Cumulants.PairingComponents

open GinibreProducts.Probability GinibreProducts.Probability.WickMatching

noncomputable section

variable {Face Slot : Type*} [Fintype Face]

/-- The slots attached to a face are exactly the fiber of the face map. -/
def FaceFiber (face : Slot → Face) (i : Face) := {x : Slot // face x = i}

instance faceFiberFintype [Fintype Slot] (face : Slot → Face) (i : Face) :
    Fintype (FaceFiber face i) :=
  Fintype.ofFinite {x : Slot // face x = i}

/-- Reindex arbitrary slots by their assigned faces, keeping every face label. -/
def faceMapSlotsEquiv (face : Slot → Face) :
    Slot ≃ FaceSlots (FaceFiber face) (Finset.univ : Finset Face) where
  toFun x := ⟨⟨face x, Finset.mem_univ _⟩, ⟨x, rfl⟩⟩
  invFun y := y.2.1
  left_inv _ := rfl
  right_inv y := by
    rcases y with ⟨⟨i, hi⟩, ⟨x, hx⟩⟩
    change face x = i at hx
    subst i
    rfl

/-- Transfer an actual matching to its face-indexed slots. -/
def matchingOfFaceMap (face : Slot → Face) (M : PerfectMatching Slot) :
    PerfectMatching (FaceSlots (FaceFiber face) (Finset.univ : Finset Face)) :=
  transportMatching (faceMapSlotsEquiv face) M

@[simp]
theorem matchingOfFaceMap_partner (face : Slot → Face) (M : PerfectMatching Slot)
    (x : Slot) :
    (matchingOfFaceMap face M).partner (faceMapSlotsEquiv face x) =
      faceMapSlotsEquiv face (M.partner x) :=
  transportMatching_apply_image (faceMapSlotsEquiv face) M x

variable [DecidableEq Face]

omit [DecidableEq Face] in
/-- The resulting adjacency is exactly the adjacency induced by the original
matching and original face map. -/
theorem faceAdjacent_matchingOfFaceMap_iff (face : Slot → Face)
    (M : PerfectMatching Slot) (a b : Face) :
    FaceAdjacent (matchingOfFaceMap face M) a b ↔
      ∃ x : Slot, face x = a ∧ face (M.partner x) = b := by
  constructor
  · rintro ⟨y, hya, hyb⟩
    let x := (faceMapSlotsEquiv face).symm y
    have hy : faceMapSlotsEquiv face x = y := (faceMapSlotsEquiv face).apply_symm_apply y
    refine ⟨x, ?_, ?_⟩
    · rw [← hy] at hya
      change face x = a at hya
      exact hya
    · rw [← hy, matchingOfFaceMap_partner] at hyb
      exact hyb
  · rintro ⟨x, hxa, hxb⟩
    refine ⟨faceMapSlotsEquiv face x, hxa, ?_⟩
    rw [matchingOfFaceMap_partner]
    exact hxb

/-- Every perfect matching on the original slots is included in the component
decomposition through a genuine matching-type equivalence. -/
def faceMapMatchingEquiv (face : Slot → Face) :
    PerfectMatching Slot ≃
      PerfectMatching (FaceSlots (FaceFiber face) (Finset.univ : Finset Face)) :=
  perfectMatchingCongr (faceMapSlotsEquiv face)

/-- All face fibers together recover the original ambient slot type. -/
def fiberSlotEquiv (face : Slot → Face) : Sigma (FaceFiber face) ≃ Slot :=
  Equiv.sigmaFiberEquiv face

/-- Order the fiber presentation by the original slot labels. -/
abbrev faceFiberOrder [LinearOrder Slot] (face : Slot → Face) :
    LinearOrder (Sigma (FaceFiber face)) :=
  LinearOrder.lift' (fiberSlotEquiv face) (fiberSlotEquiv face).injective

omit [DecidableEq Face] in
/-- The actual one-covariance-factor-per-pair Wick weight is unchanged by
passing to face fibers, with their order inherited from the original slots. -/
theorem matchingWeight_matchingOfFaceMap
    [Fintype Slot] [LinearOrder Slot] {A : Type*}
    (face : Slot → Face) (covariance : A → A → ℂ) (f : Slot → A)
    (M : PerfectMatching Slot) :
    letI : LinearOrder (Sigma (FaceFiber face)) := faceFiberOrder face
    matchingWeight (fun u v : Sigma (FaceFiber face) => covariance (f u.2.1) (f v.2.1))
      (matchingOfFaceMap face M) = orderedMatchingWeight covariance f M := by
  letI : LinearOrder (Sigma (FaceFiber face)) := faceFiberOrder face
  unfold matchingWeight orderedMatchingWeight
  symm
  apply Fintype.prod_equiv (faceMapSlotsEquiv face)
  intro x
  rw [matchingOfFaceMap_partner]
  rfl

omit [DecidableEq Face] in
/-- Every finite Wick matching sum is therefore an actual matching moment in
the face-indexed presentation used by the component partition theorem. -/
theorem matchingMoment_faceFibers_eq_wickSum
    [Fintype Slot] [LinearOrder Slot] {A : Type*}
    (face : Slot → Face) (covariance : A → A → ℂ) (f : Slot → A) :
    letI : LinearOrder (Sigma (FaceFiber face)) := faceFiberOrder face
    matchingMoment (fun u v : Sigma (FaceFiber face) => covariance (f u.2.1) (f v.2.1))
      (Finset.univ : Finset Face) =
        ∑ M : PerfectMatching Slot, orderedMatchingWeight covariance f M := by
  letI : LinearOrder (Sigma (FaceFiber face)) := faceFiberOrder face
  unfold matchingMoment
  exact (Fintype.sum_equiv (faceMapMatchingEquiv face)
    (fun M => orderedMatchingWeight covariance f M)
    (fun M => matchingWeight
      (fun u v : Sigma (FaceFiber face) => covariance (f u.2.1) (f v.2.1)) M)
    (fun M => (matchingWeight_matchingOfFaceMap face covariance f M).symm)).symm

end

end GinibreProducts.Cumulants.PairingComponents
