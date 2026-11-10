import GinibreProducts.Limits.RetainedGraphLattice
import GinibreProducts.Estimates.FaceLattice

/-!
# Face coordinates for retained marked diagrams

Reindex actual strip sides face by face. The extra option coordinate on
each face counts the restoration at its marked corner.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits.RetainedGraphIntegral
noncomputable section

open Ribbon Ribbon.ActualMapClass Estimates

variable {E s V : ℕ} (A : RetainedMarkedMap E s V)

local instance : Fintype A.map.Side := Fintype.ofFinite _
local instance : Fintype A.map.Edge := Fintype.ofFinite _
local instance : DecidableEq A.map.Side := Classical.decEq _
local instance : DecidableEq A.map.Edge := Classical.decEq _

abbrev FaceFiber (r : Fin s) := {σ : A.map.Side // sideFace A σ = r}

def sideDimensions (r : Fin s) : ℕ := Nat.card (FaceFiber A r)

private def faceIndex (r : Fin s) : FaceFiber A r ≃ Fin (sideDimensions A r) :=
  Finite.equivFinOfCardEq rfl

/-- An actual side is reindexed by its face and a coordinate within that face. -/
def sideCoordinates : A.map.Side ≃ FreeSide (sideDimensions A) :=
  (Equiv.sigmaFiberEquiv (sideFace A)).symm.trans
    (Equiv.sigmaCongrRight (faceIndex A))

@[simp] theorem sideCoordinates_face (σ : A.map.Side) :
    (sideCoordinates A σ).1 = sideFace A σ := rfl

@[simp] theorem sideCoordinates_symm_face (q : FreeSide (sideDimensions A)) :
    sideFace A ((sideCoordinates A).symm q) = q.1 :=
  (congrArg Sigma.fst ((sideCoordinates A).apply_symm_apply q))

theorem sideDimensions_pos (r : Fin s) : 0 < sideDimensions A r := by
  let σ : A.map.Side := Quotient.mk A.map.sideSetoid (A.marks r)
  have hσ : sideFace A σ = r := by
    exact A.map.markedFaceEquiv_mk_mark A.marks A.distinctMarks A.everyFaceMarked r
  letI : Nonempty (FaceFiber A r) := ⟨⟨σ, hσ⟩⟩
  exact Nat.card_pos

private theorem sum_face_coordinates {R : Type*} [AddCommMonoid R]
    (m : A.map.Side → R) (r : Fin s) :
    (∑ σ with sideFace A σ = r, m σ) = ∑ i : Fin (sideDimensions A r),
      m ((sideCoordinates A).symm ⟨r, i⟩) := by
  classical
  calc
    _ = ∑ σ : FaceFiber A r, m σ.val :=
      Finset.sum_subtype (Finset.univ.filter (fun σ => sideFace A σ = r)) (by simp) m
    _ = _ := ((faceIndex A r).symm.sum_comp (fun σ : FaceFiber A r => m σ.val)).symm

theorem countOnFace_eq_sum_coordinates (m : A.map.Side → ℕ) (r : Fin s) :
    countOnFace A m r = ∑ i : Fin (sideDimensions A r),
      m ((sideCoordinates A).symm ⟨r, i⟩) :=
  sum_face_coordinates A m r

theorem faceLength_eq_sum_coordinates (y : A.map.Side → ℝ) (r : Fin s) :
    faceLength A y r = ∑ i : Fin (sideDimensions A r),
      y ((sideCoordinates A).symm ⟨r, i⟩) :=
  sum_face_coordinates A y r

private def admissibleCoordinates (n : Fin s → ℕ) :
    AdmissibleCounts A n ≃ AdmissibleFaceCounts (sideDimensions A) n where
  toFun m := ⟨fun r i =>
    let q : FreeSide (sideDimensions A) := ⟨r, i⟩
    Fin.cast (congrArg (fun f => n f + 1) (sideCoordinates_symm_face A q))
      (m.val ((sideCoordinates A).symm q)), fun r => by
        change (∑ i : Fin (sideDimensions A r),
          (m.val ((sideCoordinates A).symm ⟨r, i⟩)).val) ≤ n r
        calc
          _ = countOnFace A (fun σ => (m.val σ).val) r :=
            (countOnFace_eq_sum_coordinates A (fun σ => (m.val σ).val) r).symm
          _ ≤ n r := m.property r⟩
  invFun m := ⟨fun σ =>
    Fin.cast (congrArg (fun f => n f + 1) (sideCoordinates_face A σ))
      (m.val (sideCoordinates A σ).1 (sideCoordinates A σ).2), fun r => by
        rw [countOnFace_eq_sum_coordinates A]
        let g : FreeSide (sideDimensions A) → ℕ := fun q => (m.val q.1 q.2).val
        change (∑ i : Fin (sideDimensions A r),
          g ((sideCoordinates A) ((sideCoordinates A).symm ⟨r, i⟩))) ≤ n r
        calc
          _ = ∑ i : Fin (sideDimensions A r), g ⟨r, i⟩ := by
            apply Finset.sum_congr rfl
            intro i _
            exact congrArg g ((sideCoordinates A).apply_symm_apply ⟨r, i⟩)
          _ ≤ _ := m.property r⟩
  left_inv m := by
    apply Subtype.ext
    funext σ
    apply Fin.ext
    change (m.val ((sideCoordinates A).symm ((sideCoordinates A) σ))).val =
      (m.val σ).val
    rw [Equiv.symm_apply_apply]
  right_inv m := by
    apply Subtype.ext
    funext r i
    apply Fin.ext
    let q : FreeSide (sideDimensions A) := ⟨r, i⟩
    change (m.val ((sideCoordinates A) ((sideCoordinates A).symm q)).1
      ((sideCoordinates A) ((sideCoordinates A).symm q)).2).val = (m.val r i).val
    rw [Equiv.apply_symm_apply]

/-- The additional coordinate on each face is exactly its marked-corner count. -/
def literalCoordinates (n : Fin s → ℕ) :
    AdmissibleCounts A n ≃ LiteralSideCounts (sideDimensions A) n :=
  (admissibleCoordinates A n).trans (sideCountFiberEquiv (sideDimensions A) n)

@[simp] theorem literalCoordinates_side (n : Fin s → ℕ)
    (m : AdmissibleCounts A n) (q : FreeSide (sideDimensions A)) :
    (literalCoordinates A n m).val ⟨q.1, some q.2⟩ =
      (m.val ((sideCoordinates A).symm q)).val := rfl

@[simp] theorem literalCoordinates_corner (n : Fin s → ℕ)
    (m : AdmissibleCounts A n) (r : Fin s) :
    (literalCoordinates A n m).val ⟨r, none⟩ =
      countAtCorner A n (fun σ => (m.val σ).val) r := by
  change n r - (∑ i : Fin (sideDimensions A r),
    (m.val ((sideCoordinates A).symm ⟨r, i⟩)).val) = _
  exact congrArg (fun k : ℕ => n r - k)
    (countOnFace_eq_sum_coordinates A (fun σ => (m.val σ).val) r).symm

private def edgeSide (p : A.map.Edge × Bool) : A.map.Side :=
  Quotient.mk A.map.sideSetoid (if p.2 then A.map.r2 (Quotient.out p.1) else
    Quotient.out p.1)

private theorem edgeSide_edge (p : A.map.Edge × Bool) :
    A.map.sideEdge (edgeSide A p) = p.1 := by
  rcases p with ⟨e, b⟩
  cases b
  · exact Quotient.out_eq e
  · change A.map.sideEdge (Quotient.mk A.map.sideSetoid (A.map.r2 (Quotient.out e))) = e
    rw [A.map.side_r2_same_edge]
    exact Quotient.out_eq e

/-- The two Boolean coordinates enumerate the two sides over each edge. -/
def edgeSideEquiv : A.map.Edge × Bool ≃ A.map.Side := by
  apply Equiv.ofBijective (edgeSide A)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨e, b⟩ ⟨e', b'⟩ h
    have he : e = e' := by simpa only [edgeSide_edge] using congrArg A.map.sideEdge h
    subst e'
    cases b <;> cases b'
    · rfl
    · exact False.elim (A.map.side_r2_ne (Quotient.out e) h.symm)
    · exact False.elim (A.map.side_r2_ne (Quotient.out e) h)
    · rfl
  · rw [Fintype.card_prod, Fintype.card_bool, side_card A, edge_card A, mul_comm]

@[simp] theorem edgeSideEquiv_edge (p : A.map.Edge × Bool) :
    A.map.sideEdge (edgeSideEquiv A p) = p.1 :=
  edgeSide_edge A p

/-- Every edge side has a free coordinate. The corner never belongs to an edge. -/
def retainedIncidence : A.map.Edge × Bool ≃ FreeSide (sideDimensions A) :=
  (edgeSideEquiv A).trans (sideCoordinates A)

private theorem sum_edge_coordinates {R : Type*} [AddCommMonoid R]
    (m : A.map.Side → R) (e : A.map.Edge) :
    (∑ σ with A.map.sideEdge σ = e, m σ) =
      m ((sideCoordinates A).symm (retainedIncidence A (e, false))) +
      m ((sideCoordinates A).symm (retainedIncidence A (e, true))) := by
  classical
  simp only [retainedIncidence, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [Finset.sum_filter, ← (edgeSideEquiv A).sum_comp]
  simp [Fintype.sum_prod_type, Finset.sum_add_distrib, add_comm]

theorem countOnEdge_eq_sum_coordinates (m : A.map.Side → ℕ) (e : A.map.Edge) :
    countOnEdge A m e =
      m ((sideCoordinates A).symm (retainedIncidence A (e, false))) +
      m ((sideCoordinates A).symm (retainedIncidence A (e, true))) :=
  sum_edge_coordinates A m e

theorem edgeLength_eq_sum_coordinates (y : A.map.Side → ℝ) (e : A.map.Edge) :
    edgeLength A y e =
      y ((sideCoordinates A).symm (retainedIncidence A (e, false))) +
      y ((sideCoordinates A).symm (retainedIncidence A (e, true))) :=
  sum_edge_coordinates A y e

end
end GinibreProducts.Limits.RetainedGraphIntegral
