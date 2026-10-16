import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The face-coordinate convention for graph integrals

Every face has a distinguished (marked) side.  Its length is omitted from the
Lebesgue coordinates and recovered by subtracting the other lengths from the
face perimeter.  Thus a face with `d f + 1` sides has precisely `d f` free real
coordinates, including the case `d f = 0` of a one-side face.

This file defines the integral in that dimension, and the fixed product of
standard simplices used to compare different positive perimeter vectors.
No convergence or integrability assertion is built into these definitions.
-/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace GinibreProducts.Estimates
noncomputable section

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

/-- The coordinates retained after omitting the marked side of each face. -/
abbrev FreeSide (d : Face → ℕ) := Σ f, Fin (d f)

/-- `none` is the omitted marked side, and `some i` is a retained side. -/
abbrev FaceSide (d : Face → ℕ) := Σ f, Option (Fin (d f))

/-- A pairing of all face-side occurrences into the two sides of each edge.
The two occurrences may belong to the same face. -/
structure SideIncidence (d : Face → ℕ) where
  sides : (Edge × Bool) ≃ FaceSide d

/-- Recover all side lengths from the free coordinates. -/
def sideLength (d : Face → ℕ) (x : Face → ℝ) (z : FreeSide d → ℝ)
    (σ : FaceSide d) : ℝ :=
  match σ with
  | ⟨f, none⟩ => x f - ∑ i : Fin (d f), z ⟨f, i⟩
  | ⟨f, some i⟩ => z ⟨f, i⟩
omit [Fintype Face] [DecidableEq Face] in

@[simp] theorem sideLength_marked (d : Face → ℕ) (x : Face → ℝ)
    (z : FreeSide d → ℝ) (f : Face) :
    sideLength d x z ⟨f, none⟩ = x f - ∑ i : Fin (d f), z ⟨f, i⟩ := rfl
omit [Fintype Face] [DecidableEq Face] in

@[simp] theorem sideLength_free (d : Face → ℕ) (x : Face → ℝ)
    (z : FreeSide d → ℝ) (f : Face) (i : Fin (d f)) :
    sideLength d x z ⟨f, some i⟩ = z ⟨f, i⟩ := rfl

/-- The product of the closed face simplices in the free coordinates. -/
def faceSimplex (d : Face → ℕ) (x : Face → ℝ) : Set (FreeSide d → ℝ) :=
  {z | ∀ f, (∀ i : Fin (d f), 0 ≤ z ⟨f, i⟩) ∧
    (∑ i : Fin (d f), z ⟨f, i⟩) ≤ x f}

/-- A fixed domain, independent of the perimeter vector. -/
def standardFaceSimplex (d : Face → ℕ) : Set (FreeSide d → ℝ) :=
  faceSimplex d (fun _ => 1)

/-- Strictly positive side lengths.  The integral is assigned value zero on
the boundary explicitly; a later integrability proof must control its approach
to this boundary. -/
def positiveFaceFiber (d : Face → ℕ) (x : Face → ℝ) : Set (FreeSide d → ℝ) :=
  {z | ∀ σ : FaceSide d, 0 < sideLength d x z σ}
omit [Fintype Face] [DecidableEq Face] in

theorem sum_sideLength (d : Face → ℕ) (x : Face → ℝ)
    (z : FreeSide d → ℝ) (f : Face) :
    (∑ i : Option (Fin (d f)), sideLength d x z ⟨f, i⟩) = x f := by
  simp [Fintype.sum_option, sideLength]

omit [Fintype Face] [DecidableEq Face] in
/-- A maximal side is uniformly separated from zero when the perimeter is.
This allows a finite cover by charts in which the omitted singular factor is
bounded.  The statement also covers one-side faces. -/
theorem exists_large_sideLength (d : Face → ℕ) (x : Face → ℝ)
    (z : FreeSide d → ℝ) (f : Face) :
    ∃ i : Option (Fin (d f)), x f / ((d f : ℝ) + 1) ≤ sideLength d x z ⟨f, i⟩ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Option (Fin (d f))))
    (fun i => sideLength d x z ⟨f, i⟩) ⟨none, Finset.mem_univ _⟩
  refine ⟨i, (div_le_iff₀ (by positivity : (0 : ℝ) < (d f : ℝ) + 1)).mpr ?_⟩
  calc
    x f = ∑ j : Option (Fin (d f)), sideLength d x z ⟨f, j⟩ :=
      (sum_sideLength d x z f).symm
    _ ≤ ∑ _j : Option (Fin (d f)), sideLength d x z ⟨f, i⟩ :=
      Finset.sum_le_sum (fun j hj => hi j hj)
    _ = sideLength d x z ⟨f, i⟩ * ((d f : ℝ) + 1) := by simp [mul_comm]
omit [Fintype Face] [DecidableEq Face] in

theorem mem_faceSimplex_iff_sideLength_nonneg (d : Face → ℕ)
    (x : Face → ℝ) (z : FreeSide d → ℝ) :
    z ∈ faceSimplex d x ↔ ∀ σ : FaceSide d, 0 ≤ sideLength d x z σ := by
  constructor
  · intro hz σ
    rcases σ with ⟨f, i⟩
    cases i with
    | none => exact sub_nonneg.mpr (hz f).2
    | some i => exact (hz f).1 i
  · intro hz f
    exact ⟨fun i => hz ⟨f, some i⟩, sub_nonneg.mp (hz ⟨f, none⟩)⟩
omit [Fintype Face] [DecidableEq Face] in

theorem positiveFaceFiber_subset_faceSimplex (d : Face → ℕ) (x : Face → ℝ) :
    positiveFaceFiber d x ⊆ faceSimplex d x := by
  intro z hz
  exact (mem_faceSimplex_iff_sideLength_nonneg d x z).mpr (fun σ => (hz σ).le)
omit [Fintype Face] [DecidableEq Face] in

theorem sideLength_le_perimeter (d : Face → ℕ) (x : Face → ℝ)
    {z : FreeSide d → ℝ} (hz : z ∈ faceSimplex d x) (σ : FaceSide d) :
    sideLength d x z σ ≤ x σ.1 := by
  rw [← sum_sideLength d x z σ.1]
  exact Finset.single_le_sum
    (fun i _ => (mem_faceSimplex_iff_sideLength_nonneg d x z).mp hz ⟨σ.1, i⟩)
    (Finset.mem_univ σ.2)
omit [Fintype Face] [DecidableEq Face] in

theorem one_side_face_length (d : Face → ℕ) (x : Face → ℝ)
    (z : FreeSide d → ℝ) (f : Face) (hf : d f = 0) :
    sideLength d x z ⟨f, none⟩ = x f := by
  haveI : IsEmpty (Fin (d f)) := ⟨fun i => by have := i.isLt; omega⟩
  simp [sideLength]

/-- Independent scaling on the free coordinates belonging to each face. -/
def scaleFaceCoordinates (d : Face → ℕ) (x : Face → ℝ)
    (z : FreeSide d → ℝ) : FreeSide d → ℝ := fun q => x q.1 * z q
omit [Fintype Face] [DecidableEq Face] in

theorem sideLength_scaleFaceCoordinates (d : Face → ℕ) (x : Face → ℝ)
    (z : FreeSide d → ℝ) (σ : FaceSide d) :
    sideLength d x (scaleFaceCoordinates d x z) σ =
      x σ.1 * sideLength d (fun _ => 1) z σ := by
  rcases σ with ⟨f, i⟩
  cases i with
  | none => simp [sideLength, scaleFaceCoordinates, Finset.mul_sum, mul_sub]
  | some i => rfl
omit [Fintype Face] [DecidableEq Face] in

theorem scaleFaceCoordinates_mem_iff (d : Face → ℕ) (x : Face → ℝ)
    (hx : ∀ f, 0 < x f) (z : FreeSide d → ℝ) :
    scaleFaceCoordinates d x z ∈ faceSimplex d x ↔
      z ∈ standardFaceSimplex d := by
  rw [mem_faceSimplex_iff_sideLength_nonneg]
  simp only [sideLength_scaleFaceCoordinates, mul_nonneg_iff_of_pos_left (hx _)]
  exact (mem_faceSimplex_iff_sideLength_nonneg d (fun _ => 1) z).symm
omit [Fintype Face] [DecidableEq Face] in

theorem scaleFaceCoordinates_positive_iff (d : Face → ℕ) (x : Face → ℝ)
    (hx : ∀ f, 0 < x f) (z : FreeSide d → ℝ) :
    scaleFaceCoordinates d x z ∈ positiveFaceFiber d x ↔
      z ∈ positiveFaceFiber d (fun _ => 1) := by
  change (∀ σ : FaceSide d, 0 < sideLength d x (scaleFaceCoordinates d x z) σ) ↔ _
  simp only [sideLength_scaleFaceCoordinates, mul_pos_iff_of_pos_left (hx _)]
  rfl

omit [DecidableEq Face] [DecidableEq Edge] in
/-- The free dimension is exactly the number of sides minus the number of
face constraints, without using truncated natural subtraction. -/
theorem free_dimension_add_faces (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d) :
    Fintype.card (FreeSide d) + Fintype.card Face = 2 * Fintype.card Edge := by
  have h := Fintype.card_congr S.sides
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma,
    Fintype.card_option, Fintype.card_fin] at h
  simp only [FreeSide, Fintype.card_sigma, Fintype.card_fin]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at h
  omega

/-- Face scaling contributes one factor `x f` per retained side. -/
def faceJacobian (d : Face → ℕ) (x : Face → ℝ) : ℝ := ∏ f, (x f) ^ d f
omit [DecidableEq Face] in

theorem faceJacobian_pos (d : Face → ℕ) (x : Face → ℝ) (hx : ∀ f, 0 < x f) :
    0 < faceJacobian d x := Finset.prod_pos (fun f _ => pow_pos (hx f) _)

/-- The raw marked-side graph kernel on strictly positive side lengths. -/
def rawGraphKernel (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (x : Face → ℝ) (z : FreeSide d → ℝ) : ℝ :=
  (∏ f, sideLength d x z ⟨f, none⟩) *
    ∏ e, (sideLength d x z (S.sides (e, false)) +
      sideLength d x z (S.sides (e, true))) ^ (-3 / 2 : ℝ)

/-- Boundary values are chosen explicitly, independently of the convention for
negative real powers at zero. -/
def graphIntegrand (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (x : Face → ℝ) (z : FreeSide d → ℝ) : ℝ := by
  classical
  exact if z ∈ positiveFaceFiber d x then rawGraphKernel d S x z else 0

/-- The graph integral uses ordinary Lebesgue measure in the retained
`2 * card Edge - card Face` coordinates. -/
def graphIntegral (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (x : Face → ℝ) : ℝ := ∫ z in faceSimplex d x, graphIntegrand d S x z

/-- The separable side-power envelope used near singular faces. -/
def sidePowerEnvelope (d : Face → ℕ) (x : Face → ℝ)
    (z : FreeSide d → ℝ) : ℝ := by
  classical
  exact if z ∈ positiveFaceFiber d x then
    ∏ σ : FaceSide d, (sideLength d x z σ) ^ (-3 / 4 : ℝ)
  else 0

theorem singular_edge_le_side_powers {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) ^ (-3 / 2 : ℝ) ≤ a ^ (-3 / 4 : ℝ) * b ^ (-3 / 4 : ℝ) := by
  have h₁ := Real.rpow_le_rpow_of_nonpos ha (le_add_of_nonneg_right hb.le)
    (by norm_num : (-3 / 4 : ℝ) ≤ 0)
  have h₂ := Real.rpow_le_rpow_of_nonpos hb (le_add_of_nonneg_left ha.le)
    (by norm_num : (-3 / 4 : ℝ) ≤ 0)
  calc
    _ = (a + b) ^ (-3 / 4 : ℝ) * (a + b) ^ (-3 / 4 : ℝ) := by
      rw [← Real.rpow_add (add_pos ha hb)]; congr 1 ; norm_num
    _ ≤ _ := mul_le_mul h₁ h₂ (Real.rpow_nonneg (add_pos ha hb).le _)
      (Real.rpow_nonneg ha.le _)
omit [DecidableEq Face] [DecidableEq Edge] in

theorem graphIntegrand_nonneg (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (x : Face → ℝ) (z : FreeSide d → ℝ) : 0 ≤ graphIntegrand d S x z := by
  unfold graphIntegrand
  split_ifs with hz
  · exact mul_nonneg (Finset.prod_nonneg (fun f _ => (hz ⟨f, none⟩).le))
      (Finset.prod_nonneg (fun e _ => Real.rpow_nonneg
        (add_nonneg (hz (S.sides (e, false))).le (hz (S.sides (e, true))).le) _))
  · exact le_rfl

end
end GinibreProducts.Estimates
