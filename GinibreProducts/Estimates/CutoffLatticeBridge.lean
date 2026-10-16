import GinibreProducts.Estimates.FaceGrid
import GinibreProducts.Estimates.GraphCutoff
import GinibreProducts.Estimates.NaturalGrid
import GinibreProducts.Estimates.NaturalMesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The cutoff face sum is the actual fixed-box lattice quadrature

The denominator of the box lattice is the natural number `floor a`.  Its
coordinates are multiplied by `floor a / a`, recovering the literal side
coordinates `m / a`.  The factor `(floor a / a)^D` accounts for the difference
between the physical normalization and the integer-mesh normalization.
-/

set_option autoImplicit false
open scoped BigOperators Pointwise NNReal

namespace GinibreProducts.Estimates
noncomputable section

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

/-- Physical coordinates of an arbitrary rectangular integer grid array. -/
def uniformFaceGridCoordinate (d : Face → ℕ) {B : ℕ} (a : ℝ)
    (m : UniformFaceGrid d B) : FreeSide d → ℝ :=
  fun q => ((m q).val : ℝ) / a

/-- The cutoff graph sum with its physical free-coordinate normalization. -/
def normalizedCutoffGraphSideSum (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (η : ℝ) (τ : ℝ≥0)
    (a : ℝ) (n : Face → ℕ) : ℝ :=
  a ^ (-(Fintype.card (FreeSide d) : ℝ)) *
    ∑ m : AdmissibleFaceCounts d n,
      gatedGraphKernel d S η τ (fun f => (n f : ℝ) / a)
        (rescaledFaceCounts d n a m)

omit [DecidableEq Face] [DecidableEq Edge] in

/-- A grid point at which the cutoff kernel is nonzero satisfies the exact
face inequalities.  This justifies extension by zero to the full box grid. -/
theorem faceGridAdmissible_of_gatedGraphKernel_ne_zero
    (d n : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (τ : ℝ≥0)
    {B : ℕ} {m : UniformFaceGrid d B}
    (hm : gatedGraphKernel d S η τ (fun f => (n f : ℝ) / a)
      (uniformFaceGridCoordinate d a m) ≠ 0) :
    faceGridAdmissible d n m := by
  have hpos := support_gatedGraphKernel_subset_positiveFaceFiber d S hη τ
    (fun f => (n f : ℝ) / a) hm
  have hs := positiveFaceFiber_subset_faceSimplex d (fun f => (n f : ℝ) / a) hpos
  intro f
  have hf := (hs f).2
  change (∑ i : Fin (d f), ((m ⟨f, i⟩).val : ℝ) / a) ≤ (n f : ℝ) / a at hf
  rw [← Finset.sum_div] at hf
  have hcast : (∑ i : Fin (d f), ((m ⟨f, i⟩).val : ℝ)) ≤ (n f : ℝ) :=
    (div_le_div_iff_of_pos_right ha).mp hf
  exact_mod_cast hcast

omit [DecidableEq Edge] in

/-- The cutoff sum may be extended to a rectangular integer grid, with no
extra boundary contribution. -/
theorem sum_gatedGraphKernel_eq_uniformFaceGrid (d n : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {η a : ℝ}
    (hη : 0 < η) (ha : 0 < a) (τ : ℝ≥0)
    (B : ℕ) (hB : ∀ f, n f ≤ B) :
    (∑ m : AdmissibleFaceCounts d n,
      gatedGraphKernel d S η τ (fun f => (n f : ℝ) / a)
        (rescaledFaceCounts d n a m)) =
      ∑ m : UniformFaceGrid d B,
        gatedGraphKernel d S η τ (fun f => (n f : ℝ) / a)
          (uniformFaceGridCoordinate d a m) := by
  classical
  let F : UniformFaceGrid d B → ℝ := fun m =>
    gatedGraphKernel d S η τ (fun f => (n f : ℝ) / a)
      (uniformFaceGridCoordinate d a m)
  have hz : (∑ m : {m : UniformFaceGrid d B // ¬ faceGridAdmissible d n m},
      F m.val) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    by_contra h
    exact m.property (faceGridAdmissible_of_gatedGraphKernel_ne_zero d n S
      hη ha τ h)
  have hsplit := Fintype.sum_subtype_add_sum_subtype (faceGridAdmissible d n) F
  rw [hz, add_zero] at hsplit
  have hcoord (m : AdmissibleFaceCounts d n) :
      uniformFaceGridCoordinate d a ((faceCountsGridEquiv d n B hB m).val) =
        rescaledFaceCounts d n a m := by
    funext q
    change ((((faceCountsGridEquiv d n B hB m).val q).val : ℝ) / a) =
      ((m.val q.1 q.2).val : ℝ) / a
    rw [faceCountsGridEquiv_apply_val]
  calc
    _ = ∑ m : {m : UniformFaceGrid d B // faceGridAdmissible d n m}, F m.val := by
      calc
        _ = ∑ m : AdmissibleFaceCounts d n,
            F ((faceCountsGridEquiv d n B hB m).val) := by
          apply Finset.sum_congr rfl
          intro m _
          change gatedGraphKernel d S η τ (fun f => (n f : ℝ) / a)
              (rescaledFaceCounts d n a m) =
            gatedGraphKernel d S η τ (fun f => (n f : ℝ) / a)
              (uniformFaceGridCoordinate d a ((faceCountsGridEquiv d n B hB m).val))
          rw [hcoord m]
        _ = _ := (faceCountsGridEquiv d n B hB).sum_comp (fun m => F m.val)
    _ = _ := hsplit

omit [Fintype Face] [DecidableEq Face] in
/-- The single rectangular grid contains every actual face count in a compact
perimeter window. -/
theorem faceCounts_le_naturalGridBound (n : Face → ℕ)
    {a M : ℝ} (ha : 2 ≤ a) (_hM : 0 ≤ M)
    (hn : ∀ f, (n f : ℝ) / a ≤ M) (f : Face) :
    n f ≤ Nat.floor ((naturalMeshIndex a : ℝ) * (2 * M + 1)) := by
  have ha0 : 0 < a := by linarith
  have hb0 : (0 : ℝ) ≤ naturalMeshIndex a := Nat.cast_nonneg _
  have hfloor := naturalMeshIndex_lower ha
  have hn' := (div_le_iff₀ ha0).mp (hn f)
  apply Nat.le_floor
  nlinarith

omit [Fintype Face] [DecidableEq Face] in
/-- The box coordinate, after the small dilation, is exactly the physical
coordinate of the original integer count. -/
theorem dilated_naturalGridCoordinate (d : Face → ℕ) {a : ℝ} (ha : 2 ≤ a)
    {L : ℝ} (m : naturalGridIndices (FreeSide d) (naturalMeshIndex a) L) :
    (fun q => naturalMeshRatio a *
      naturalGridCoordinate (naturalMeshIndex a) m q) =
        uniformFaceGridCoordinate d a m := by
  funext q
  exact (naturalMesh_coordinate ha ((m q).val : ℝ)).symm

/-- The normalization conversion is exact, including dimension zero. -/
theorem naturalMesh_normalization (D : ℕ) {a : ℝ} (ha : 2 ≤ a) :
    a ^ (-(D : ℝ)) =
      (naturalMeshRatio a) ^ D / (naturalMeshIndex a : ℝ) ^ D := by
  have ha0 : 0 < a := by linarith
  have hb0 : (naturalMeshIndex a : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (naturalMeshIndex_pos ha))
  rw [Real.rpow_neg ha0.le, Real.rpow_natCast]
  unfold naturalMeshRatio
  rw [div_pow]
  field_simp [ha0.ne', hb0]

omit [DecidableEq Edge] in

/-- Exact identity between the physical cutoff face sum and the actual
integer-lattice quadrature on one fixed box. -/
theorem normalizedCutoffGraphSideSum_eq_integerLatticeQuadrature
    (d n : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    {η a M : ℝ} (hη : 0 < η) (ha : 2 ≤ a) (hM : 0 ≤ M)
    (hn : ∀ f, (n f : ℝ) / a ≤ M) (τ : ℝ≥0) :
    normalizedCutoffGraphSideSum d S η τ a n =
      (naturalMeshRatio a) ^ Fintype.card (FreeSide d) *
        integerLatticeQuadrature
          (Set.Icc (0 : FreeSide d → ℝ) (fun _ => 2 * M + 1))
          (fun (_ : Unit) z => gatedGraphKernel d S η τ
            (fun f => (n f : ℝ) / a) (fun q => naturalMeshRatio a * z q))
          (naturalMeshIndex a) () := by
  classical
  have ha0 : 0 < a := by linarith
  have hL : 0 ≤ 2 * M + 1 := by linarith
  have hquad :
      integerLatticeQuadrature
        (Set.Icc (0 : FreeSide d → ℝ) (fun _ => 2 * M + 1))
        (fun (_ : Unit) z => gatedGraphKernel d S η τ
          (fun f => (n f : ℝ) / a) (fun q => naturalMeshRatio a * z q))
        (naturalMeshIndex a) () =
      (∑ m : UniformFaceGrid d (Nat.floor ((naturalMeshIndex a : ℝ) * (2 * M + 1))),
        gatedGraphKernel d S η τ (fun f => (n f : ℝ) / a)
          (uniformFaceGridCoordinate d a m)) /
        (naturalMeshIndex a : ℝ) ^ Fintype.card (FreeSide d) := by
    rw [integerLatticeQuadrature_box_eq_sum (naturalMeshIndex_pos ha) hL]
    apply congrArg (fun t : ℝ => t / (naturalMeshIndex a : ℝ) ^ Fintype.card (FreeSide d))
    apply Finset.sum_congr rfl
    intro m _
    exact congrArg (gatedGraphKernel d S η τ (fun f => (n f : ℝ) / a))
      (dilated_naturalGridCoordinate d ha (L := 2 * M + 1) m)
  unfold normalizedCutoffGraphSideSum
  rw [sum_gatedGraphKernel_eq_uniformFaceGrid d n S hη ha0 τ
    (Nat.floor ((naturalMeshIndex a : ℝ) * (2 * M + 1)))
    (faceCounts_le_naturalGridBound n ha hM hn), hquad]
  rw [naturalMesh_normalization _ ha]
  ring

end
end GinibreProducts.Estimates
