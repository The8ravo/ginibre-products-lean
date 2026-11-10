import GinibreProducts.Limits.RetainedGraphIntegral
import GinibreProducts.Estimates.NaturalMesh

/-!
# The integer mesh of a retained marked diagram

The independent counts are the lengths of the actual strip sides. Each
marked-corner count is the remaining length of its face.
-/

set_option autoImplicit false
open scoped BigOperators Pointwise

namespace GinibreProducts.Estimates

/-- A nonnegative integer coordinate array indexes each lattice point in the box once. -/
theorem integerLatticeQuadrature_box_eq_sum {ι P : Type*} [Fintype ι] [DecidableEq ι]
    {b : ℕ} (hb : 0 < b) {L : ℝ} (hL : 0 ≤ L) (F : P → (ι → ℝ) → ℝ) (p : P) :
    integerLatticeQuadrature (Set.Icc (0 : ι → ℝ) (fun _ => L)) F b p =
      (∑ m : ι → Fin (Nat.floor ((b : ℝ) * L) + 1),
        F p (fun q => ((m q : ℕ) : ℝ) / (b : ℝ))) / (b : ℝ) ^ Fintype.card ι := by
  classical
  letI : NeZero b := ⟨hb.ne'⟩
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  let Grid := ι → Fin (Nat.floor ((b : ℝ) * L) + 1)
  let Lattice := ↥(Set.Icc (0 : ι → ℝ) (fun _ => L) ∩ (b : ℝ)⁻¹ • standardIntegerLattice ι)
  let coord (m : Grid) (q : ι) : ℝ := ((m q : ℕ) : ℝ) / b
  let point (m : Grid) : Lattice := by
    refine ⟨coord m, ⟨⟨fun q => div_nonneg (Nat.cast_nonneg _) hbR.le, ?_⟩, ?_⟩⟩
    · intro q
      apply (div_le_iff₀ hbR).mpr
      have hm : ((m q : ℕ) : ℝ) ≤ (Nat.floor ((b : ℝ) * L) : ℝ) :=
        Nat.cast_le.mpr (Nat.le_of_lt_succ (m q).isLt)
      simpa only [mul_comm] using hm.trans (Nat.floor_le (mul_nonneg hbR.le hL))
    · apply BoxIntegral.unitPartition.mem_smul_span_iff.mpr
      intro q
      refine ⟨(m q : ℕ), ?_⟩
      change (((m q : ℕ) : ℤ) : ℝ) = (b : ℝ) * (((m q : ℕ) : ℝ) / b)
      rw [Int.cast_natCast, mul_div_cancel₀ _ hbR.ne']
  let e : Grid ≃ Lattice := Equiv.ofBijective point <| by
    constructor
    · intro m n h
      funext q
      apply Fin.ext
      apply Nat.cast_injective (R := ℝ)
      exact (div_left_inj' hbR.ne').mp (congrArg (fun z : Lattice => z.1 q) h)
    · intro z
      have hlat : ∀ q, ∃ k : ℤ, (k : ℝ) = (b : ℝ) * z.1 q :=
        BoxIntegral.unitPartition.mem_smul_span_iff.mp z.2.2
      choose k hk using hlat
      have hnat (q : ι) : ((k q).toNat : ℝ) = (b : ℝ) * z.1 q := by
        have hnonneg : 0 ≤ k q := Int.cast_nonneg_iff.mp <| by
          rw [hk q]
          exact mul_nonneg hbR.le (z.2.1.1 q)
        rw [← hk q, ← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
      have hle (q : ι) : (k q).toNat ≤ Nat.floor ((b : ℝ) * L) :=
        Nat.le_floor <| (hnat q).trans_le (mul_le_mul_of_nonneg_left (z.2.1.2 q) hbR.le)
      refine ⟨fun q => ⟨(k q).toNat, Nat.lt_succ_of_le (hle q)⟩, Subtype.ext ?_⟩
      funext q
      exact (div_eq_iff hbR.ne').mpr ((hnat q).trans (mul_comm _ _))
  unfold integerLatticeQuadrature
  apply congrArg (fun x : ℝ => x / (b : ℝ) ^ Fintype.card ι)
  have hcoord (m : Grid) : (e m).1 = coord m := rfl
  simpa only [tsum_fintype, hcoord, coord] using (e.tsum_eq (fun z => F p z.1)).symm

end GinibreProducts.Estimates

namespace GinibreProducts.Limits.RetainedGraphIntegral
noncomputable section

open Ribbon Ribbon.ActualMapClass Estimates

variable {E s V : ℕ} (A : RetainedMarkedMap E s V)

local instance : Fintype A.map.Side := Fintype.ofFinite _
local instance : DecidableEq A.map.Side := Classical.decEq _
local instance : DecidableEq A.map.Edge := Classical.decEq _

def countOnFace (m : A.map.Side → ℕ) (r : Fin s) : ℕ :=
  ∑ σ with sideFace A σ = r, m σ

def countOnEdge (m : A.map.Side → ℕ) (e : A.map.Edge) : ℕ :=
  ∑ σ with A.map.sideEdge σ = e, m σ

def countAtCorner (n : Fin s → ℕ) (m : A.map.Side → ℕ) (r : Fin s) : ℕ :=
  n r - countOnFace A m r

/-- All independent side counts for the prescribed face lengths. -/
def AdmissibleCounts (n : Fin s → ℕ) :=
  {m : ∀ σ : A.map.Side, Fin (n (sideFace A σ) + 1) //
    ∀ r, countOnFace A (fun σ => (m σ).val) r ≤ n r}

instance (n : Fin s → ℕ) : Fintype (AdmissibleCounts A n) := by
  classical
  unfold AdmissibleCounts
  infer_instance

def sideCountCoord (a : ℝ) (n : Fin s → ℕ) (m : AdmissibleCounts A n) :
    A.map.Side → ℝ :=
  fun σ => ((m.val σ).val : ℝ) / a

theorem faceLength_countCoord (a : ℝ) (m : A.map.Side → ℕ) (r : Fin s) :
    faceLength A (fun σ => (m σ : ℝ) / a) r = (countOnFace A m r : ℝ) / a := by
  simp only [faceLength, countOnFace, Nat.cast_sum, Finset.sum_div]

theorem edgeLength_countCoord (a : ℝ) (m : A.map.Side → ℕ) (e : A.map.Edge) :
    edgeLength A (fun σ => (m σ : ℝ) / a) e = (countOnEdge A m e : ℝ) / a := by
  simp only [edgeLength, countOnEdge, Nat.cast_sum, Finset.sum_div]

theorem cornerLength_sideCountCoord (a : ℝ) (n : Fin s → ℕ)
    (m : AdmissibleCounts A n) (r : Fin s) :
    cornerLength A (fun i => (n i : ℝ) / a) (sideCountCoord A a n m) r =
      (countAtCorner A n (fun σ => (m.val σ).val) r : ℝ) / a := by
  change (n r : ℝ) / a -
      faceLength A (fun σ => ((m.val σ).val : ℝ) / a) r = _
  rw [faceLength_countCoord, countAtCorner, Nat.cast_sub (m.property r), sub_div]

private def gridAdmissible (n : Fin s → ℕ) {B : ℕ}
    (m : A.map.Side → Fin (B + 1)) : Prop :=
  ∀ r, countOnFace A (fun σ => (m σ).val) r ≤ n r

private def admissibleEquivGrid (n : Fin s → ℕ) (B : ℕ)
    (hB : ∀ r, n r ≤ B) :
    AdmissibleCounts A n ≃ {m : A.map.Side → Fin (B + 1) // gridAdmissible A n m} where
  toFun m :=
    ⟨fun σ => ⟨(m.val σ).val, Nat.lt_succ_of_le
      ((Nat.le_of_lt_succ (m.val σ).isLt).trans (hB (sideFace A σ)))⟩, m.property⟩
  invFun m := by
    let u : ∀ σ : A.map.Side, Fin (n (sideFace A σ) + 1) := fun σ =>
      ⟨(m.val σ).val, Nat.lt_succ_of_le
        ((Finset.single_le_sum (f := fun τ => (m.val τ).val)
          (fun _ _ => Nat.zero_le _)
          (show σ ∈ Finset.univ.filter (fun τ => sideFace A τ = sideFace A σ) from
            Finset.mem_filter.mpr ⟨Finset.mem_univ σ, rfl⟩)).trans
          (m.property (sideFace A σ)))⟩
    exact ⟨u, m.property⟩
  left_inv m := by
    apply Subtype.ext
    funext σ
    apply Fin.ext
    rfl
  right_inv m := by
    apply Subtype.ext
    funext σ
    apply Fin.ext
    rfl

private theorem sum_admissible_eq_sum_grid (n : Fin s → ℕ) (B : ℕ)
    (hB : ∀ r, n r ≤ B) {a : ℝ} (ha : 0 < a)
    (F : (A.map.Side → ℝ) → ℝ)
    (hF : ∀ y, F y ≠ 0 → ∀ r, faceLength A y r ≤ (n r : ℝ) / a) :
    (∑ m : AdmissibleCounts A n, F (sideCountCoord A a n m)) =
      ∑ m : A.map.Side → Fin (B + 1), F (fun σ => ((m σ).val : ℝ) / a) := by
  classical
  let G : (A.map.Side → Fin (B + 1)) → ℝ := fun m =>
    F (fun σ => ((m σ).val : ℝ) / a)
  have hzero : (∑ m : {m : A.map.Side → Fin (B + 1) // ¬gridAdmissible A n m},
      G m.val) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    by_contra hne
    apply m.property
    intro r
    have h := hF _ hne r
    rw [faceLength_countCoord] at h
    exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right ha).mp h)
  have hsplit := Fintype.sum_subtype_add_sum_subtype (gridAdmissible A n) G
  rw [hzero, add_zero] at hsplit
  exact ((admissibleEquivGrid A n B hB).sum_comp (fun m => G m.val)).trans hsplit

/-- Sampling a kernel supported on the face constraints is the exact finite
sum on the integer lattice. Its normalizing factor uses every actual side. -/
theorem normalized_sum_eq_integerLatticeQuadrature (n : Fin s → ℕ)
    {a M : ℝ} (ha : 2 ≤ a) (hM : 0 ≤ M)
    (hn : ∀ r, (n r : ℝ) / a ≤ M)
    (F : (A.map.Side → ℝ) → ℝ)
    (hF : ∀ y, F y ≠ 0 → ∀ r, faceLength A y r ≤ (n r : ℝ) / a) :
    a ^ (-(Fintype.card A.map.Side : ℝ)) *
      (∑ m : AdmissibleCounts A n, F (sideCountCoord A a n m)) =
      naturalMeshRatio a ^ Fintype.card A.map.Side *
        integerLatticeQuadrature
          (Set.Icc (0 : A.map.Side → ℝ) (fun _ => 2 * M + 1))
          (fun (_ : Unit) z => F (fun σ => naturalMeshRatio a * z σ))
          (naturalMeshIndex a) () := by
  classical
  have haPos : 0 < a := by linarith
  have hbPos : (0 : ℝ) < naturalMeshIndex a := Nat.cast_pos.mpr (naturalMeshIndex_pos ha)
  have hB (r : Fin s) : n r ≤ Nat.floor ((naturalMeshIndex a : ℝ) * (2 * M + 1)) := by
    have h := (div_le_iff₀ haPos).mp (hn r)
    have hFloor := naturalMeshIndex_lower ha
    apply Nat.le_floor
    nlinarith
  have hScale : a ^ (-(Fintype.card A.map.Side : ℝ)) =
      naturalMeshRatio a ^ Fintype.card A.map.Side /
        (naturalMeshIndex a : ℝ) ^ Fintype.card A.map.Side := by
    rw [Real.rpow_neg haPos.le, Real.rpow_natCast, naturalMeshRatio, div_pow]
    field_simp [haPos.ne', hbPos.ne']
  rw [integerLatticeQuadrature_box_eq_sum (naturalMeshIndex_pos ha) (by linarith)]
  simp_rw [← naturalMesh_coordinate ha]
  rw [sum_admissible_eq_sum_grid A n _ hB haPos F hF, hScale]
  ring

end
end GinibreProducts.Limits.RetainedGraphIntegral
