import GinibreProducts.Estimates.UniformQuadrature
import Mathlib.Analysis.BoxIntegral.UnitPartition

/-!
# Finite arrays and the actual lattice points of a box

For a positive integer denominator, the lattice points of the closed box
`[0,L]^ι` are exactly the coordinate arrays `m / b`, with each integer entry
between zero and `floor (b * L)`.  The equivalence below reindexes the actual
lattice quadrature as an ordinary finite sum.
-/

set_option autoImplicit false
open scoped BigOperators Pointwise

namespace GinibreProducts.Estimates
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The fixed closed coordinate box. -/
def naturalGridBox (ι : Type*) (L : ℝ) : Set (ι → ℝ) :=
  Set.Icc 0 (fun _ => L)

/-- Integer coordinate arrays for the grid of denominator `b` in `[0,L]^ι`. -/
abbrev naturalGridIndices (ι : Type*) (b : ℕ) (L : ℝ) :=
  ι → Fin (Nat.floor ((b : ℝ) * L) + 1)

/-- The actual integer-lattice sample points in the fixed box. -/
abbrev naturalGridLatticePoints (ι : Type*) [Fintype ι] (b : ℕ) (L : ℝ) :=
  ↥(naturalGridBox ι L ∩ (b : ℝ)⁻¹ • standardIntegerLattice ι)

/-- The real coordinate represented by an integer array. -/
def naturalGridCoordinate (b : ℕ) {L : ℝ}
    (m : naturalGridIndices ι b L) : ι → ℝ :=
  fun q => ((m q : ℕ) : ℝ) / (b : ℝ)
omit [Fintype ι] in

theorem naturalGridCoordinate_mem_box {b : ℕ} (hb : 0 < b)
    {L : ℝ} (hL : 0 ≤ L) (m : naturalGridIndices ι b L) :
    naturalGridCoordinate b m ∈ naturalGridBox ι L := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  constructor
  · intro q
    exact div_nonneg (Nat.cast_nonneg _) hbR.le
  · intro q
    apply (div_le_iff₀ hbR).mpr
    have hm : (m q : ℕ) ≤ Nat.floor ((b : ℝ) * L) :=
      Nat.le_of_lt_succ (m q).isLt
    simpa only [mul_comm] using
      (Nat.cast_le.mpr hm).trans (Nat.floor_le (mul_nonneg hbR.le hL))

theorem naturalGridCoordinate_mem_lattice {b : ℕ} (hb : 0 < b)
    {L : ℝ} (m : naturalGridIndices ι b L) :
    naturalGridCoordinate b m ∈ (b : ℝ)⁻¹ • standardIntegerLattice ι := by
  letI : NeZero b := ⟨Nat.ne_of_gt hb⟩
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  change naturalGridCoordinate b m ∈ (b : ℝ)⁻¹ •
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))
  apply BoxIntegral.unitPartition.mem_smul_span_iff.mpr
  intro q
  refine ⟨((m q : ℕ) : ℤ), ?_⟩
  change (((m q : ℕ) : ℤ) : ℝ) =
    (b : ℝ) * (((m q : ℕ) : ℝ) / (b : ℝ))
  rw [Int.cast_natCast, mul_div_cancel₀ _ hbR]

/-- The coordinate array regarded as an actual sample point. -/
def naturalGridPoint {b : ℕ} (hb : 0 < b) {L : ℝ} (hL : 0 ≤ L)
    (m : naturalGridIndices ι b L) : naturalGridLatticePoints ι b L :=
  ⟨naturalGridCoordinate b m,
    naturalGridCoordinate_mem_box hb hL m, naturalGridCoordinate_mem_lattice hb m⟩

@[simp]
theorem naturalGridPoint_coe {b : ℕ} (hb : 0 < b) {L : ℝ} (hL : 0 ≤ L)
    (m : naturalGridIndices ι b L) :
    (naturalGridPoint hb hL m : ι → ℝ) = naturalGridCoordinate b m := rfl

theorem naturalGridPoint_injective {b : ℕ} (hb : 0 < b)
    {L : ℝ} (hL : 0 ≤ L) :
    Function.Injective (naturalGridPoint (ι := ι) hb hL) := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  intro m n h
  funext q
  apply Fin.ext
  apply Nat.cast_injective (R := ℝ)
  have hq := congrArg (fun z : naturalGridLatticePoints ι b L => z.1 q) h
  change ((m q : ℕ) : ℝ) / (b : ℝ) = ((n q : ℕ) : ℝ) / (b : ℝ) at hq
  exact (div_left_inj' hbR).mp hq

private theorem exists_nat_of_nonneg_mem_integerRange {x : ℝ} (hx : 0 ≤ x)
    (hint : x ∈ Set.range (algebraMap ℤ ℝ)) :
    ∃ n : ℕ, (n : ℝ) = x := by
  obtain ⟨k, hk⟩ := hint
  have hkR : (k : ℝ) = x := hk
  have hk0 : (0 : ℤ) ≤ k := Int.cast_nonneg_iff.mp (hkR.symm ▸ hx)
  refine ⟨k.toNat, ?_⟩
  calc
    (k.toNat : ℝ) = (((k.toNat : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
    _ = (k : ℝ) := congrArg (fun j : ℤ => (j : ℝ)) (Int.toNat_of_nonneg hk0)
    _ = x := hkR

theorem naturalGridPoint_surjective {b : ℕ} (hb : 0 < b)
    {L : ℝ} (hL : 0 ≤ L) :
    Function.Surjective (naturalGridPoint (ι := ι) hb hL) := by
  classical
  letI : NeZero b := ⟨Nat.ne_of_gt hb⟩
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  intro z
  have hlat : ∀ q, (b : ℝ) * z.1 q ∈ Set.range (algebraMap ℤ ℝ) := by
    apply BoxIntegral.unitPartition.mem_smul_span_iff.mp
    exact z.2.2
  have hnat : ∀ q, ∃ n : ℕ, (n : ℝ) = (b : ℝ) * z.1 q := by
    intro q
    exact exists_nat_of_nonneg_mem_integerRange
      (mul_nonneg hbR.le (z.2.1.1 q)) (hlat q)
  let m : ι → ℕ := fun q => Classical.choose (hnat q)
  have hm (q : ι) : (m q : ℝ) = (b : ℝ) * z.1 q :=
    Classical.choose_spec (hnat q)
  have hm_le (q : ι) : m q ≤ Nat.floor ((b : ℝ) * L) := by
    apply Nat.le_floor
    rw [hm q]
    exact mul_le_mul_of_nonneg_left (z.2.1.2 q) hbR.le
  refine ⟨fun q => ⟨m q, Nat.lt_succ_of_le (hm_le q)⟩, ?_⟩
  apply Subtype.ext
  funext q
  change (m q : ℝ) / (b : ℝ) = z.1 q
  exact (div_eq_iff hbR.ne').mpr ((hm q).trans (mul_comm _ _))

/-- Finite integer arrays are exactly the actual lattice points of the box. -/
def naturalGridEquiv {b : ℕ} (hb : 0 < b) {L : ℝ} (hL : 0 ≤ L) :
    naturalGridIndices ι b L ≃ naturalGridLatticePoints ι b L :=
  Equiv.ofBijective (naturalGridPoint hb hL)
    ⟨naturalGridPoint_injective hb hL, naturalGridPoint_surjective hb hL⟩

@[simp]
theorem naturalGridEquiv_apply_coe {b : ℕ} (hb : 0 < b)
    {L : ℝ} (hL : 0 ≤ L) (m : naturalGridIndices ι b L) :
    (naturalGridEquiv hb hL m : ι → ℝ) = naturalGridCoordinate b m := rfl

variable [DecidableEq ι]

/-- Reindexing the actual lattice sum by its finite integer arrays. -/
theorem tsum_naturalGridLattice_eq_sum {b : ℕ} (hb : 0 < b)
    {L : ℝ} (hL : 0 ≤ L) (f : (ι → ℝ) → ℝ) :
    (∑' z : naturalGridLatticePoints ι b L, f z.1) =
      ∑ m : naturalGridIndices ι b L, f (naturalGridCoordinate b m) := by
  classical
  simpa only [tsum_fintype, naturalGridEquiv_apply_coe] using
    ((naturalGridEquiv hb hL).tsum_eq (fun z => f z.1)).symm

/-- The normalized actual lattice quadrature on a box is its finite array sum. -/
theorem integerLatticeQuadrature_box_eq_sum {P : Type*} {b : ℕ} (hb : 0 < b)
    {L : ℝ} (hL : 0 ≤ L) (F : P → (ι → ℝ) → ℝ) (p : P) :
    integerLatticeQuadrature (Set.Icc (0 : ι → ℝ) (fun _ => L)) F b p =
      (∑ m : ι → Fin (Nat.floor ((b : ℝ) * L) + 1),
        F p (fun q => ((m q : ℕ) : ℝ) / (b : ℝ))) /
        (b : ℝ) ^ Fintype.card ι := by
  classical
  change (∑' z : naturalGridLatticePoints ι b L, F p z.1) /
      (b : ℝ) ^ Fintype.card ι = _
  exact congrArg (fun r : ℝ => r / (b : ℝ) ^ Fintype.card ι)
    (tsum_naturalGridLattice_eq_sum hb hL (F p))

end
end GinibreProducts.Estimates
