import GinibreProducts.Estimates.SingularRegularStability
import GinibreProducts.Estimates.FaceLattice
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.RingTheory.PowerSeries.Basic

/-! The lattice for retained diagrams has two strip coordinates per edge
and one separate restored-corner coordinate per face. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

open Estimates

/-- Recover the marked count in one literal face-count fiber. -/
def singleFaceSideCount {d n : ℕ} (m : SingleFaceCounts d n)
    (i : Option (Fin d)) : ℕ :=
  match i with
  | none => n - ∑ j, (m.val j).val
  | some j => (m.val j).val

theorem sum_singleFaceSideCount {d n : ℕ} (m : SingleFaceCounts d n) :
    (∑ i, singleFaceSideCount m i) = n := by
  simp only [Fintype.sum_option, singleFaceSideCount]
  exact Nat.sub_add_cancel m.property

/-- A finite face convolution with the original side occurrences as indices. -/
def singleFaceKernelSum (d n : ℕ) (w : Option (Fin d) → ℕ → ℝ) : ℝ :=
  ∑ m : SingleFaceCounts d n, ∏ i, w i (singleFaceSideCount m i)

variable {Face : Type*} [Fintype Face] [DecidableEq Face] in

/-- Any product of independent side weights factors over the literal face
constraints, with no lost coordinate or additional multiplicity. -/
theorem sum_literalSideCounts_prod (d n : Face → ℕ)
    (w : FaceSide d → ℕ → ℝ) :
    (∑ m : LiteralSideCounts d n, ∏ σ, w σ (m.val σ)) =
      ∏ f, singleFaceKernelSum (d f) (n f) (fun i => w ⟨f, i⟩) := by
  classical
  have hCount (m : AdmissibleFaceCounts d n) (f : Face) (i : Option (Fin (d f))) :
      (sideCountFiberEquiv d n m).val ⟨f, i⟩ =
        singleFaceSideCount (admissibleFaceCountsEquivPi d n m f) i := by
    cases i <;> rfl
  rw [← (sideCountFiberEquiv d n).sum_comp (fun m => ∏ σ, w σ (m.val σ))]
  simp only [Fintype.prod_sigma]
  simp_rw [hCount]
  exact sum_admissibleFaceCounts_prod d n
    (fun f m => ∏ i, w ⟨f, i⟩ (singleFaceSideCount m i))

/-- The actual face counts are exactly all finitely supported assignments
whose total is the prescribed perimeter. -/
def singleFaceCountsEquivAntidiag (d n : ℕ) :
    SingleFaceCounts d n ≃
      ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Option (Fin d))) n) where
  toFun m := ⟨Finsupp.equivFunOnFinite.symm (singleFaceSideCount m), by
    simpa only [Finset.mem_finsuppAntidiag, Finsupp.coe_equivFunOnFinite_symm,
      Finset.subset_univ, and_true] using sum_singleFaceSideCount m⟩
  invFun l :=
    have hsum : (∑ i, l.val i) = n := (Finset.mem_finsuppAntidiag.mp l.property).1
    ⟨fun j => ⟨l.val (some j), Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := l.val) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (some j))).trans_eq hsum)⟩, by
      rw [Fintype.sum_option] at hsum
      change (∑ j : Fin d, l.val (some j)) ≤ n
      omega⟩
  left_inv _ := rfl
  right_inv l := by
    apply Subtype.ext
    ext i
    cases i with
    | some j => rfl
    | none =>
      have hsum : (∑ i, l.val i) = n := (Finset.mem_finsuppAntidiag.mp l.property).1
      simp only [Fintype.sum_option] at hsum
      change n - ∑ j : Fin d, l.val (some j) = l.val none
      omega

/-- The face convolution is literally a coefficient of the finite product
over its original side occurrences.  No analytic evaluation is involved. -/
theorem singleFaceKernelSum_eq_coeff_prod (d n : ℕ)
    (w : Option (Fin d) → ℕ → ℝ) :
    singleFaceKernelSum d n w =
      PowerSeries.coeff n (∏ i : Option (Fin d), PowerSeries.mk (w i)) := by
  classical
  unfold singleFaceKernelSum
  rw [PowerSeries.coeff_prod]
  simp only [PowerSeries.coeff_mk]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply Fintype.sum_equiv (singleFaceCountsEquivAntidiag d n)
  intro m
  rfl

def markedCornerLatticeWeight (q : ℕ) : ℝ :=
  ((q : ℝ) + 1) ^ (-(1 : ℝ) / 2)

theorem markedCornerLatticeWeight_nonneg (q : ℕ) : 0 ≤ markedCornerLatticeWeight q := by
  unfold markedCornerLatticeWeight
  positivity

private theorem coeff_mul_mono_left {f g h : PowerSeries ℝ}
    (hfg : ∀ n, PowerSeries.coeff n f ≤ PowerSeries.coeff n g)
    (hh : ∀ n, 0 ≤ PowerSeries.coeff n h) (n : ℕ) :
    PowerSeries.coeff n (f * h) ≤ PowerSeries.coeff n (g * h) := by
  simp only [PowerSeries.coeff_mul]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hfg p.1) (hh p.2)

private theorem coeff_mul_nonneg {f g : PowerSeries ℝ}
    (hf : ∀ n, 0 ≤ PowerSeries.coeff n f) (hg : ∀ n, 0 ≤ PowerSeries.coeff n g)
    (n : ℕ) : 0 ≤ PowerSeries.coeff n (f * g) := by
  simpa using coeff_mul_mono_left (f := 0) (by simpa using hf) hg n

private theorem coeff_pow_nonneg {f : PowerSeries ℝ} (hf : ∀ n, 0 ≤ PowerSeries.coeff n f)
    (k n : ℕ) : 0 ≤ PowerSeries.coeff n (f ^ k) := by
  rw [PowerSeries.coeff_pow]
  exact Finset.sum_nonneg fun l _ => Finset.prod_nonneg fun i _ => hf (l i)

private theorem coeff_mk_mul (w : ℕ → ℝ) (f : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk w * f) =
      ∑ i ∈ Finset.range (n + 1), w i * PowerSeries.coeff (n - i) f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

private theorem coeff_mk_mul_le_of_bound (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : PowerSeries ℝ) (g : ℕ → ℝ) (C : ℝ)
    (hf : ∀ n, PowerSeries.coeff n f ≤ C * g n) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk w * f) ≤
      C * ∑ i ∈ Finset.range (n + 1), w i * g (n - i) := by
  rw [coeff_mk_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hf _) (hw i)

private theorem singular_fractional_convolution_le (e : ℝ) (he : -(3 : ℝ) / 4 ≤ e) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), singularSideWeight i * fractionalWeight e (n - i)) ≤
      16 * fractionalWeight (e + 1 / 4) n := by
  simpa only [show (-1 / 2 : ℝ) + (e + 3 / 4) = e + 1 / 4 by ring] using
    fractionalWeight_convolution_of_singular_le he singularSideWeight singularSideWeight_nonneg
      (n - ·) (fun i _ => Nat.sub_le n i) (singularSideWeight_self_convolution_le n)

/-- A fixed power of the singular series has the expected power bound. -/
private theorem coeff_singularPow_fixed_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      PowerSeries.coeff n (PowerSeries.mk singularSideWeight ^ k) ≤
        C * fractionalWeight ((k : ℝ) / 4 - 1) n := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨1, by norm_num, fun n => ?_⟩
    norm_num [fractionalWeight, singularSideWeight]
  | succ k hk ih =>
    obtain ⟨C, hC, hb⟩ := ih
    let e : ℝ := (k : ℝ) / 4 - 1
    have he : -(3 : ℝ) / 4 ≤ e := by
      have h : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      dsimp [e]
      linarith
    have he' : e + 1 / 4 = ((k + 1 : ℕ) : ℝ) / 4 - 1 := by push_cast; dsimp [e]; ring
    refine ⟨16 * C, by positivity, fun n => ?_⟩
    rw [pow_succ', ← he']
    refine (coeff_mk_mul_le_of_bound _ singularSideWeight_nonneg _ _ C hb n).trans ?_
    calc
      _ ≤ C * (16 * fractionalWeight (e + 1 / 4) n) :=
        mul_le_mul_of_nonneg_left (singular_fractional_convolution_le e he n) hC.le
      _ = _ := by ring

private theorem coeff_regularPow_mul_le_of_bound
    (f : PowerSeries ℝ) (e C : ℝ) (he : -(3 : ℝ) / 4 ≤ e) (hC : 0 ≤ C)
    (hf : ∀ n, PowerSeries.coeff n f ≤ C * fractionalWeight e n) (r n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk sideWeight ^ r * f) ≤
      22 ^ r * C * fractionalWeight e n := by
  induction r generalizing n with
  | zero => simpa using hf n
  | succ r ih =>
    rw [pow_succ', mul_assoc]
    refine (coeff_mk_mul_le_of_bound _ sideWeight_nonneg _ _ _ ih n).trans ?_
    calc
      _ ≤ (22 ^ r * C) * (22 * fractionalWeight e n) :=
        mul_le_mul_of_nonneg_left (sideWeight_fractionalWeight_convolution_le e he n) (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- Splitting the marked coordinate into two virtual quarter-power
coordinates yields a coefficientwise majorant, also at degree zero. -/
private theorem markedCornerLatticeWeight_le_two_singular (n : ℕ) :
    markedCornerLatticeWeight n ≤ PowerSeries.coeff n (PowerSeries.mk singularSideWeight ^ 2) := by
  rw [pow_two, coeff_mk_mul]
  simp only [PowerSeries.coeff_mk]
  have hbase : 0 < (n : ℝ) + 1 := by positivity
  have hW (q : ℕ) (hq : q ≤ n) : singularSideWeight n ≤ singularSideWeight q := by
    unfold singularSideWeight
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hq 1) (by norm_num)
  calc
    markedCornerLatticeWeight n =
        ∑ _q ∈ Finset.range (n + 1), singularSideWeight n * singularSideWeight n := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      unfold markedCornerLatticeWeight singularSideWeight
      rw [← Real.rpow_add hbase, ← Real.rpow_one_add' hbase.le
        (by norm_num : (1 : ℝ) + (-(3 : ℝ) / 4 + -(3 : ℝ) / 4) ≠ 0)]
      norm_num
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q hq
      exact mul_le_mul (hW q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)))
        (hW (n - q) (Nat.sub_le n q)) (singularSideWeight_pos n).le
        (singularSideWeight_pos q).le

def markedCornerFaceKernel {d : ℕ} (R : Finset (Fin d)) :
    Option (Fin d) → ℕ → ℝ
  | none => markedCornerLatticeWeight
  | some i => if i ∈ R then sideWeight else singularSideWeight

theorem markedCornerFaceKernel_nonneg {d : ℕ} (R : Finset (Fin d))
    (i : Option (Fin d)) (n : ℕ) : 0 ≤ markedCornerFaceKernel R i n := by
  cases i with
  | none => exact markedCornerLatticeWeight_nonneg n
  | some i =>
    by_cases hi : i ∈ R
    · simp only [markedCornerFaceKernel, if_pos hi, sideWeight_nonneg]
    · simpa only [markedCornerFaceKernel, if_neg hi] using (singularSideWeight_pos n).le

/-- The distinguished corner adds two quarter-power factors to the
majorant, independently of the positions of the regular sides. -/
theorem markedCornerFaceSum_le_coeff (d n : ℕ) (R : Finset (Fin d)) :
    singleFaceKernelSum d n (markedCornerFaceKernel R) ≤
      PowerSeries.coeff n (PowerSeries.mk sideWeight ^ R.card *
        PowerSeries.mk singularSideWeight ^ (Rᶜ.card + 2)) := by
  classical
  let f : PowerSeries ℝ := PowerSeries.mk markedCornerLatticeWeight
  let g : PowerSeries ℝ := PowerSeries.mk singularSideWeight
  let h : PowerSeries ℝ := PowerSeries.mk sideWeight
  have hp : (∏ i : Fin d, PowerSeries.mk (markedCornerFaceKernel R (some i))) =
      h ^ R.card * g ^ Rᶜ.card := by
    have hi (i : Fin d) : PowerSeries.mk (markedCornerFaceKernel R (some i)) =
        if i ∈ R then h else g := by
      by_cases hm : i ∈ R <;> simp only [markedCornerFaceKernel, hm, if_true, if_false, g, h]
    simp_rw [hi]
    rw [Finset.prod_ite]
    have hfilter : ({i : Fin d | i ∉ R} : Finset (Fin d)) = Rᶜ := by ext i; simp
    simp [hfilter]
  rw [singleFaceKernelSum_eq_coeff_prod, Fintype.prod_option, hp]
  change PowerSeries.coeff n (f * (h ^ R.card * g ^ Rᶜ.card)) ≤
    PowerSeries.coeff n (h ^ R.card * g ^ (Rᶜ.card + 2))
  rw [show h ^ R.card * g ^ (Rᶜ.card + 2) = g ^ 2 * (h ^ R.card * g ^ Rᶜ.card) by
    rw [pow_add]; ac_rfl]
  refine coeff_mul_mono_left ?_ (coeff_mul_nonneg
    (coeff_pow_nonneg (by simp [h, sideWeight_nonneg]) _)
    (coeff_pow_nonneg (by simp [g, (singularSideWeight_pos _).le]) _)) n
  intro q
  simpa only [f, PowerSeries.coeff_mk, g] using
    markedCornerLatticeWeight_le_two_singular q

/-- The fixed-face power bound is uniform in the perimeter and regular-side
locations. The only dependence of the constant is on the number of singular sides. -/
theorem markedCornerFaceSum_bound (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (n : ℕ) (R : Finset (Fin d)), Rᶜ.card = l →
      singleFaceKernelSum d n (markedCornerFaceKernel R) ≤
        (22 : ℝ) ^ R.card * C * ((n : ℝ) + 1) ^ ((l : ℝ) / 4 - 1 / 2) := by
  obtain ⟨C, hC, hbound⟩ := coeff_singularPow_fixed_bound (l + 2) (by omega)
  refine ⟨C, hC, fun n R hR => ?_⟩
  have hExp : ((l + 2 : ℕ) : ℝ) / 4 - 1 = (l : ℝ) / 4 - 1 / 2 := by
    push_cast
    ring
  rw [hExp] at hbound
  apply (markedCornerFaceSum_le_coeff _ n R).trans
  rw [hR]
  exact coeff_regularPow_mul_le_of_bound _ _ C
    (by linarith [Nat.cast_nonneg (α := ℝ) l]) hC.le hbound R.card n

private def cutoffWeight (b : ℕ) (w : ℕ → ℝ) (q : ℕ) : ℝ :=
  if q ≤ b then w q else 0

private theorem cutoffWeight_nonneg (b : ℕ) {w : ℕ → ℝ}
    (hw : ∀ q, 0 ≤ w q) (q : ℕ) : 0 ≤ cutoffWeight b w q := by
  unfold cutoffWeight
  split_ifs
  · exact hw q
  · exact le_rfl

def markedCornerFaceBoundarySum (d n : ℕ) (i : Option (Fin d)) (b : ℕ) : ℝ :=
  singleFaceKernelSum d n
    (fun j => if j = i then cutoffWeight b (markedCornerFaceKernel ∅ j)
      else markedCornerFaceKernel ∅ j)

private theorem markedCornerFaceBoundarySum_le_singularCoeff (d n : ℕ)
    (i : Option (Fin d)) (b : ℕ) :
    markedCornerFaceBoundarySum d n i b ≤
      PowerSeries.coeff n (PowerSeries.mk (cutoffWeight b singularSideWeight) *
        PowerSeries.mk singularSideWeight ^ (d + 1)) := by
  classical
  let f : PowerSeries ℝ := PowerSeries.mk markedCornerLatticeWeight
  let g : PowerSeries ℝ := PowerSeries.mk singularSideWeight
  let gCut : PowerSeries ℝ := PowerSeries.mk (cutoffWeight b singularSideWeight)
  have hg (q : ℕ) : 0 ≤ PowerSeries.coeff q g := by simp [g, (singularSideWeight_pos q).le]
  have hCut (q : ℕ) : 0 ≤ PowerSeries.coeff q gCut := by
    simpa only [gCut, PowerSeries.coeff_mk] using
      cutoffWeight_nonneg b (fun t => (singularSideWeight_pos t).le) q
  have hfg (q : ℕ) : PowerSeries.coeff q f ≤ PowerSeries.coeff q (g ^ 2) := by
    simpa only [f, PowerSeries.coeff_mk, g] using
      markedCornerLatticeWeight_le_two_singular q
  rw [markedCornerFaceBoundarySum, singleFaceKernelSum_eq_coeff_prod, Fintype.prod_option]
  change _ ≤ PowerSeries.coeff n (gCut * g ^ (d + 1))
  cases i with
  | none =>
    simp only [Option.some_ne_none, if_false, markedCornerFaceKernel,
      Finset.notMem_empty, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change PowerSeries.coeff n (PowerSeries.mk (cutoffWeight b markedCornerLatticeWeight) * g ^ d)
      ≤ _
    rw [show gCut * g ^ (d + 1) = (gCut * g) * g ^ d by rw [pow_succ]; ac_rfl]
    refine coeff_mul_mono_left ?_ (coeff_pow_nonneg hg d) n
    intro q
    by_cases hq : q ≤ b
    · rw [PowerSeries.coeff_mk, cutoffWeight, if_pos hq]
      apply (by simpa only [f, PowerSeries.coeff_mk, pow_two] using hfg q :
        markedCornerLatticeWeight q ≤ PowerSeries.coeff q (g * g)).trans_eq
      simp only [PowerSeries.coeff_mul, g, gCut, PowerSeries.coeff_mk]
      apply Finset.sum_congr rfl
      intro p hp
      have := Finset.mem_antidiagonal.mp hp
      rw [cutoffWeight, if_pos (by omega : p.1 ≤ b)]
    · rw [PowerSeries.coeff_mk, cutoffWeight, if_neg hq]
      exact coeff_mul_nonneg hCut hg q
  | some i =>
    simp only [if_neg (Option.some_ne_none i).symm, if_false, markedCornerFaceKernel, Finset.notMem_empty]
    have hprod :
        (∏ j : Fin d, PowerSeries.mk (if some j = some i
          then cutoffWeight b singularSideWeight else singularSideWeight)) =
          gCut * g ^ (d - 1) := by
      simp_rw [Option.some.injEq, apply_ite (PowerSeries.mk (R := ℝ))]
      simp [Finset.prod_ite, Finset.filter_eq', Finset.filter_ne', g, gCut]
    rw [hprod]
    change PowerSeries.coeff n (f * (gCut * g ^ (d - 1))) ≤ _
    have hd := i.isLt
    rw [show d + 1 = 2 + (d - 1) by omega, pow_add, mul_left_comm gCut]
    exact coeff_mul_mono_left hfg (coeff_mul_nonneg hCut (coeff_pow_nonneg hg _)) n

/-- A specified small strip side or small marked corner gains a quarter
power by summing the one-coordinate slices. -/
theorem markedCornerFaceBoundarySum_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n b : ℕ) (i : Option (Fin d)), 0 < n → 2 * b ≤ n →
      markedCornerFaceBoundarySum d n i b ≤ C *
        ((n : ℝ) + 1) ^ ((d : ℝ) / 4 - 3 / 4) * ((b : ℝ) + 1) ^ (1 / 4 : ℝ) := by
  let p := (d : ℝ) / 4 - 3 / 4
  have hp : -1 ≤ p := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨C, hC, hBound⟩ := coeff_singularPow_fixed_bound (d + 1) (by omega)
  have hExp : ((d + 1 : ℕ) : ℝ) / 4 - 1 = p := by push_cast; dsimp [p]; ring
  rw [hExp] at hBound
  refine ⟨8 * C, by positivity, fun n b i _ hb => ?_⟩
  apply (markedCornerFaceBoundarySum_le_singularCoeff d n i b).trans
  rw [coeff_mk_mul]
  simp only [cutoffWeight, ite_mul, zero_mul]
  rw [← Finset.sum_filter, show (Finset.range (n + 1)).filter (· ≤ b) = Finset.range (b + 1) by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range]
    omega]
  have hRemain (q : ℕ) (hq : q ≤ b) : fractionalWeight p (n - q) ≤ 2 * fractionalWeight p n :=
    fractionalWeight_le_two_mul hp (Nat.sub_le n q) (by omega)
  calc
    _ ≤ ∑ q ∈ Finset.range (b + 1), singularSideWeight q * (C * (2 * fractionalWeight p n)) :=
      Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
        ((hBound _).trans (mul_le_mul_of_nonneg_left
          (hRemain q (Nat.le_of_lt_succ (Finset.mem_range.mp hq))) hC.le))
        (singularSideWeight_pos q).le
    _ ≤ (4 * ((b : ℝ) + 1) ^ (1 / 4 : ℝ)) * (C * (2 * fractionalWeight p n)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_singularSideWeight_le b) (by
        exact mul_nonneg hC.le (mul_nonneg (by norm_num) (fractionalWeight_pos p n).le))
    _ = _ := by change _ = 8 * C * fractionalWeight p n * _; ring

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

/-- Read an actual strip-side coordinate. The mark is a separate coordinate
and cannot be used as an endpoint of a strip. -/
def markedCornerFreeCount {d n : Face → ℕ}
    (m : LiteralSideCounts d n) (σ : FreeSide d) : ℕ :=
  m.val ⟨σ.1, some σ.2⟩

def markedCornerEdgeWeight {d n : Face → ℕ} (S : Edge × Bool ≃ FreeSide d)
    (J : Finset Edge) (m : LiteralSideCounts d n) (e : Edge) : ℝ :=
  if e ∈ J then
    sideWeight (markedCornerFreeCount m (S (e, false))) *
      sideWeight (markedCornerFreeCount m (S (e, true)))
  else sideWeight (markedCornerFreeCount m (S (e, false)) + markedCornerFreeCount m (S (e, true)))

/-- Normalization is not included. The corresponding power is
(number of singular edges - number of faces) / 2. -/
def markedCornerGraphTerm (d : Face → ℕ) (S : Edge × Bool ≃ FreeSide d)
    (J : Finset Edge) (n : Face → ℕ) (m : LiteralSideCounts d n) : ℝ :=
  (∏ f, markedCornerLatticeWeight (m.val ⟨f, none⟩)) *
    ∏ e, markedCornerEdgeWeight S J m e

def markedCornerGraphSum (d : Face → ℕ) (S : Edge × Bool ≃ FreeSide d)
    (J : Finset Edge) (n : Face → ℕ) : ℝ :=
  ∑ m : LiteralSideCounts d n, markedCornerGraphTerm d S J n m

def markedCornerBoundarySum (d : Face → ℕ) (S : Edge × Bool ≃ FreeSide d)
    (n : Face → ℕ) (b : ℕ) : ℝ := by
  classical
  exact ∑ m : LiteralSideCounts d n,
    if ∃ σ : FaceSide d, m.val σ ≤ b then markedCornerGraphTerm d S ∅ n m else 0

def markedCornerRegularSides {d : Face → ℕ} (S : Edge × Bool ≃ FreeSide d)
    (J : Finset Edge) (f : Face) : Finset (Fin (d f)) :=
  Finset.univ.filter (fun i => (S.symm ⟨f, i⟩).1 ∈ J)

omit [Fintype Face] [DecidableEq Face] [Fintype Edge] in
private theorem markedCornerEdgeWeight_nonneg {d n : Face → ℕ} (S : Edge × Bool ≃ FreeSide d)
    (J : Finset Edge) (m : LiteralSideCounts d n) (e : Edge) :
    0 ≤ markedCornerEdgeWeight S J m e := by
  unfold markedCornerEdgeWeight sideWeight
  split_ifs <;> positivity

omit [DecidableEq Face] in
theorem markedCornerGraphTerm_nonneg (d : Face → ℕ) (S : Edge × Bool ≃ FreeSide d)
    (J : Finset Edge) (n : Face → ℕ) (m : LiteralSideCounts d n) :
    0 ≤ markedCornerGraphTerm d S J n m := by
  apply mul_nonneg
  · exact Finset.prod_nonneg fun f _ => markedCornerLatticeWeight_nonneg _
  · exact Finset.prod_nonneg fun e _ => markedCornerEdgeWeight_nonneg S J m e

omit [DecidableEq Face] in
private theorem markedCornerGraphTerm_le_prod (d : Face → ℕ) (S : Edge × Bool ≃ FreeSide d)
    (J : Finset Edge) (n : Face → ℕ) (m : LiteralSideCounts d n) :
    markedCornerGraphTerm d S J n m ≤
      ∏ σ : FaceSide d, markedCornerFaceKernel (markedCornerRegularSides S J σ.1) σ.2 (m.val σ) := by
  classical
  let W : FreeSide d → ℝ := fun σ =>
    markedCornerFaceKernel (markedCornerRegularSides S J σ.1) (some σ.2) (markedCornerFreeCount m σ)
  have hSplit (e : Edge) : markedCornerEdgeWeight S J m e ≤ W (S (e, true)) * W (S (e, false)) := by
    simp only [W, markedCornerFaceKernel, markedCornerRegularSides, Finset.mem_filter,
      Finset.mem_univ, true_and, Sigma.eta, Equiv.symm_apply_apply]
    by_cases he : e ∈ J
    · simp [markedCornerEdgeWeight, he, mul_comm]
    · simpa only [markedCornerEdgeWeight, if_neg he, mul_comm] using
        sideWeight_add_le (markedCornerFreeCount m (S (e, false)))
          (markedCornerFreeCount m (S (e, true)))
  have hEdges : (∏ e, markedCornerEdgeWeight S J m e) ≤ ∏ σ, W σ := by
    rw [← S.prod_comp W, Fintype.prod_prod_type]
    simpa only [Fintype.prod_bool] using
      Finset.prod_le_prod (fun e _ => markedCornerEdgeWeight_nonneg S J m e) (fun e _ => hSplit e)
  simp only [Fintype.prod_sigma, Fintype.prod_option, Finset.prod_mul_distrib,
    markedCornerFaceKernel]
  unfold markedCornerGraphTerm
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => markedCornerLatticeWeight_nonneg _)
  rw [Fintype.prod_sigma] at hEdges
  simpa only [W, markedCornerFaceKernel, markedCornerFreeCount] using hEdges

/-- The mixed-edge envelope factors over faces even when two sides of an
edge lie on the same face. -/
theorem markedCornerGraphSum_le_prod_face (d : Face → ℕ) (S : Edge × Bool ≃ FreeSide d)
    (J : Finset Edge) (n : Face → ℕ) :
    markedCornerGraphSum d S J n ≤
      ∏ f, singleFaceKernelSum (d f) (n f) (markedCornerFaceKernel (markedCornerRegularSides S J f)) := by
  unfold markedCornerGraphSum
  apply (Finset.sum_le_sum (fun m _ => markedCornerGraphTerm_le_prod d S J n m)).trans_eq
  exact sum_literalSideCounts_prod d n (fun σ => markedCornerFaceKernel (markedCornerRegularSides S J σ.1) σ.2)

private theorem restrictedCornerGraphSum_le_prod_face (d : Face → ℕ) (S : Edge × Bool ≃ FreeSide d)
    (n : Face → ℕ) (b : ℕ) (f : Face) (i : Option (Fin (d f))) :
    (∑ m : LiteralSideCounts d n,
      if m.val ⟨f, i⟩ ≤ b then markedCornerGraphTerm d S ∅ n m else 0) ≤
      markedCornerFaceBoundarySum (d f) (n f) i b *
        ∏ g ∈ (Finset.univ : Finset Face).erase f,
          singleFaceKernelSum (d g) (n g) (markedCornerFaceKernel ∅) := by
  classical
  let W : FaceSide d → ℕ → ℝ := fun σ q =>
    if σ = ⟨f, i⟩ → q ≤ b then markedCornerFaceKernel ∅ σ.2 q else 0
  have hRegular (g : Face) : markedCornerRegularSides S ∅ g = ∅ := by
    ext j
    simp [markedCornerRegularSides]
  have hTerm (m : LiteralSideCounts d n) :
      (if m.val ⟨f, i⟩ ≤ b then markedCornerGraphTerm d S ∅ n m else 0) ≤
        ∏ σ : FaceSide d, W σ (m.val σ) := by
    simp only [W, Fintype.prod_ite_zero, forall_eq]
    split_ifs
    · simpa only [hRegular] using markedCornerGraphTerm_le_prod d S ∅ n m
    · rfl
  calc
    _ ≤ ∑ m : LiteralSideCounts d n, ∏ σ : FaceSide d, W σ (m.val σ) :=
      Finset.sum_le_sum fun m _ => hTerm m
    _ = ∏ g, singleFaceKernelSum (d g) (n g) (fun j => W ⟨g, j⟩) :=
      sum_literalSideCounts_prod d n W
    _ = _ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      congr 1
      · unfold markedCornerFaceBoundarySum
        congr 1
        funext j q
        by_cases hj : j = i <;> simp [W, cutoffWeight, hj]
      · apply Finset.prod_congr rfl
        intro g hg
        have hgf : g ≠ f := (Finset.mem_erase.mp hg).1
        congr 1
        funext j
        have hne : (⟨g, j⟩ : FaceSide d) ≠ ⟨f, i⟩ :=
          fun h => hgf (congrArg (fun σ : FaceSide d => σ.1) h)
        funext q
        simp [W, hne]

private theorem unrestrictedCornerFaceBound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n,
      singleFaceKernelSum d n (markedCornerFaceKernel ∅) ≤
        C * ((n : ℝ) + 1) ^ ((d : ℝ) / 4 - 1 / 2) := by
  obtain ⟨C, hC, h⟩ := markedCornerFaceSum_bound d
  exact ⟨C, hC, fun n => by simpa using h n (∅ : Finset (Fin d)) (by simp)⟩

/-- The boundary union bound keeps every strip coordinate and every marked
corner. Its exponent is one quarter less than that of the full sum. -/
theorem markedCornerBoundarySum_bound (d : Face → ℕ) (S : Edge × Bool ≃ FreeSide d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : Face → ℕ) (b : ℕ),
      (∀ f, 0 < n f) → (∀ f, 2 * b ≤ n f) →
      markedCornerBoundarySum d S n b ≤
        C * ((b : ℝ) + 1) ^ (1 / 4 : ℝ) *
          ∑ σ : FaceSide d,
            ((n σ.1 : ℝ) + 1) ^ ((d σ.1 : ℝ) / 4 - 3 / 4) *
              ∏ g ∈ (Finset.univ : Finset Face).erase σ.1,
                ((n g : ℝ) + 1) ^ ((d g : ℝ) / 4 - 1 / 2) := by
  classical
  choose U hU hFull using fun d => unrestrictedCornerFaceBound d
  choose B hB hBound using fun d => markedCornerFaceBoundarySum_bound d
  let F : Face → ℝ := fun f => U (d f) + B (d f)
  have hF (f : Face) : 0 < F f := add_pos (hU _) (hB _)
  refine ⟨∏ f, F f, Finset.prod_pos fun f _ => hF f, ?_⟩
  intro n b hn hb
  have hU' (f : Face) : U (d f) ≤ F f := le_add_of_nonneg_right (hB _).le
  have hB' (f : Face) : B (d f) ≤ F f := le_add_of_nonneg_left (hU _).le
  have hOne (σ : FaceSide d) :
      (∑ m : LiteralSideCounts d n,
        if m.val σ ≤ b then markedCornerGraphTerm d S ∅ n m else 0) ≤
        (∏ f, F f) * ((b : ℝ) + 1) ^ (1 / 4 : ℝ) *
          (((n σ.1 : ℝ) + 1) ^ ((d σ.1 : ℝ) / 4 - 3 / 4) *
              ∏ g ∈ (Finset.univ : Finset Face).erase σ.1,
                ((n g : ℝ) + 1) ^ ((d g : ℝ) / 4 - 1 / 2)) := by
    rcases σ with ⟨f, i⟩
    apply (restrictedCornerGraphSum_le_prod_face d S n b f i).trans
    have h0 (g : Face) :
        0 ≤ singleFaceKernelSum (d g) (n g) (markedCornerFaceKernel ∅) := by
      apply Finset.sum_nonneg
      intro _ _
      exact Finset.prod_nonneg fun j _ => markedCornerFaceKernel_nonneg ∅ j _
    calc
      _ ≤ (F f * ((n f : ℝ) + 1) ^ ((d f : ℝ) / 4 - 3 / 4) *
          ((b : ℝ) + 1) ^ (1 / 4 : ℝ)) *
          ∏ g ∈ (Finset.univ : Finset Face).erase f,
            F g * ((n g : ℝ) + 1) ^ ((d g : ℝ) / 4 - 1 / 2) := by
        apply mul_le_mul
        · exact (hBound _ _ _ _ (hn f) (hb f)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB' f) (by positivity))
              (by positivity))
        · apply Finset.prod_le_prod
          · intro g _; exact h0 g
          · intro g _
            exact (hFull _ _).trans (mul_le_mul_of_nonneg_right (hU' g) (by positivity))
        · exact Finset.prod_nonneg (fun g _ => h0 g)
        · exact mul_nonneg (mul_nonneg (hF f).le (by positivity)) (by positivity)
      _ = _ := by
        rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ f)]
        ring
  calc
    _ ≤ ∑ m : LiteralSideCounts d n, ∑ σ : FaceSide d,
        if m.val σ ≤ b then markedCornerGraphTerm d S ∅ n m else 0 := by
      unfold markedCornerBoundarySum
      apply Finset.sum_le_sum
      intro m _
      have h0 (σ : FaceSide d) : 0 ≤
          (if m.val σ ≤ b then markedCornerGraphTerm d S ∅ n m else 0) := by
        split_ifs <;> simp [markedCornerGraphTerm_nonneg]
      split_ifs with hm
      · obtain ⟨σ, hσ⟩ := hm
        simpa only [if_pos hσ] using Finset.single_le_sum (fun τ _ => h0 τ) (Finset.mem_univ σ)
      · exact Finset.sum_nonneg (fun τ _ => h0 τ)
    _ = ∑ σ : FaceSide d, ∑ m : LiteralSideCounts d n,
        if m.val σ ≤ b then markedCornerGraphTerm d S ∅ n m else 0 := Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun σ _ => hOne σ)

end
end GinibreProducts.Limits
