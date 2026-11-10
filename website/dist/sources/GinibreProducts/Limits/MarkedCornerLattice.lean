import GinibreProducts.Estimates.FixedSingularFace
import GinibreProducts.Limits.FaceConvolution

/-! The lattice for retained diagrams has two strip coordinates per edge
and one separate restored-corner coordinate per face. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

open Estimates

def markedCornerLatticeWeight (q : ℕ) : ℝ :=
  ((q : ℝ) + 1) ^ (-(1 : ℝ) / 2)

theorem markedCornerLatticeWeight_nonneg (q : ℕ) : 0 ≤ markedCornerLatticeWeight q := by
  unfold markedCornerLatticeWeight
  positivity

private theorem coeff_mul_le_of_coeff_le {f g h i : PowerSeries ℝ}
    (hf : ∀ n, 0 ≤ PowerSeries.coeff n f)
    (hg : ∀ n, PowerSeries.coeff n f ≤ PowerSeries.coeff n g)
    (hh : ∀ n, 0 ≤ PowerSeries.coeff n h)
    (hi : ∀ n, PowerSeries.coeff n h ≤ PowerSeries.coeff n i) (n : ℕ) :
    PowerSeries.coeff n (f * h) ≤ PowerSeries.coeff n (g * i) := by
  simp only [PowerSeries.coeff_mul]
  exact Finset.sum_le_sum fun p _ => mul_le_mul (hg p.1) (hi p.2) (hh p.2)
    ((hf p.1).trans (hg p.1))

private theorem coeff_prod_nonneg {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries ℝ) (hf : ∀ i ∈ s, ∀ n, 0 ≤ PowerSeries.coeff n (f i))
    (n : ℕ) : 0 ≤ PowerSeries.coeff n (∏ i ∈ s, f i) := by
  classical
  rw [PowerSeries.coeff_prod]
  exact Finset.sum_nonneg fun k _ => Finset.prod_nonneg fun i hi => hf i hi (k i)

private theorem coeff_pow_nonneg {f : PowerSeries ℝ} (hf : ∀ n, 0 ≤ PowerSeries.coeff n f)
    (k n : ℕ) : 0 ≤ PowerSeries.coeff n (f ^ k) := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (coeff_prod_nonneg (Finset.univ : Finset (Fin k)) (fun _ => f) (fun _ _ => hf) n)

private theorem coeff_singular_pow (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk singularSideWeight ^ k) =
      singularFaceConvolution k n :=
  (replicateKernelFaceConvolution_eq_coeff_pow k n singularSideWeight).symm

/-- Splitting the marked coordinate into two virtual quarter-power
coordinates yields a coefficientwise majorant, also at degree zero. -/
theorem markedCornerLatticeWeight_le_two_singular (n : ℕ) :
    markedCornerLatticeWeight n ≤ singularFaceConvolution 2 n := by
  have hOne (q : ℕ) :
      singularFaceConvolution 1 q = singularSideWeight q := by
    rw [← coeff_singular_pow, pow_one, PowerSeries.coeff_mk]
  rw [show (2 : ℕ) = 1 + 1 by decide, singularFaceConvolution_succ]
  simp_rw [hOne]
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
      symm
      calc
        _ = ((n : ℝ) + 1) ^ (1 : ℝ) *
            ((n : ℝ) + 1) ^ (-(3 : ℝ) / 4 + -(3 : ℝ) / 4) := by
          rw [Real.rpow_one, Real.rpow_add hbase]
        _ = _ := by rw [← Real.rpow_add hbase]; norm_num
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
theorem markedCornerFaceSum_le_mixed (d n : ℕ) (R : Finset (Fin d)) :
    singleFaceKernelSum d n (markedCornerFaceKernel R) ≤
      mixedFaceConvolution (Rᶜ.card + 2) R.card n := by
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
  change PowerSeries.coeff n (f * (h ^ R.card * g ^ Rᶜ.card)) ≤ _
  rw [mixedFaceConvolution, kernelFaceConvolution_eq_powerSeries_coeff]
  simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]
  change _ ≤ PowerSeries.coeff n (h ^ R.card * g ^ (Rᶜ.card + 2))
  rw [show h ^ R.card * g ^ (Rᶜ.card + 2) = g ^ 2 * (h ^ R.card * g ^ Rᶜ.card) by
    rw [pow_add]; ac_rfl]
  exact coeff_mul_le_of_coeff_le
    (fun q => by simpa [f] using markedCornerLatticeWeight_nonneg q)
    (fun q => by
      rw [show PowerSeries.coeff q f = markedCornerLatticeWeight q by simp [f],
        show PowerSeries.coeff q (g ^ 2) = singularFaceConvolution 2 q from coeff_singular_pow 2 q]
      exact markedCornerLatticeWeight_le_two_singular q)
    (fun q => by
      rw [PowerSeries.coeff_mul]
      exact Finset.sum_nonneg fun p _ => mul_nonneg
        (coeff_pow_nonneg (by simp [h, sideWeight_nonneg]) _ _)
        (coeff_pow_nonneg (by simp [g, (singularSideWeight_pos _).le]) _ _))
    (fun _ => le_rfl) n

/-- The fixed-face power bound is uniform in the perimeter and regular-side
locations. The only dependence of the constant is on the number of singular sides. -/
theorem markedCornerFaceSum_bound (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (n : ℕ) (R : Finset (Fin d)), Rᶜ.card = l →
      singleFaceKernelSum d n (markedCornerFaceKernel R) ≤
        (22 : ℝ) ^ R.card * C * ((n : ℝ) + 1) ^ ((l : ℝ) / 4 - 1 / 2) := by
  obtain ⟨C, hC, hbound⟩ := singularFaceConvolution_fixed_bound (l + 2) (by omega)
  refine ⟨C, hC, fun n R hR => ?_⟩
  have hExp : ((l + 2 : ℕ) : ℝ) / 4 - 1 = (l : ℝ) / 4 - 1 / 2 := by
    push_cast
    ring
  rw [hExp] at hbound
  apply (markedCornerFaceSum_le_mixed _ n R).trans
  rw [hR]
  exact mixedFaceConvolution_le_of_singular_bound (l + 2) R.card _ C
    (by linarith [Nat.cast_nonneg (α := ℝ) l]) hC.le hbound n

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
  have hf (q : ℕ) : 0 ≤ PowerSeries.coeff q f := by
    simpa only [f, PowerSeries.coeff_mk] using markedCornerLatticeWeight_nonneg q
  have hg (q : ℕ) : 0 ≤ PowerSeries.coeff q g := by
    simpa only [g, PowerSeries.coeff_mk] using (singularSideWeight_pos q).le
  have hCut (q : ℕ) : 0 ≤ PowerSeries.coeff q gCut := by
    simpa only [gCut, PowerSeries.coeff_mk] using
      cutoffWeight_nonneg b (fun t => (singularSideWeight_pos t).le) q
  have hfg (q : ℕ) : PowerSeries.coeff q f ≤ PowerSeries.coeff q (g ^ 2) := by
    rw [coeff_singular_pow]
    simpa only [f, PowerSeries.coeff_mk] using markedCornerLatticeWeight_le_two_singular q
  rw [markedCornerFaceBoundarySum, singleFaceKernelSum_eq_coeff_prod]
  change _ ≤ PowerSeries.coeff n (gCut * g ^ (d + 1))
  cases i with
  | none =>
    simp only [Fintype.prod_option, Option.some_ne_none, if_false,
      markedCornerFaceKernel, Finset.notMem_empty, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    change PowerSeries.coeff n (PowerSeries.mk (cutoffWeight b markedCornerLatticeWeight) * g ^ d)
      ≤ _
    rw [show gCut * g ^ (d + 1) = (gCut * g) * g ^ d by rw [pow_succ]; ac_rfl]
    apply coeff_mul_le_of_coeff_le
      (fun q => by
        rw [PowerSeries.coeff_mk]
        exact cutoffWeight_nonneg b markedCornerLatticeWeight_nonneg q)
      _ (coeff_pow_nonneg hg d) (fun _ => le_rfl)
    intro q
    by_cases hq : q ≤ b
    · rw [PowerSeries.coeff_mk, cutoffWeight, if_pos hq]
      have h : markedCornerLatticeWeight q ≤ PowerSeries.coeff q (g * g) := by
        simpa only [f, PowerSeries.coeff_mk, pow_two] using hfg q
      refine h.trans_eq ?_
      simp only [PowerSeries.coeff_mul, g, gCut, PowerSeries.coeff_mk]
      apply Finset.sum_congr rfl
      intro p hp
      have hp' : p.1 + p.2 = q := Finset.mem_antidiagonal.mp hp
      rw [cutoffWeight, if_pos (by omega : p.1 ≤ b)]
    · rw [PowerSeries.coeff_mk, cutoffWeight, if_neg hq, PowerSeries.coeff_mul]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (hCut p.1) (hg p.2)
  | some i =>
    rw [Fintype.prod_option]
    have hne : (none : Option (Fin d)) ≠ some i := by intro h; cases h
    simp only [if_neg hne, markedCornerFaceKernel, Finset.notMem_empty, if_false]
    have hprod :
        (∏ j : Fin d, PowerSeries.mk (if some j = some i
          then cutoffWeight b singularSideWeight else singularSideWeight)) =
          gCut * g ^ (d - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rw [if_pos rfl]
      apply congrArg (gCut * ·)
      calc
        _ = ∏ _j ∈ Finset.univ.erase i, g := by
          apply Finset.prod_congr rfl
          intro j hj
          simp only [Option.some.injEq, if_neg (Finset.mem_erase.mp hj).1, g]
        _ = _ := by simp
    rw [hprod]
    change PowerSeries.coeff n (f * (gCut * g ^ (d - 1))) ≤ _
    have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
    rw [← mul_assoc, mul_comm f gCut, mul_assoc,
      show d + 1 = 2 + (d - 1) by omega, pow_add]
    apply coeff_mul_le_of_coeff_le hCut (fun _ => le_rfl)
    · intro q
      rw [PowerSeries.coeff_mul]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1)
        (coeff_pow_nonneg hg _ p.2)
    · intro q
      exact coeff_mul_le_of_coeff_le hf hfg (coeff_pow_nonneg hg _) (fun _ => le_rfl) q

/-- A specified small strip side or small marked corner gains a quarter
power by summing the one-coordinate slices. -/
theorem markedCornerFaceBoundarySum_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n b : ℕ) (i : Option (Fin d)), 0 < n → 2 * b ≤ n →
      markedCornerFaceBoundarySum d n i b ≤ C *
        ((n : ℝ) + 1) ^ ((d : ℝ) / 4 - 3 / 4) * ((b : ℝ) + 1) ^ (1 / 4 : ℝ) := by
  let p := (d : ℝ) / 4 - 3 / 4
  have hp : 0 ≤ p + 1 := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨C, hC, hBound⟩ := singularFaceConvolution_fixed_bound (d + 1) (by omega)
  have hExp : ((d + 1 : ℕ) : ℝ) / 4 - 1 = p := by push_cast; dsimp [p]; ring
  rw [hExp] at hBound
  refine ⟨8 * C, by positivity, fun n b i _ hb => ?_⟩
  apply (markedCornerFaceBoundarySum_le_singularCoeff d n i b).trans
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, coeff_singular_pow, cutoffWeight, ite_mul, zero_mul]
  rw [← Finset.sum_filter, show (Finset.range (n + 1)).filter (· ≤ b) = Finset.range (b + 1) by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range]
    omega]
  have hRemain (q : ℕ) (hq : q ≤ b) : fractionalWeight p (n - q) ≤ 2 * fractionalWeight p n := by
    let x := ((n - q : ℕ) : ℝ) + 1
    let y := (n : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hy : 0 < y := by dsimp [y]; positivity
    have hxy : x ≤ y := by dsimp [x, y]; exact_mod_cast Nat.add_le_add_right (Nat.sub_le n q) 1
    have hyx : y / 2 ≤ x := by
      have hq' : (2 : ℝ) * (q : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * q ≤ n)
      dsimp [x, y]
      rw [Nat.cast_sub (by omega : q ≤ n)]
      linarith
    change x ^ p ≤ 2 * y ^ p
    rw [show p = (p + 1) - 1 by ring, Real.rpow_sub_one hx.ne', Real.rpow_sub_one hy.ne']
    calc
      _ ≤ y ^ (p + 1) / x := div_le_div_of_nonneg_right (Real.rpow_le_rpow hx.le hxy hp) hx.le
      _ ≤ y ^ (p + 1) / (y / 2) := div_le_div_of_nonneg_left (by positivity) (half_pos hy) hyx
      _ = _ := by field_simp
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
  unfold markedCornerEdgeWeight
  split_ifs
  · exact mul_nonneg (sideWeight_nonneg _) (sideWeight_nonneg _)
  · exact sideWeight_nonneg _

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
    calc
      _ ≤ ∏ e, W (S (e, true)) * W (S (e, false)) :=
        Finset.prod_le_prod (fun e _ => markedCornerEdgeWeight_nonneg S J m e) (fun e _ => hSplit e)
      _ = ∏ p : Edge × Bool, W (S p) := by
        rw [Fintype.prod_prod_type]
        simp only [Fintype.prod_bool]
      _ = _ := S.prod_comp W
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
  let W : FaceSide d → ℕ → ℝ := fun σ =>
    if σ = ⟨f, i⟩ then cutoffWeight b (markedCornerFaceKernel ∅ σ.2)
    else markedCornerFaceKernel ∅ σ.2
  have hRegular (g : Face) : markedCornerRegularSides S ∅ g = ∅ := by
    ext j
    simp [markedCornerRegularSides]
  have hTerm (m : LiteralSideCounts d n) :
      (if m.val ⟨f, i⟩ ≤ b then markedCornerGraphTerm d S ∅ n m else 0) ≤
        ∏ σ : FaceSide d, W σ (m.val σ) := by
    by_cases hm : m.val ⟨f, i⟩ ≤ b
    · rw [if_pos hm]
      apply (markedCornerGraphTerm_le_prod d S ∅ n m).trans_eq
      apply Finset.prod_congr rfl
      intro σ _
      rw [hRegular]
      by_cases hσ : σ = ⟨f, i⟩
      · subst σ
        simp only [W, if_pos rfl, cutoffWeight, if_pos hm]
      · simp only [W, if_neg hσ]
    · rw [if_neg hm]
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨f, i⟩ : FaceSide d)) (by
        simp only [W, if_pos rfl, cutoffWeight, if_neg hm])]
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
        funext j
        simp only [W, Sigma.mk.inj_iff, heq_eq_eq, true_and]
      · apply Finset.prod_congr rfl
        intro g hg
        have hgf : g ≠ f := (Finset.mem_erase.mp hg).1
        congr 1
        funext j
        have hne : (⟨g, j⟩ : FaceSide d) ≠ ⟨f, i⟩ :=
          fun h => hgf (congrArg (fun σ : FaceSide d => σ.1) h)
        simp only [W, if_neg hne]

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
        split_ifs
        · exact markedCornerGraphTerm_nonneg d S ∅ n m
        · exact le_rfl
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
