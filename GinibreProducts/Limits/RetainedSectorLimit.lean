import GinibreProducts.Estimates.FaceLattice
import GinibreProducts.Main.ProfileComparison
import GinibreProducts.Model.ScaleComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Uniform limit assembly for a retained diagram. The side arrays have a
separate distinguished coordinate for the degree at each marked corner.
-/

set_option autoImplicit false
open scoped BigOperators Topology
open Filter

namespace GinibreProducts.Estimates

/-- Fixed-defect scale estimate with subtraction in `ℝ`. -/
theorem defect_scaling_le {N K : ℕ} (hN : 0 < N) (hK : 0 < K) (h E J : ℕ) :
    (N : ℝ) ^ (-(h : ℝ)) * ((K : ℝ) + 1) ^ h *
        edgeScale N K ^ (((E : ℝ) - (J : ℝ)) / 2) ≤
      (4 : ℝ) ^ h *
        edgeScale N K ^ (-((3 : ℝ) * (h : ℝ) - (E : ℝ) + (J : ℝ)) / 2) := by
  have ha := edgeScale_pos hN hK
  calc
    _ = (((K : ℝ) + 1) / (N : ℝ)) ^ h *
        edgeScale N K ^ (((E : ℝ) - (J : ℝ)) / 2) := by
      rw [Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_natCast, div_pow]
      ring
    _ ≤ (4 * edgeScale N K ^ (-3 / 2 : ℝ)) ^ h *
        edgeScale N K ^ (((E : ℝ) - (J : ℝ)) / 2) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (factorRatio_edgeScale_bounds hN hK).2 h)
        (Real.rpow_nonneg ha.le _)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (edgeScale N K ^ (-3 / 2 : ℝ)) h,
        ← Real.rpow_mul ha.le, mul_assoc, ← Real.rpow_add ha]
      congr 2
      ring

end GinibreProducts.Estimates

namespace GinibreProducts.Limits
noncomputable section

open Estimates UniformAssembly

/-- The strict deficit \(e < 3h+s+|J|\) kills a sector bounded by its sharp
face-convolution power. All subtractions in the exponent are real. -/
theorem retainedSector_uniformly_zero {X : Type*} {K : ℕ → ℕ}
    (hK : sublinearFactors K) (h E s J : ℕ) (hstrict : E < 3 * h + s + J)
    (W : ℕ → Set X) (f : ℕ → X → ℝ) {C : ℝ}
    (hbound : ∀ᶠ N in atTop, ∀ x ∈ W N, |f N x| ≤
      C * ((N : ℝ) ^ (-(h : ℝ)) * ((K N : ℝ) + 1) ^ h *
        edgeScale N (K N) ^ (((E : ℝ) - s - J) / 2))) :
    UniformlyCloseOn atTop W f (fun _ _ => 0) := by
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(h : ℝ)) *
        ((K N : ℝ) + 1) ^ h * edgeScale N (K N) ^ (((E : ℝ) - s - J) / 2))
      atTop (𝓝 0) := by
    have hstrictR : (E : ℝ) < 3 * (h : ℝ) + s + J := by exact_mod_cast hstrict
    have hd : 0 < ((3 : ℝ) * h - E + ((s + J : ℕ) : ℝ)) / 2 := by
      push_cast
      linarith
    have hmajor : Tendsto (fun N : ℕ => (4 : ℝ) ^ h * edgeScale N (K N) ^
        (-(((3 : ℝ) * h - E + ((s + J : ℕ) : ℝ)) / 2))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop hd).comp (edgeScale_tendsto_atTop hK)).const_mul ((4 : ℝ) ^ h)
    apply squeeze_zero' _ _ hmajor
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have ha := (edgeScale_pos hN (hK.1 N hN)).le
      positivity
    · filter_upwards [eventually_gt_atTop 0] with N hN
      simpa only [Nat.cast_add, sub_sub, neg_div] using defect_scaling_le hN (hK.1 N hN) h E (s + J)
  have hlim := hpow.const_mul C
  rw [mul_zero] at hlim
  intro δ hδ
  filter_upwards [hbound, hlim.eventually (Iio_mem_nhds hδ)] with N hb hsmall
  intro x hx
  simpa only [Real.norm_eq_abs, sub_zero] using (hb x hx).trans_lt hsmall

variable {Face : Type*} [Fintype Face] [DecidableEq Face]

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 800000 in
/-- Uniform relative control on the interior suffices after summing the
actual arrays, even with a changing color range. The error on a boundary
array needs only a fixed relative bound. -/
theorem retainedSideArray_sum_close
    (d : Face → ℕ) (W : ℕ → Set (Face → ℕ))
    (f g : (N : ℕ) → (n : Face → ℕ) → LiteralSideCounts d n → ℝ)
    (hnonneg : ∀ N n m, 0 ≤ g N n m)
    (hbounded : EventuallyBoundedOn atTop W
      (fun N n => ∑ m : LiteralSideCounts d n, g N n m))
    {C : ℝ} (hC : 0 ≤ C)
    (henvelope : ∀ᶠ N in atTop, ∀ n ∈ W N, ∀ m,
      |f N n m - g N n m| ≤ C * g N n m)
    (hinterior : ∀ η : ℝ, 0 < η → ∃ L : ℕ, ∀ᶠ N in atTop,
      ∀ n ∈ W N, ∀ m : LiteralSideCounts d n, (∀ σ, L ≤ m.val σ) →
        |f N n m - g N n m| ≤ η * g N n m)
    (hboundary : ∀ L : ℕ, UniformlyCloseOn atTop W
      (fun N n => ∑ m : LiteralSideCounts d n,
        if ∃ σ, m.val σ < L then g N n m else 0) (fun _ _ => 0)) :
    UniformlyCloseOn atTop W
      (fun N n => ∑ m : LiteralSideCounts d n, f N n m)
      (fun N n => ∑ m : LiteralSideCounts d n, g N n m) := by
  classical
  obtain ⟨B, hB, hbound⟩ := hbounded
  intro δ hδ
  let η : ℝ := δ / (2 * (B + C + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨L, hL⟩ := hinterior η hη
  filter_upwards [henvelope, hL, hbound, hboundary L η hη] with N he hi hb hs
  intro n hn
  have hgsum : 0 ≤ ∑ m : LiteralSideCounts d n, g N n m :=
    Finset.sum_nonneg fun m _ => hnonneg N n m
  have hbsum : 0 ≤ ∑ m : LiteralSideCounts d n, if ∃ σ, m.val σ < L then g N n m else 0 :=
    Finset.sum_nonneg fun m _ => by
      split_ifs
      · exact hnonneg N n m
      · exact le_rfl
  have hcut : (∑ m : LiteralSideCounts d n,
      if ∃ σ, m.val σ < L then g N n m else 0) < η := by
    simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg hbsum] using hs n hn
  have hsum : ∑ m : LiteralSideCounts d n, g N n m ≤ B := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hgsum] using hb n hn
  rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ m : LiteralSideCounts d n, |f N n m - g N n m| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : LiteralSideCounts d n, (η * g N n m +
        C * (if ∃ σ, m.val σ < L then g N n m else 0)) := by
      apply Finset.sum_le_sum
      intro m _
      by_cases hm : ∃ σ, m.val σ < L
      · rw [if_pos hm]
        exact (he n hn m).trans (le_add_of_nonneg_left (mul_nonneg hη.le (hnonneg N n m)))
      · rw [if_neg hm, mul_zero, add_zero]
        exact hi n hn m (fun σ => Nat.le_of_not_gt fun hσ => hm ⟨σ, hσ⟩)
    _ = η * (∑ m : LiteralSideCounts d n, g N n m) + C *
        (∑ m : LiteralSideCounts d n, if ∃ σ, m.val σ < L then g N n m else 0) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ η * B + C * η := add_le_add (mul_le_mul_of_nonneg_left hsum hη.le)
      (mul_le_mul_of_nonneg_left hcut.le hC)
    _ < δ := by
      have hηδ : 2 * η * (B + C + 1) = δ := by
        dsimp [η]
        field_simp
      nlinarith [mul_nonneg hη.le hB, mul_nonneg hη.le hC]

/-- Only the all-singular sector contributes for a typical retained diagram.
Every sector vanishes for a graph with strict edge deficit. -/
theorem retainedSector_sum_limit {X Edge : Type*} [Fintype Edge] [DecidableEq Edge]
    (W : ℕ → Set X) (E s h : ℕ) (hE : E ≤ 3 * h + s)
    (f : Finset Edge → ℕ → X → ℝ) (profile : ℕ → X → ℝ)
    (hvanish : ∀ J : Finset Edge, E < 3 * h + s + J.card →
      UniformlyCloseOn atTop W (f J) (fun _ _ => 0))
    (hleading : E = 3 * h + s → UniformlyCloseOn atTop W (f ∅) profile) :
    UniformlyCloseOn atTop W (fun N x => ∑ J : Finset Edge, f J N x)
      (fun N x => if E = 3 * h + s then profile N x else 0) := by
  classical
  have hEach (J : Finset Edge) : UniformlyCloseOn atTop W (f J)
      (fun N x => if E = 3 * h + s ∧ J = ∅ then profile N x else 0) := by
    by_cases hTop : E = 3 * h + s
    · by_cases hJ : J = ∅
      · subst J
        simpa [hTop] using hleading hTop
      · have hPos : 0 < J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ)
        simpa only [hJ, and_false, if_false] using hvanish J (by omega)
    · simpa only [hTop, false_and, if_false] using hvanish J (by omega)
  have hSum := uniformlyCloseOn_finset_sum (Finset.univ : Finset (Finset Edge)) f
    (fun J N x => if E = 3 * h + s ∧ J = ∅ then profile N x else 0)
    (fun J _ => hEach J)
  by_cases hTop : E = 3 * h + s <;> simpa [hTop, Finset.sum_ite_eq'] using hSum

end
end GinibreProducts.Limits
