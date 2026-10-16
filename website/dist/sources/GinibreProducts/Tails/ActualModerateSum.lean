import GinibreProducts.Tails.ActualMapEdgeRange
import GinibreProducts.Tails.ModerateArithmetic
import GinibreProducts.Tails.ModerateTail
import Mathlib.Data.Fintype.Powerset

/-!
# Summing moderate sectors over actual map classes

The outer fibers are genuine marked flag-map isomorphism classes. A regular
mode family may vary with the map, but has at most `2^E` members. The input
sector estimate has exactly the size-independent shape of
`literalMarkedGraphSector_moderate_le`. This module performs the remaining
finite counting and arithmetic, without identifying the original matching
reconstruction fiber with that literal coefficient array.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Tails
noncomputable section

open Ribbon.ActualMapClass

local instance actualModerateClassFintype (E s V : ℕ) :
    Fintype (Classes E s V) := Fintype.ofFinite _

/-- The scalar sector factor after exact defect normalization. -/
def moderateSectorKernel (a : ℝ) (h k s : ℕ) : ℝ :=
  a ^ (-((3 * (h : ℝ) - (k : ℝ)) / 2)) *
    ((k : ℝ) + 1) ^ (-(k : ℝ) / 2 + (s : ℝ) / 2)

/-- All constants from actual map counts, regular modes, edge ranges, and
the moderate kernel. It is independent of the graph size and defect. -/
def actualModerateSectorConstant (c C : ℝ) (s : ℕ) : ℝ :=
  (((((64 * 4 ^ s : ℕ) : ℝ) * 2 * C) ^ 3 * (3 : ℝ) ^ (s + 2)) * 4) *
    moderateKernelConstant (min c 1) s

theorem actualModerateSectorConstant_pos (c C : ℝ) (s : ℕ)
    (hc : 0 < c) (hC : 1 ≤ C) :
    0 < actualModerateSectorConstant c C s := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hmin : 0 < min c 1 := lt_min hc zero_lt_one
  unfold actualModerateSectorConstant moderateKernelConstant
  positivity

/-- The concrete actual-class finite sum has the summable moderate
majorant once every actual sector satisfies the proved one-graph shape.
The regular mode index need not be the same type for different maps. -/
theorem sum_actualMap_sectors_le_moderateMajorant
    (c C a : ℝ) (s h : ℕ) (hc : 0 < c) (hC : 1 ≤ C)
    (hs : 0 < s) (hh : 0 < h) (ha : c * (h : ℝ) ≤ a)
    (Mode : (E : ℕ) → Classes E s (E - h) → Type)
    [∀ E q, Fintype (Mode E q)]
    (w : (E : ℕ) → (q : Classes E s (E - h)) → Mode E q → ℝ)
    (k : (E : ℕ) → (q : Classes E s (E - h)) → Mode E q → ℕ)
    (hModes : ∀ E q, Fintype.card (Mode E q) ≤ 2 ^ E)
    (hk : ∀ E q j, k E q j ≤ E)
    (hw : ∀ E ∈ Finset.Icc (h + 1) (3 * h), ∀ q j,
      w E q j ≤ C ^ E * (4 : ℝ) ^ h * moderateSectorKernel a h (k E q j) s) :
    (∑ E ∈ Finset.Icc (h + 1) (3 * h), ∑ q : Classes E s (E - h),
      ∑ j : Mode E q, w E q j) ≤
      moderateMajorant (actualModerateSectorConstant c C s) s h := by
  classical
  let H : ℝ := h
  let T : ℝ := H ^ (h + s + 2)
  let U : ℝ := moderateMajorant (moderateKernelConstant (min c 1) s) s h
  let B : ℝ := ((64 * 4 ^ s : ℕ) : ℝ)
  let D : ℝ := (B * 2 * C) ^ 3 * (3 : ℝ) ^ (s + 2)
  have hH : 0 < H := Nat.cast_pos.mpr hh
  have hHone : 1 ≤ H := by
    have hn : 1 ≤ h := hh
    dsimp [H]
    exact_mod_cast hn
  have hT : 0 < T := pow_pos hH _
  have hCnonneg : 0 ≤ C := le_trans (by norm_num) hC
  have hmin : 0 < min c 1 := lt_min hc zero_lt_one
  have hU : 0 ≤ U := by
    dsimp [U, moderateMajorant, moderateKernelConstant]
    positivity
  have hBnat : 1 ≤ (64 * 4 ^ s : ℕ) := Nat.succ_le_iff.mpr (by positivity)
  have hB : 1 ≤ B := by dsimp [B]; exact_mod_cast hBnat
  have hBC : 1 ≤ B * 2 * C := by
    have hb : 1 ≤ B * 2 := by linarith
    calc
      1 ≤ B * 2 := hb
      _ ≤ B * 2 * C := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hC (by linarith : 0 ≤ B * 2)
  have hkernel (q : ℕ) (hq : q ≤ 3 * h) :
      T * moderateSectorKernel a h q s ≤ U := by
    calc
      T * moderateSectorKernel a h q s =
          (h : ℝ) ^ (s + 2) *
            (a ^ (-((3 * (h : ℝ) - (q : ℝ)) / 2)) *
              (h : ℝ) ^ (h : ℝ) *
                ((q : ℝ) + 1) ^ (-(q : ℝ) / 2 + (s : ℝ) / 2)) := by
        simp only [T, H, moderateSectorKernel, Real.rpow_natCast, pow_add]
        ring
      _ ≤ U := moderate_arithmetic_bound_of_pos c a h q s hc hh hq ha
  have hfiber (E : ℕ) (hE : E ∈ Finset.Icc (h + 1) (3 * h)) :
      T * (∑ q : Classes E s (E - h), ∑ j : Mode E q, w E q j) ≤
        (B * 2 * C) ^ E * (E : ℝ) ^ (h + s) * ((4 : ℝ) ^ h * U) := by
    have hEupper : E ≤ 3 * h := (Finset.mem_Icc.mp hE).2
    have hEpos : 0 < E := by have := (Finset.mem_Icc.mp hE).1; omega
    have hdefect : (E - h) + h = E := by
      have := (Finset.mem_Icc.mp hE).1
      omega
    have hclasses : (Fintype.card (Classes E s (E - h)) : ℝ) ≤
        B ^ E * (E : ℝ) ^ (h + s) := by
      have hb := card_actualMapClasses_le E s (E - h) h hs hEpos hdefect
      rw [Nat.card_eq_fintype_card] at hb
      dsimp [B]
      exact_mod_cast hb
    have hinner (q : Classes E s (E - h)) :
        (∑ j : Mode E q, T * w E q j) ≤
          (2 : ℝ) ^ E * (C ^ E * (4 : ℝ) ^ h * U) := by
      have hpoint (j : Mode E q) :
          T * w E q j ≤ C ^ E * (4 : ℝ) ^ h * U := by
        calc
          T * w E q j ≤
              T * (C ^ E * (4 : ℝ) ^ h * moderateSectorKernel a h (k E q j) s) :=
            mul_le_mul_of_nonneg_left (hw E hE q j) hT.le
          _ = (C ^ E * (4 : ℝ) ^ h) *
              (T * moderateSectorKernel a h (k E q j) s) := by ring
          _ ≤ (C ^ E * (4 : ℝ) ^ h) * U :=
            mul_le_mul_of_nonneg_left
              (hkernel (k E q j) ((hk E q j).trans hEupper)) (by positivity)
          _ = C ^ E * (4 : ℝ) ^ h * U := rfl
      have hcard : (Fintype.card (Mode E q) : ℝ) ≤ (2 : ℝ) ^ E := by
        exact_mod_cast hModes E q
      calc
        (∑ j : Mode E q, T * w E q j) ≤
            ∑ _j : Mode E q, C ^ E * (4 : ℝ) ^ h * U :=
          Finset.sum_le_sum (fun j _ => hpoint j)
        _ = (Fintype.card (Mode E q) : ℝ) * (C ^ E * (4 : ℝ) ^ h * U) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ E * (C ^ E * (4 : ℝ) ^ h * U) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
    calc
      T * (∑ q : Classes E s (E - h), ∑ j : Mode E q, w E q j) =
          ∑ q : Classes E s (E - h), ∑ j : Mode E q, T * w E q j := by
        simp only [Finset.mul_sum]
      _ ≤ ∑ _q : Classes E s (E - h),
          (2 : ℝ) ^ E * (C ^ E * (4 : ℝ) ^ h * U) :=
        Finset.sum_le_sum (fun q _ => hinner q)
      _ = (Fintype.card (Classes E s (E - h)) : ℝ) *
          ((2 : ℝ) ^ E * (C ^ E * (4 : ℝ) ^ h * U)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (B ^ E * (E : ℝ) ^ (h + s)) *
          ((2 : ℝ) ^ E * (C ^ E * (4 : ℝ) ^ h * U)) :=
        mul_le_mul_of_nonneg_right hclasses (by positivity)
      _ = (B * 2 * C) ^ E * (E : ℝ) ^ (h + s) * ((4 : ℝ) ^ h * U) := by
        simp only [mul_pow]
        ring
  have hpow : H ^ (h + s + 1) ≤ T :=
    pow_le_pow_right₀ hHone (by omega)
  have htarget : (D * 4) ^ h * U =
      moderateMajorant (actualModerateSectorConstant c C s) s h := by
    dsimp [D, B, U, actualModerateSectorConstant, moderateMajorant]
    simp only [mul_pow]
    ring
  have hmain :
      T * (∑ E ∈ Finset.Icc (h + 1) (3 * h), ∑ q : Classes E s (E - h),
        ∑ j : Mode E q, w E q j) ≤ T * ((D * 4) ^ h * U) := by
    calc
      T * (∑ E ∈ Finset.Icc (h + 1) (3 * h), ∑ q : Classes E s (E - h),
          ∑ j : Mode E q, w E q j) =
          ∑ E ∈ Finset.Icc (h + 1) (3 * h),
            T * (∑ q : Classes E s (E - h), ∑ j : Mode E q, w E q j) := by
        rw [Finset.mul_sum]
      _ ≤ ∑ E ∈ Finset.Icc (h + 1) (3 * h),
          (B * 2 * C) ^ E * (E : ℝ) ^ (h + s) * ((4 : ℝ) ^ h * U) :=
        Finset.sum_le_sum (fun E hE => hfiber E hE)
      _ = (∑ E ∈ Finset.Icc (h + 1) (3 * h),
          (B * 2 * C) ^ E * (E : ℝ) ^ (h + s)) * ((4 : ℝ) ^ h * U) := by
        rw [Finset.sum_mul]
      _ ≤ (D ^ h * H ^ (h + s + 1)) * ((4 : ℝ) ^ h * U) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact moderate_edge_sum_le_constant_pow (B * 2 * C) h s hBC hh
      _ ≤ (D ^ h * T) * ((4 : ℝ) ^ h * U) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ = T * ((D * 4) ^ h * U) := by simp only [mul_pow]; ring
  have hout := le_of_mul_le_mul_left hmain hT
  simpa only [htarget] using hout

/-- The regular modes are literally all subsets of the `E` actual paired
edges. This is the direct interface for the one-graph sector theorem. -/
theorem sum_actualMap_regularModes_le_moderateMajorant
    (c C a : ℝ) (s h : ℕ) (hc : 0 < c) (hC : 1 ≤ C)
    (hs : 0 < s) (hh : 0 < h) (ha : c * (h : ℝ) ≤ a)
    (Edge : (E : ℕ) → Classes E s (E - h) → Type)
    [∀ E q, Fintype (Edge E q)] [∀ E q, DecidableEq (Edge E q)]
    (hEdge : ∀ E q, Fintype.card (Edge E q) = E)
    (w : (E : ℕ) → (q : Classes E s (E - h)) → Finset (Edge E q) → ℝ)
    (hw : ∀ E ∈ Finset.Icc (h + 1) (3 * h), ∀ q J,
      w E q J ≤ C ^ E * (4 : ℝ) ^ h *
        a ^ (-((3 * (h : ℝ) - (E : ℝ) + (J.card : ℝ)) / 2)) *
          (((E - J.card : ℕ) : ℝ) + 1) ^
            (-((E - J.card : ℕ) : ℝ) / 2 + (s : ℝ) / 2)) :
    (∑ E ∈ Finset.Icc (h + 1) (3 * h), ∑ q : Classes E s (E - h),
      ∑ J : Finset (Edge E q), w E q J) ≤
      moderateMajorant (actualModerateSectorConstant c C s) s h := by
  classical
  apply sum_actualMap_sectors_le_moderateMajorant c C a s h hc hC hs hh ha
    (fun E q => Finset (Edge E q)) w (fun E _ J => E - J.card)
  · intro E q
    simp only [Fintype.card_finset, hEdge E q, le_rfl]
  · intro E q J
    exact Nat.sub_le E J.card
  · intro E hE q J
    have hJ : J.card ≤ E := by
      calc
        J.card ≤ Fintype.card (Edge E q) := Finset.card_le_univ J
        _ = E := hEdge E q
    have hcast : ((E - J.card : ℕ) : ℝ) = (E : ℝ) - (J.card : ℝ) :=
      Nat.cast_sub hJ
    have hexp : -((3 * (h : ℝ) - (E : ℝ) + (J.card : ℝ)) / 2) =
        -((3 * (h : ℝ) - ((E - J.card : ℕ) : ℝ)) / 2) := by
      rw [hcast]
      ring
    have hb := hw E hE q J
    rw [hexp] at hb
    simpa only [moderateSectorKernel, mul_assoc] using hb

end
end GinibreProducts.Tails
