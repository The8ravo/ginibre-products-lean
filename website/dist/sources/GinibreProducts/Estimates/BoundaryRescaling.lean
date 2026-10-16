import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floor and fourth-root bounds for a lattice boundary

The closed side condition is `q / a ≤ 2η`. Its integer cutoff is exactly
`floor (2ηa)`. The estimates below retain the extra `1/a` from this floor.
They also choose one positive cutoff that makes both lattice and integral
fourth-root errors small along a divergent real scale.
-/

set_option autoImplicit false

open Filter Topology

namespace GinibreProducts.Estimates
noncomputable section

/-- The original closed boundary condition is exactly a closed integer
condition, including a zero side. -/
theorem boundary_floor_mem_iff {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η) (q : ℕ) :
    (q : ℝ) / a ≤ 2 * η ↔ q ≤ Nat.floor (2 * η * a) := by
  rw [div_le_iff₀ ha, Nat.le_floor_iff (by positivity : 0 ≤ 2 * η * a)]

/-- The complement of the closed boundary has the corresponding strict
integer condition. -/
theorem boundary_floor_lt_iff {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η) (q : ℕ) :
    Nat.floor (2 * η * a) < q ↔ 2 * η < (q : ℝ) / a := by
  rw [Nat.floor_lt (by positivity : 0 ≤ 2 * η * a), lt_div_iff₀ ha]

theorem boundary_floor_ratio_le {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η) :
    ((Nat.floor (2 * η * a) : ℝ) + 1) / a ≤ 2 * η + 1 / a := by
  have hfloor : (Nat.floor (2 * η * a) : ℝ) ≤ 2 * η * a :=
    Nat.floor_le (by positivity)
  have hratio : (Nat.floor (2 * η * a) : ℝ) / a ≤ 2 * η :=
    (div_le_iff₀ ha).mpr hfloor
  rw [add_div]
  exact add_le_add hratio le_rfl

theorem boundary_floor_ratio_le_two {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η) :
    ((Nat.floor (2 * η * a) : ℝ) + 1) / a ≤ 2 * (η + 1 / a) := by
  have hratio := boundary_floor_ratio_le ha hη
  have hinv : 0 ≤ 1 / a := by positivity
  linarith

/-- Under the lower perimeter window the integer cutoff removes at most
half of the perimeter. The factor `2` remains inside the natural-number bound. -/
theorem boundary_floor_half_perimeter {a η ε : ℝ} {n : ℕ}
    (ha : 0 < a) (hη : 0 ≤ η) (hηε : η ≤ ε / 4)
    (hn : ε ≤ (n : ℝ) / a) :
    2 * Nat.floor (2 * η * a) ≤ n := by
  have hfloor : (Nat.floor (2 * η * a) : ℝ) ≤ 2 * η * a :=
    Nat.floor_le (by positivity)
  have hfour : 4 * η ≤ ε := by linarith
  have hreal : 2 * (Nat.floor (2 * η * a) : ℝ) ≤ (n : ℝ) := by
    calc
      _ ≤ 2 * (2 * η * a) := mul_le_mul_of_nonneg_left hfloor (by norm_num)
      _ = (4 * η) * a := by ring
      _ ≤ ε * a := mul_le_mul_of_nonneg_right hfour ha.le
      _ ≤ (n : ℝ) := (le_div_iff₀ ha).mp hn
  exact_mod_cast hreal

theorem boundary_perimeter_le_of_ratio_le {a M : ℝ} {n : ℕ}
    (ha : 0 < a) (hn : (n : ℝ) / a ≤ M) :
    (n : ℝ) ≤ M * a :=
  (div_le_iff₀ ha).mp hn

/-- The exact fourth-root rescaling identity for a positive real scale. -/
theorem boundary_quarter_scale_eq {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    a ^ (-1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = (x / a) ^ (1 / 4 : ℝ) := by
  rw [Real.div_rpow hx ha.le,
    show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg ha.le]
  simp only [div_eq_mul_inv, mul_comm]

theorem boundary_floor_ratio_quarter_le {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η) :
    (((Nat.floor (2 * η * a) : ℝ) + 1) / a) ^ (1 / 4 : ℝ) ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * (η + 1 / a) ^ (1 / 4 : ℝ) := by
  calc
    _ ≤ (2 * (η + 1 / a)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (boundary_floor_ratio_le_two ha hη) (by norm_num)
    _ = _ := Real.mul_rpow (by norm_num) (by positivity)

theorem boundary_floor_quarter_rescaling {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η) :
    a ^ (-1 / 4 : ℝ) * ((Nat.floor (2 * η * a) : ℝ) + 1) ^ (1 / 4 : ℝ) ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * (η + 1 / a) ^ (1 / 4 : ℝ) := by
  rw [boundary_quarter_scale_eq ha (by positivity)]
  exact boundary_floor_ratio_quarter_le ha hη

theorem boundary_floor_quarter_bound {C a η : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a) (hη : 0 ≤ η) :
    C * (((Nat.floor (2 * η * a) : ℝ) + 1) / a) ^ (1 / 4 : ℝ) ≤
      C * (2 : ℝ) ^ (1 / 4 : ℝ) * (η + 1 / a) ^ (1 / 4 : ℝ) := by
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (boundary_floor_ratio_quarter_le ha hη) hC

/-- A positive fixed cutoff can make a fourth-root error arbitrarily small. -/
theorem exists_boundary_quarter_parameter {C ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε / 8 ∧ C * η ^ (1 / 4 : ℝ) < δ := by
  have hlim : Tendsto (fun x : ℝ => C * x ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).rpow_const_nhds_zero
        (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
  have hsmall : {x : ℝ | C * x ^ (1 / 4 : ℝ) < δ} ∈ 𝓝 0 :=
    hlim.eventually (Iio_mem_nhds hδ)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  let η : ℝ := min (ε / 8) (r / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηε : η ≤ ε / 8 := min_le_left _ _
  have hηr : η < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨η, hη, hηε, hball ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη] using hηr

/-- The same fixed cutoff works after adding any regularizer tending to zero. -/
theorem boundary_quarter_tolerance_of_inv_tendsto_zero
    {α : Type*} {l : Filter α} {a : α → ℝ} {C ε δ : ℝ}
    (ha : Tendsto (fun j => 1 / a j) l (𝓝 0))
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε / 8 ∧ C * η ^ (1 / 4 : ℝ) < δ ∧
      ∀ᶠ j in l, C * (η + 1 / a j) ^ (1 / 4 : ℝ) < δ := by
  obtain ⟨η, hη, hηε, hsmall⟩ := exists_boundary_quarter_parameter (C := C) hε hδ
  refine ⟨η, hη, hηε, hsmall, ?_⟩
  have hlim : Tendsto (fun j => C * (η + 1 / a j) ^ (1 / 4 : ℝ))
      l (𝓝 (C * η ^ (1 / 4 : ℝ))) := by
    simpa only [add_zero] using
      (((tendsto_const_nhds : Tendsto (fun _ : α => η) l (𝓝 η)).add ha).rpow_const
        (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))).const_mul C
  exact hlim.eventually (Iio_mem_nhds hsmall)

/-- Lattice and integral fourth-root errors become small with one fixed
positive cutoff along every divergent real scale. -/
theorem boundary_quarter_tolerance
    {α : Type*} {l : Filter α} {a : α → ℝ} {C ε δ : ℝ}
    (ha : Tendsto a l atTop) (_hC : 0 ≤ C) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε / 8 ∧ C * η ^ (1 / 4 : ℝ) < δ ∧
      ∀ᶠ j in l, 0 < a j ∧ C * (η + 1 / a j) ^ (1 / 4 : ℝ) < δ := by
  have hinv : Tendsto (fun j => 1 / a j) l (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ha
  obtain ⟨η, hη, hηε, hsmall, htail⟩ :=
    boundary_quarter_tolerance_of_inv_tendsto_zero (C := C) hinv hε hδ
  refine ⟨η, hη, hηε, hsmall, ?_⟩
  filter_upwards [ha.eventually_gt_atTop 0, htail] with j hj ht
  exact ⟨hj, ht⟩

/-- The original floored lattice fourth-root error and the integral error
are small for the same positive cutoff. -/
theorem boundary_floor_quarter_tolerance
    {α : Type*} {l : Filter α} {a : α → ℝ} {C ε δ : ℝ}
    (ha : Tendsto a l atTop) (hC : 0 ≤ C) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε / 8 ∧ C * η ^ (1 / 4 : ℝ) < δ ∧
      ∀ᶠ j in l, 0 < a j ∧
        C * (((Nat.floor (2 * η * a j) : ℝ) + 1) / a j) ^ (1 / 4 : ℝ) < δ := by
  let D : ℝ := C * (2 : ℝ) ^ (1 / 4 : ℝ)
  have hD : 0 ≤ D := mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have hCD : C ≤ D := by
    have hroot : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    simpa only [mul_one, D] using mul_le_mul_of_nonneg_left hroot hC
  obtain ⟨η, hη, hηε, hsmall, htail⟩ :=
    boundary_quarter_tolerance (C := D) ha hD hε hδ
  refine ⟨η, hη, hηε, ?_, ?_⟩
  · exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hη.le _)) hsmall
  · filter_upwards [htail] with j hj
    refine ⟨hj.1, ?_⟩
    exact lt_of_le_of_lt (boundary_floor_quarter_bound hC hj.1 hη.le)
      (by simpa only [D] using hj.2)

end
end GinibreProducts.Estimates
