import GinibreProducts.Model.ScaleAsymptotics
import Mathlib.Order.Interval.Finset.Nat

/-! Integer power windows are eventually nonempty on every fixed positive interval. -/

set_option autoImplicit false
open Filter
namespace GinibreProducts
noncomputable section

/-- At every positive dimension and factor count, the admissible integer
vectors form a finite set, even if the interval is empty. -/
lemma powerWindow_finite {s N K : ℕ} {ε M : ℝ} (hN : 0 < N) (hK : 0 < K) :
    {n : Fin s → ℕ | powerWindow N K ε M n}.Finite := by
  have hscale := edgeScale_pos hN hK
  have hfinite : {n : Fin s → ℕ | ∀ j, n j ∈ Set.Iic ⌊M * edgeScale N K⌋₊}.Finite :=
    Set.Finite.pi' (fun _ => Set.finite_Iic _)
  apply hfinite.subset
  intro n hn j
  exact Nat.le_floor ((div_le_iff₀ hscale).mp (hn j).2.2)

/-- Rounding the lower endpoint upward gives admissible powers once the window
has real width at least one. The same power may be used for all trace factors. -/
lemma powerWindow_ceil_const {s N K : ℕ} {ε M : ℝ}
    (hN : 0 < N) (hK : 0 < K) (hε : 0 < ε) (hεM : ε < M)
    (hwide : 1 / (M - ε) ≤ edgeScale N K) :
    powerWindow N K ε M (fun _ : Fin s => ⌈ε * edgeScale N K⌉₊) := by
  have hscale := edgeScale_pos hN hK
  have hgap : 0 < M - ε := sub_pos.mpr hεM
  have hwidth : 1 ≤ (M - ε) * edgeScale N K := by
    have hw := (div_le_iff₀ hgap).mp hwide
    nlinarith
  intro j
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Nat.one_le_ceil_iff.mpr (mul_pos hε hscale))
  · exact (le_div_iff₀ hscale).mpr (Nat.le_ceil (ε * edgeScale N K))
  · apply (div_le_iff₀ hscale).mpr
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hε.le hscale.le)
    nlinarith

/-- The threshold depends on the sequence and the fixed interval, and is
independent of the power vector. No convention for an empty supremum is needed
after this threshold. -/
lemma powerWindow_eventually_nonempty {K : ℕ → ℕ} (hK : sublinearFactors K)
    (s : ℕ) {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M) :
    ∀ᶠ N : ℕ in atTop, ∃ n : Fin s → ℕ, powerWindow N (K N) ε M n := by
  filter_upwards [eventually_gt_atTop 0,
    (edgeScale_tendsto_atTop hK).eventually_ge_atTop (1 / (M - ε))] with N hN hw
  exact ⟨fun _ => ⌈ε * edgeScale N (K N)⌉₊,
    powerWindow_ceil_const hN (hK.1 N hN) hε hεM hw⟩

end
end GinibreProducts
