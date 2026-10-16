import GinibreProducts.Exceptional.CycleCoefficients
import Mathlib.Algebra.BigOperators.Intervals
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The finite two-face cycle binomial telescope

The sum in the two-face cycle proposition has support
`1 ≤ ℓ ≤ min n₁ (K * n₂)`.  In particular, the first binomial factor must be
extended by zero beyond `n₁`: natural-number subtraction alone would change
`choose A (n₁ - ℓ)` into `choose A 0` there.  The ratio identity below is
proved with this exact support, and the finite telescope has no limiting or
asymptotic assumption.
-/

set_option autoImplicit false

namespace GinibreProducts

noncomputable section

/-- Product of the two binomial coefficients, zero-extended past the first
coefficient's support.  The second coefficient vanishes automatically when
`ℓ > K * n₂`. -/
def twoFaceCycleBinomialTermNat (K n₁ n₂ ℓ : ℕ) : ℕ :=
  if ℓ ≤ n₁ then
    Nat.choose ((K + 1) * n₁) (n₁ - ℓ) *
      Nat.choose ((K + 1) * n₂) (n₂ + ℓ)
  else 0

/-- Consecutive binomial products satisfy the hypergeometric ratio, including
at the boundary of their finite support. -/
theorem twoFaceCycleBinomial_ratio (K n₁ n₂ ℓ : ℕ) :
    (K * n₁ + ℓ + 1) * (n₂ + ℓ + 1) *
        twoFaceCycleBinomialTermNat K n₁ n₂ (ℓ + 1) =
      (n₁ - ℓ) * (K * n₂ - ℓ) *
        twoFaceCycleBinomialTermNat K n₁ n₂ ℓ := by
  by_cases hℓ : ℓ < n₁
  · have hle : ℓ ≤ n₁ := Nat.le_of_lt hℓ
    have hle' : ℓ + 1 ≤ n₁ := hℓ
    have hfirstComplement :
        (K + 1) * n₁ - (n₁ - (ℓ + 1)) = K * n₁ + ℓ + 1 := by
      simp only [add_mul, one_mul]
      omega
    have hfirstIndex : n₁ - (ℓ + 1) + 1 = n₁ - ℓ := by omega
    have hfirst :
        (K * n₁ + ℓ + 1) *
            Nat.choose ((K + 1) * n₁) (n₁ - (ℓ + 1)) =
          (n₁ - ℓ) * Nat.choose ((K + 1) * n₁) (n₁ - ℓ) := by
      calc
        (K * n₁ + ℓ + 1) *
            Nat.choose ((K + 1) * n₁) (n₁ - (ℓ + 1)) =
            Nat.choose ((K + 1) * n₁) (n₁ - (ℓ + 1)) *
              ((K + 1) * n₁ - (n₁ - (ℓ + 1))) := by
                rw [hfirstComplement]
                ac_rfl
        _ = Nat.choose ((K + 1) * n₁) (n₁ - (ℓ + 1) + 1) *
              (n₁ - (ℓ + 1) + 1) :=
                (Nat.choose_succ_right_eq _ _).symm
        _ = (n₁ - ℓ) * Nat.choose ((K + 1) * n₁) (n₁ - ℓ) := by
          rw [hfirstIndex]
          ac_rfl
    have hsecondComplement :
        (K + 1) * n₂ - (n₂ + ℓ) = K * n₂ - ℓ := by
      simp only [add_mul, one_mul]
      omega
    have hsecond :
        (n₂ + ℓ + 1) * Nat.choose ((K + 1) * n₂) (n₂ + ℓ + 1) =
          (K * n₂ - ℓ) * Nat.choose ((K + 1) * n₂) (n₂ + ℓ) := by
      calc
        (n₂ + ℓ + 1) * Nat.choose ((K + 1) * n₂) (n₂ + ℓ + 1) =
            Nat.choose ((K + 1) * n₂) (n₂ + ℓ + 1) * (n₂ + ℓ + 1) := by
              ac_rfl
        _ = Nat.choose ((K + 1) * n₂) (n₂ + ℓ) *
              ((K + 1) * n₂ - (n₂ + ℓ)) :=
                Nat.choose_succ_right_eq _ _
        _ = (K * n₂ - ℓ) * Nat.choose ((K + 1) * n₂) (n₂ + ℓ) := by
          rw [hsecondComplement]
          ac_rfl
    simp only [twoFaceCycleBinomialTermNat, if_pos hle, if_pos hle']
    calc
      _ = ((K * n₁ + ℓ + 1) *
              Nat.choose ((K + 1) * n₁) (n₁ - (ℓ + 1))) *
            ((n₂ + ℓ + 1) *
              Nat.choose ((K + 1) * n₂) (n₂ + ℓ + 1)) := by ring
      _ = ((n₁ - ℓ) * Nat.choose ((K + 1) * n₁) (n₁ - ℓ)) *
            ((K * n₂ - ℓ) * Nat.choose ((K + 1) * n₂) (n₂ + ℓ)) := by
              rw [hfirst, hsecond]
      _ = _ := by ring
  · have hzero : n₁ - ℓ = 0 := by omega
    have hnext : ¬ ℓ + 1 ≤ n₁ := by omega
    simp [twoFaceCycleBinomialTermNat, hzero, hnext]

private theorem twoFaceCycleBinomial_boundary (K n₁ n₂ : ℕ) :
    twoFaceCycleBinomialTermNat K n₁ n₂
      (min n₁ (K * n₂) + 1) = 0 := by
  by_cases h : n₁ ≤ K * n₂
  · rw [min_eq_left h]
    simp [twoFaceCycleBinomialTermNat]
  · have hright : K * n₂ ≤ n₁ := by omega
    rw [min_eq_right hright]
    have hindex : (K + 1) * n₂ < n₂ + (K * n₂ + 1) := by
      simp only [add_mul, one_mul]
      omega
    have hchoose :
        Nat.choose ((K + 1) * n₂) (n₂ + (K * n₂ + 1)) = 0 :=
      Nat.choose_eq_zero_of_lt hindex
    simp [twoFaceCycleBinomialTermNat, hchoose]

private def twoFaceCycleFlux (K n₁ n₂ ℓ : ℕ) : ℚ :=
  ((K * n₁ + ℓ : ℕ) : ℚ) * ((n₂ + ℓ : ℕ) : ℚ) *
    (twoFaceCycleBinomialTermNat K n₁ n₂ ℓ : ℚ)

private theorem twoFaceCycle_polynomial (K n₁ n₂ ℓ : ℕ)
    (h₁ : ℓ ≤ n₁) (h₂ : ℓ ≤ K * n₂) :
    (((K + 1) * (n₁ + n₂) : ℕ) : ℚ) * (ℓ : ℚ) +
        ((n₁ - ℓ : ℕ) : ℚ) * ((K * n₂ - ℓ : ℕ) : ℚ) =
      ((K * n₁ + ℓ : ℕ) : ℚ) * ((n₂ + ℓ : ℕ) : ℚ) := by
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_sub h₁, Nat.cast_sub h₂]
  ring

private theorem twoFaceCycle_telescope_step (K n₁ n₂ ℓ : ℕ)
    (hℓ : ℓ ≤ min n₁ (K * n₂)) :
    (((K + 1) * (n₁ + n₂) : ℕ) : ℚ) * (ℓ : ℚ) *
        (twoFaceCycleBinomialTermNat K n₁ n₂ ℓ : ℚ) +
      twoFaceCycleFlux K n₁ n₂ (ℓ + 1) =
      twoFaceCycleFlux K n₁ n₂ ℓ := by
  have h₁ : ℓ ≤ n₁ := le_trans hℓ (min_le_left _ _)
  have h₂ : ℓ ≤ K * n₂ := le_trans hℓ (min_le_right _ _)
  have hrNat := twoFaceCycleBinomial_ratio K n₁ n₂ ℓ
  have hr :
      ((K * n₁ + ℓ + 1 : ℕ) : ℚ) *
          ((n₂ + ℓ + 1 : ℕ) : ℚ) *
          (twoFaceCycleBinomialTermNat K n₁ n₂ (ℓ + 1) : ℚ) =
        ((n₁ - ℓ : ℕ) : ℚ) *
          ((K * n₂ - ℓ : ℕ) : ℚ) *
          (twoFaceCycleBinomialTermNat K n₁ n₂ ℓ : ℚ) := by
    simpa only [Nat.cast_mul] using congrArg (fun x : ℕ => (x : ℚ)) hrNat
  dsimp [twoFaceCycleFlux]
  simp only [Nat.add_assoc] at hr ⊢
  rw [hr]
  calc
    _ = ((((K + 1) * (n₁ + n₂) : ℕ) : ℚ) * (ℓ : ℚ) +
          ((n₁ - ℓ : ℕ) : ℚ) * ((K * n₂ - ℓ : ℕ) : ℚ)) *
          (twoFaceCycleBinomialTermNat K n₁ n₂ ℓ : ℚ) := by ring
    _ = _ := by rw [twoFaceCycle_polynomial K n₁ n₂ ℓ h₁ h₂]

private theorem twoFaceCycle_telescope_range (K n₁ n₂ : ℕ) :
    (((K + 1) * (n₁ + n₂) : ℕ) : ℚ) *
      (∑ ℓ ∈ Finset.range (min n₁ (K * n₂) + 1),
        (ℓ : ℚ) * (twoFaceCycleBinomialTermNat K n₁ n₂ ℓ : ℚ)) =
      (K : ℚ) * (n₁ : ℚ) * (n₂ : ℚ) *
        (Nat.choose ((K + 1) * n₁) n₁ : ℚ) *
        (Nat.choose ((K + 1) * n₂) n₂ : ℚ) := by
  let L := min n₁ (K * n₂)
  let d : ℚ := (((K + 1) * (n₁ + n₂) : ℕ) : ℚ)
  let t : ℕ → ℚ := fun ℓ =>
    (ℓ : ℚ) * (twoFaceCycleBinomialTermNat K n₁ n₂ ℓ : ℚ)
  have htelescope : ∀ m ≤ L + 1,
      d * (∑ ℓ ∈ Finset.range m, t ℓ) + twoFaceCycleFlux K n₁ n₂ m =
        twoFaceCycleFlux K n₁ n₂ 0 := by
    intro m
    induction m with
    | zero =>
        intro _
        simp [t]
    | succ m ih =>
        intro hm
        have hmL : m ≤ L := by omega
        have hstep := twoFaceCycle_telescope_step K n₁ n₂ m hmL
        have hstep' :
            d * t m + twoFaceCycleFlux K n₁ n₂ (m + 1) =
              twoFaceCycleFlux K n₁ n₂ m := by
          calc
            d * t m + twoFaceCycleFlux K n₁ n₂ (m + 1) =
                (((K + 1) * (n₁ + n₂) : ℕ) : ℚ) * (m : ℚ) *
                  (twoFaceCycleBinomialTermNat K n₁ n₂ m : ℚ) +
                  twoFaceCycleFlux K n₁ n₂ (m + 1) := by
                    dsimp [d, t]
                    ring
            _ = twoFaceCycleFlux K n₁ n₂ m := hstep
        rw [Finset.sum_range_succ]
        calc
          d * ((∑ ℓ ∈ Finset.range m, t ℓ) + t m) +
              twoFaceCycleFlux K n₁ n₂ (m + 1) =
            d * (∑ ℓ ∈ Finset.range m, t ℓ) +
              (d * t m + twoFaceCycleFlux K n₁ n₂ (m + 1)) := by ring
          _ = d * (∑ ℓ ∈ Finset.range m, t ℓ) +
              twoFaceCycleFlux K n₁ n₂ m := by rw [hstep']
          _ = twoFaceCycleFlux K n₁ n₂ 0 := ih (by omega)
  have hboundary := twoFaceCycleBinomial_boundary K n₁ n₂
  have hlast := htelescope (L + 1) le_rfl
  have hzero : twoFaceCycleFlux K n₁ n₂ (L + 1) = 0 := by
    simp [twoFaceCycleFlux, L, hboundary]
  rw [hzero, add_zero] at hlast
  have hfirst :
      twoFaceCycleFlux K n₁ n₂ 0 =
        (K : ℚ) * (n₁ : ℚ) * (n₂ : ℚ) *
          (Nat.choose ((K + 1) * n₁) n₁ : ℚ) *
          (Nat.choose ((K + 1) * n₂) n₂ : ℚ) := by
    simp [twoFaceCycleFlux, twoFaceCycleBinomialTermNat]
    ring
  simpa only [L, d, t, hfirst] using hlast

private theorem twoFaceCycle_sum_range_eq_Icc (K n₁ n₂ : ℕ) :
    (∑ ℓ ∈ Finset.range (min n₁ (K * n₂) + 1),
      (ℓ : ℚ) * (twoFaceCycleBinomialTermNat K n₁ n₂ ℓ : ℚ)) =
    ∑ ℓ ∈ Finset.Icc 1 (min n₁ (K * n₂)),
      (ℓ : ℚ) *
        (Nat.choose ((K + 1) * n₁) (n₁ - ℓ) : ℚ) *
        (Nat.choose ((K + 1) * n₂) (n₂ + ℓ) : ℚ) := by
  let L := min n₁ (K * n₂)
  have hset : Finset.range (L + 1) =
      insert 0 (Finset.Icc 1 L) := by
    ext ℓ
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  change (∑ ℓ ∈ Finset.range (L + 1),
      (ℓ : ℚ) * (twoFaceCycleBinomialTermNat K n₁ n₂ ℓ : ℚ)) = _
  rw [hset, Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 L)]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  have hle : ℓ ≤ n₁ :=
    le_trans (Finset.mem_Icc.mp hℓ).2 (min_le_left n₁ (K * n₂))
  simp only [twoFaceCycleBinomialTermNat, if_pos hle, Nat.cast_mul]
  ring

/-- Exact finite sum identity of the two-face cycle proposition, with the
manuscript's literal cutoff `min(n₁,K n₂)`.  It holds also in the degenerate
zero cases, where both sides vanish. -/
theorem twoFaceCycle_binomial_telescope (K n₁ n₂ : ℕ) :
    (((K + 1) * (n₁ + n₂) : ℕ) : ℚ) *
      (∑ ℓ ∈ Finset.Icc 1 (min n₁ (K * n₂)),
        (ℓ : ℚ) *
          (Nat.choose ((K + 1) * n₁) (n₁ - ℓ) : ℚ) *
          (Nat.choose ((K + 1) * n₂) (n₂ + ℓ) : ℚ)) =
      (K : ℚ) * (n₁ : ℚ) * (n₂ : ℚ) *
        (Nat.choose ((K + 1) * n₁) n₁ : ℚ) *
        (Nat.choose ((K + 1) * n₂) n₂ : ℚ) := by
  rw [← twoFaceCycle_sum_range_eq_Icc]
  exact twoFaceCycle_telescope_range K n₁ n₂

/-- The closed form in the manuscript for the exceptional two-face cycle. -/
theorem twoFaceCycleCoefficient_eq_closedForm (K n₁ n₂ : ℕ)
    (hK : 0 < K) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    twoFaceCycleCoefficient K n₁ n₂ =
      twoFaceCycleClosedForm K n₁ n₂ := by
  let d : ℚ := (K + 1 : ℚ) * ((n₁ + n₂ : ℕ) : ℚ)
  let s : ℚ := ∑ ℓ ∈ Finset.Icc 1 (min n₁ (K * n₂)),
    (ℓ : ℚ) *
      (Nat.choose ((K + 1) * n₁) (n₁ - ℓ) : ℚ) *
      (Nat.choose ((K + 1) * n₂) (n₂ + ℓ) : ℚ)
  let a : ℚ := (K : ℚ) * (n₁ : ℚ) * (n₂ : ℚ) *
    (Nat.choose ((K + 1) * n₁) n₁ : ℚ) *
    (Nat.choose ((K + 1) * n₂) n₂ : ℚ)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have htel : d * s = a := by
    simpa only [d, s, a, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      twoFaceCycle_binomial_telescope K n₁ n₂
  have hs : s = a / d := by
    apply (eq_div_iff hd).2
    simpa only [mul_comm] using htel
  change 2 * s = 2 * (K : ℚ) * (n₁ : ℚ) * (n₂ : ℚ) /
      d * (Nat.choose ((K + 1) * n₁) n₁ : ℚ) *
        (Nat.choose ((K + 1) * n₂) n₂ : ℚ)
  rw [hs]
  dsimp [a]
  ring

end

end GinibreProducts
