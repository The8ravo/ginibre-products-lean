import GinibreProducts.Tails.AlternatingCycles
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Prod
import Lean.Elab.Tactic.Omega
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The alternating-cycle loss of a matching chain and its exponential bound. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Tails
noncomputable section

open Probability Probability.WickMatching

variable {S : Type*}

/-- Total lost-cycle defect of the chain with initial matching `η`, final
matching `ζ`, and `K` freely chosen interior matchings. -/
def matchingChainDefect (p K : ℕ) (η ζ : PerfectMatching S)
    (layers : Fin K → PerfectMatching S) : ℕ :=
  let chain : Fin (K + 2) → PerfectMatching S :=
    Fin.cons η (Fin.snoc layers ζ)
  Finset.univ.sum (fun i : Fin (K + 1) =>
    p - alternatingCycleCount (chain (Fin.castSucc i)) (chain (Fin.succ i)))
theorem matchingChainDefect_zero (p : ℕ)
    (η ζ : PerfectMatching S) (layers : Fin 0 → PerfectMatching S) :
    matchingChainDefect p 0 η ζ layers =
      p - alternatingCycleCount η ζ := by
  simp [matchingChainDefect, Fin.snoc_zero]
theorem matchingChainDefect_succ (p K : ℕ)
    (η ζ π : PerfectMatching S) (layers : Fin K → PerfectMatching S) :
    matchingChainDefect p (K + 1) η ζ (Fin.cons π layers) =
      (p - alternatingCycleCount η π) +
        matchingChainDefect p K π ζ layers := by
  unfold matchingChainDefect
  dsimp only
  rw [Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, Fin.castSucc_succ,
    Fin.cons_zero, Fin.cons_succ]
  simp_rw [← Fin.cons_snoc_eq_snoc_cons π layers ζ]
  simp only [Fin.cons_zero, Fin.cons_succ]

variable {T : Type*} [Fintype S] [Fintype T]

private def rowSum (p : ℕ) (z : ℝ) (η : PerfectMatching S) : ℝ :=
  ∑ π : PerfectMatching S, z ^ (p - alternatingCycleCount η π)

private theorem rowSum_congr (p : ℕ) (z : ℝ) (e : S ≃ T)
    (η : PerfectMatching S) : rowSum p z η = rowSum p z (transportMatching e η) := by
  unfold rowSum
  refine Fintype.sum_equiv (perfectMatchingCongr e) _ _ (fun π => ?_)
  change z ^ (p - alternatingCycleCount η π) =
    z ^ (p - alternatingCycleCount (transportMatching e η) (transportMatching e π))
  rw [alternatingCycleCount_congr]

private theorem rowSum_succ (p : ℕ) (z : ℝ) (η : PerfectMatching S)
    (hcard : Fintype.card S = 2 * p) :
    rowSum (p + 1) z (addPair η) = (1 + 2 * (p : ℝ) * z) * rowSum p z η := by
  classical
  let e := matchingInsertionEquiv S
  have hleft (π : PerfectMatching S) :
      p + 1 - alternatingCycleCount (addPair η) (e.symm (Sum.inl π)) =
        p - alternatingCycleCount η π := by
    rw [show e.symm (Sum.inl π) = addPair π from matchingInsertionEquiv_symm_inl π,
      alternatingCycleCount_addPair]
    omega
  have hright (π : PerfectMatching S) (x : S) :
      p + 1 - alternatingCycleCount (addPair η) (e.symm (Sum.inr (π, x))) =
        (p - alternatingCycleCount η π) + 1 := by
    rw [show e.symm (Sum.inr (π, x)) = insertAt π x from matchingInsertionEquiv_symm_inr π x,
      alternatingCycleCount_insertAt]
    have := alternatingCycleCount_le_pairs η π p hcard
    omega
  unfold rowSum
  calc
    _ = ∑ q : PerfectMatching S ⊕ (PerfectMatching S × S),
          z ^ (p + 1 - alternatingCycleCount (addPair η) (e.symm q)) :=
      Fintype.sum_equiv e _ _ (by intro M; simp)
    _ = _ := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp_rw [hleft, hright, pow_succ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcard, Nat.cast_mul, Nat.cast_ofNat, add_mul, one_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun π _ => by ring)

private theorem rowSum_fin_le_exp (p : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (η : PerfectMatching (Fin (2 * p))) : rowSum p z η ≤ Real.exp ((p : ℝ) ^ 2 * z) := by
  induction p with
  | zero =>
    letI : Subsingleton (PerfectMatching (Fin 0)) :=
      ⟨fun M N => perfectMatching_ext (fun x => Fin.elim0 x)⟩
    unfold rowSum
    rw [Fintype.sum_subsingleton _ η]
    simp
  | succ p ih =>
    let e : Fin (2 * p + 2) ≃ Option (Option (Fin (2 * p))) :=
      (finSuccEquiv (2 * p + 1)).trans (Equiv.optionCongr (finSuccEquiv (2 * p)))
    let M := transportMatching e η
    let d := outerSwap (outerPartner M)
    let A := normalizeMatching M
    have hA : transportMatching d M = addPair (removeOuterPair A) := by
      rw [addPair_eq_addOuterPair]
      exact (congrArg Subtype.val (addOuterPair_removeOuterPair A)).symm
    rw [rowSum_congr (p + 1) z e η]
    change rowSum (p + 1) z M ≤ _
    rw [rowSum_congr (p + 1) z d M, hA,
      rowSum_succ p z (removeOuterPair A) (Fintype.card_fin _)]
    calc
      _ ≤ (1 + 2 * (p : ℝ) * z) * Real.exp ((p : ℝ) ^ 2 * z) :=
        mul_le_mul_of_nonneg_left (ih (removeOuterPair A)) (by positivity)
      _ ≤ Real.exp (2 * (p : ℝ) * z) * Real.exp ((p : ℝ) ^ 2 * z) :=
        mul_le_mul_of_nonneg_right (by
          simpa [add_comm] using (Real.add_one_le_exp (2 * (p : ℝ) * z))) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        push_cast
        linarith [show ((p : ℝ) + 1) ^ 2 * z =
          2 * (p : ℝ) * z + (p : ℝ) ^ 2 * z + z by ring]

/-- For a fixed reference matching, the total weight of one transition is
bounded by the exponential of its pair-insertion weights. -/
theorem matchingRowTiltedSum_le_exp (p : ℕ) (η : PerfectMatching S)
    (hcard : Fintype.card S = 2 * p) {z : ℝ} (hz : 0 ≤ z) :
    (∑ π : PerfectMatching S, z ^ (p - alternatingCycleCount η π)) ≤
      Real.exp ((p : ℝ) ^ 2 * z) := by
  let e : S ≃ Fin (2 * p) := Fintype.equivOfCardEq (by simpa using hcard)
  change rowSum p z η ≤ _
  rw [rowSum_congr p z e η]
  exact rowSum_fin_le_exp p hz (transportMatching e η)

/-- Tilt a chain by its total loss. The final endpoint is prescribed, and
the final transition has weight at most one. -/
theorem matchingChainTiltedSum_le_exp (p K : ℕ) (η ζ : PerfectMatching S)
    (hcard : Fintype.card S = 2 * p) {z : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1) :
    (∑ layers : Fin K → PerfectMatching S, z ^ matchingChainDefect p K η ζ layers) ≤
      Real.exp ((K : ℝ) * (p : ℝ) ^ 2 * z) := by
  classical
  induction K generalizing η with
  | zero =>
    simp only [matchingChainDefect_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, pow_zero, one_nsmul, Nat.cast_zero, zero_mul, Real.exp_zero]
    exact pow_le_one₀ hz hz₁
  | succ K ih =>
    let e : PerfectMatching S × (Fin K → PerfectMatching S) ≃
        (Fin (K + 1) → PerfectMatching S) :=
      Fin.consEquiv (fun _ : Fin (K + 1) => PerfectMatching S)
    have he (q : PerfectMatching S × (Fin K → PerfectMatching S)) : e q = Fin.cons q.1 q.2 := rfl
    calc
      _ = ∑ q : PerfectMatching S × (Fin K → PerfectMatching S),
          z ^ matchingChainDefect p (K + 1) η ζ (e q) :=
        Fintype.sum_equiv e.symm _ _ (by intro layers; simp)
      _ = ∑ π : PerfectMatching S, z ^ (p - alternatingCycleCount η π) *
          ∑ layers : Fin K → PerfectMatching S, z ^ matchingChainDefect p K π ζ layers := by
        simp only [Fintype.sum_prod_type, he, matchingChainDefect_succ, pow_add,
          Finset.mul_sum]
      _ ≤ ∑ π : PerfectMatching S, z ^ (p - alternatingCycleCount η π) *
          Real.exp ((K : ℝ) * (p : ℝ) ^ 2 * z) :=
        Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (ih π) (pow_nonneg hz _)
      _ ≤ Real.exp ((p : ℝ) ^ 2 * z) * Real.exp ((K : ℝ) * (p : ℝ) ^ 2 * z) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (matchingRowTiltedSum_le_exp p η hcard hz)
          (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring

end
end GinibreProducts.Tails
