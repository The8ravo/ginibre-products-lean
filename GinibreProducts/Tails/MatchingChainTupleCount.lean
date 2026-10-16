import GinibreProducts.Tails.ReleasedMatchingChain
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Prod
import Lean.Elab.Tactic.Omega

/-!
# Fixed-terminal matching chains as finite tuples

The recursive fixed-terminal chain count counts exactly the tuples of the
`K` freely chosen matchings between the two fixed boundary matchings.  This
is the finite combinatorial bridge needed to apply the coefficient bound to
the actual Wick matching tuples.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Tails
noncomputable section

open Probability

variable {S : Type*} [Fintype S]

/-- Total lost-cycle defect of the chain with initial matching `η`, final
matching `ζ`, and `K` freely chosen interior matchings. -/
def matchingChainDefect (p K : ℕ) (η ζ : PerfectMatching S)
    (layers : Fin K → PerfectMatching S) : ℕ :=
  let chain : Fin (K + 2) → PerfectMatching S :=
    Fin.cons η (Fin.snoc layers ζ)
  Finset.univ.sum (fun i : Fin (K + 1) =>
    p - alternatingCycleCount (chain (Fin.castSucc i)) (chain (Fin.succ i)))

private theorem matchingChainDefect_zero (p : ℕ)
    (η ζ : PerfectMatching S) (layers : Fin 0 → PerfectMatching S) :
    matchingChainDefect p 0 η ζ layers =
      p - alternatingCycleCount η ζ := by
  simp [matchingChainDefect, Fin.sum_univ_one, Fin.snoc_zero]

private theorem matchingChainDefect_succ (p K : ℕ)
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

private def matchingChainTupleDecomposeEquiv (p K d : ℕ)
    (η ζ : PerfectMatching S) :
    {layers : Fin (K + 1) → PerfectMatching S //
      matchingChainDefect p (K + 1) η ζ layers = d} ≃
      Σ π : PerfectMatching S,
        {layers : Fin K → PerfectMatching S //
          (p - alternatingCycleCount η π) +
            matchingChainDefect p K π ζ layers = d} := by
  classical
  let e₀ : (Fin (K + 1) → PerfectMatching S) ≃
      PerfectMatching S × (Fin K → PerfectMatching S) :=
    (Fin.consEquiv (fun _ : Fin (K + 1) => PerfectMatching S)).symm
  let e₁ :
      {layers : Fin (K + 1) → PerfectMatching S //
        matchingChainDefect p (K + 1) η ζ layers = d} ≃
      {q : PerfectMatching S × (Fin K → PerfectMatching S) //
        (p - alternatingCycleCount η q.1) +
          matchingChainDefect p K q.1 ζ q.2 = d} :=
    e₀.subtypeEquiv (by
      intro layers
      change matchingChainDefect p (K + 1) η ζ layers = d ↔
        (p - alternatingCycleCount η (layers 0)) +
          matchingChainDefect p K (layers 0) ζ (Fin.tail layers) = d
      have hdefect : matchingChainDefect p (K + 1) η ζ layers =
          (p - alternatingCycleCount η (layers 0)) +
            matchingChainDefect p K (layers 0) ζ (Fin.tail layers) := by
        simpa only [Fin.cons_self_tail] using
          (matchingChainDefect_succ p K η ζ (layers 0) (Fin.tail layers))
      rw [hdefect])
  exact e₁.trans (Equiv.subtypeProdEquivSigmaSubtype
    (fun π layers =>
      (p - alternatingCycleCount η π) +
        matchingChainDefect p K π ζ layers = d))

private theorem card_matchingChainDefect_succ (p K d : ℕ)
    (η ζ : PerfectMatching S) :
    Fintype.card {layers : Fin (K + 1) → PerfectMatching S //
      matchingChainDefect p (K + 1) η ζ layers = d} =
      ∑ π : PerfectMatching S,
        if p - alternatingCycleCount η π ≤ d then
          Fintype.card {layers : Fin K → PerfectMatching S //
            matchingChainDefect p K π ζ layers =
              d - (p - alternatingCycleCount η π)}
        else 0 := by
  classical
  rw [Fintype.card_congr (matchingChainTupleDecomposeEquiv p K d η ζ),
    Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro π _
  by_cases hle : p - alternatingCycleCount η π ≤ d
  · rw [if_pos hle]
    apply Fintype.card_congr
    refine (Equiv.refl (Fin K → PerfectMatching S)).subtypeEquiv ?_
    intro layers
    change (p - alternatingCycleCount η π) +
        matchingChainDefect p K π ζ layers = d ↔
      matchingChainDefect p K π ζ layers =
        d - (p - alternatingCycleCount η π)
    omega
  · rw [if_neg hle]
    haveI : IsEmpty {layers : Fin K → PerfectMatching S //
        (p - alternatingCycleCount η π) +
          matchingChainDefect p K π ζ layers = d} :=
      ⟨fun x => hle (by have hx := x.2; omega)⟩
    exact Fintype.card_eq_zero

private theorem fixedTerminalMatchingChainCount_one (p d : ℕ)
    (η ζ : PerfectMatching S) :
    fixedTerminalMatchingChainCount p ζ 1 η d =
      if p - alternatingCycleCount η ζ = d then 1 else 0 := by
  classical
  rw [show (1 : ℕ) = 0 + 1 by rfl,
    fixedTerminalMatchingChainCount_succ]
  simp only [fixedTerminalMatchingChainCount_zero]
  have hterm (π : PerfectMatching S) :
      (if p - alternatingCycleCount η π ≤ d then
          (if π = ζ ∧ d - (p - alternatingCycleCount η π) = 0 then 1 else 0)
        else 0) =
      if π = ζ then
        (if p - alternatingCycleCount η ζ = d then 1 else 0)
      else 0 := by
    by_cases hp : π = ζ
    · subst π
      simp only [eq_self_iff_true, true_and, ite_true]
      split_ifs <;> omega
    · simp [hp]
  simp_rw [hterm]
  simp

private theorem card_matchingChainDefect_zero (p d : ℕ)
    (η ζ : PerfectMatching S) :
    Fintype.card {layers : Fin 0 → PerfectMatching S //
      matchingChainDefect p 0 η ζ layers = d} =
      if p - alternatingCycleCount η ζ = d then 1 else 0 := by
  classical
  rw [Fintype.card_subtype]
  simp only [matchingChainDefect_zero]
  by_cases hd : p - alternatingCycleCount η ζ = d
  · simp [hd, Fintype.card_fun]
  · simp [hd]

/-- The recursive fixed-terminal count is exactly the number of interior
matching tuples with the indicated total transition defect. -/
theorem fixedTerminalMatchingChainCount_eq_card_matchingChainDefect
    (p K d : ℕ) (η ζ : PerfectMatching S) :
    fixedTerminalMatchingChainCount p ζ (K + 1) η d =
      Fintype.card {layers : Fin K → PerfectMatching S //
        matchingChainDefect p K η ζ layers = d} := by
  induction K generalizing η d with
  | zero =>
      rw [fixedTerminalMatchingChainCount_one, card_matchingChainDefect_zero]
  | succ K ih =>
      rw [fixedTerminalMatchingChainCount_succ,
        card_matchingChainDefect_succ]
      apply Finset.sum_congr rfl
      intro π _
      by_cases hle : p - alternatingCycleCount η π ≤ d
      · simp only [if_pos hle]
        exact ih (η := π) (d := d - (p - alternatingCycleCount η π))
      · simp [hle]

end
end GinibreProducts.Tails
