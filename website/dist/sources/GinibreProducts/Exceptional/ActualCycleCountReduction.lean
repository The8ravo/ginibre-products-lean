import GinibreProducts.Ribbon.TraceCycleFiniteCuts
import GinibreProducts.Series.CycleVanishing
import GinibreProducts.Series.CycleEndToEnd

/-!
# From actual graded cut counts to the original exceptional coefficients

Every geometric input is an explicit unweighted cardinality of the actual
original matching-and-cut fibre. The finite cutoff, cut denominators and
two-face Boolean factor are derived. The input identities must still be
proved by the actual packet equivalences before these reductions give the
unconditional original cycle formulas.
-/

set_option autoImplicit false

namespace GinibreProducts.ActualCycleCountReduction
noncomputable section
attribute [local instance] Classical.propDecidable

open Ribbon Ribbon.TraceCycleFiniteCuts CycleCutFibreSums

local instance oneCutsFintype {K n : ℕ} (hK : 0 < K) (hn : 0 < n)
    (A : OneMatching (K := K) (n := n)) : Fintype (OneCuts hK hn A) :=
  Fintype.ofFinite _

local instance falseCutsFintype {K : ℕ} {n : Fin 2 → ℕ}
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (A : TraceTwoFaceFalseMatching K n) :
    Fintype (FalseCuts hK hn A) := Fintype.ofFinite _

theorem oneFaceCycleCount_of_actual_cut_fibres (K n : ℕ) (hK : 0 < K) (hn : 0 < n)
    (hfibres : ∀ r : ℕ, 0 < r →
      (Nat.card (OneCutFibre hK hn r) : ℚ) =
        (n : ℚ) * PowerSeries.coeff n (Matrix.trace (cycleDiagonalOperator K ^ r))) :
    (connectedGraphDefectCount K (fun _ : Fin 1 => n) (0 : ℤ) : ℚ) =
      oneFaceCycleCoefficient K n := by
  have hzero (r : ℕ) (hr : n < r) : Nat.card (OneCutFibre hK hn r) = 0 := by
    have h : (Nat.card (OneCutFibre hK hn r) : ℚ) = 0 := by
      rw [hfibres r (by omega), coeff_trace_matrix_pow_eq_zero_of_lt
        (cycleDiagonalOperator K) (cycleDiagonalOperator_outerConstant_zero K) r n hr,
        mul_zero]
    exact_mod_cast h
  have hle := turns_le_of_cutFibres_zero (OneCuts hK hn) (oneTurns hK hn) n
    (fun A => by rw [card_oneCuts hK hn]; have := oneTurns_pos hK hn A; omega) hzero
  have hcount := oneFace_card_eq_trace_of_cutFibres (OneCuts hK hn) (oneTurns hK hn)
    (cycleDiagonalOperator K) n (oneTurns_pos hK hn) hle (card_oneCuts hK hn)
    (fun r hr => hfibres r (by have := (Finset.mem_Icc.mp hr).1; omega))
  calc
    (connectedGraphDefectCount K (fun _ : Fin 1 => n) (0 : ℤ) : ℚ) =
        (Nat.card (OneMatching (K := K) (n := n)) : ℚ) := by
      exact_mod_cast (TraceCycleFiniteCuts.card_matching K (fun _ : Fin 1 => n)).symm
    _ = oneFaceCycleFromTrace (cycleDiagonalOperator K) n := hcount
    _ = oneFaceCycleCoefficient K n := oneFaceCycleFromTrace_cycleDiagonalOperator K n hn

theorem twoFaceCycleCount_of_actual_cut_fibres (K : ℕ) (n : Fin 2 → ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j)
    (hfibres : ∀ r : ℕ, 0 < r →
      (Nat.card (FalseCutFibre hK hn r) : ℚ) =
        (n 0 : ℚ) * (n 1 : ℚ) * PowerSeries.coeff (n 1)
          (PowerSeries.coeff (n 0) (Matrix.trace (cycleBivariateOperator K ^ r)))) :
    (connectedGraphDefectCount K n (0 : ℤ) : ℚ) = twoFaceCycleCoefficient K (n 0) (n 1) := by
  have hzero (r : ℕ) (hr : n 0 < r) : Nat.card (FalseCutFibre hK hn r) = 0 := by
    have h : (Nat.card (FalseCutFibre hK hn r) : ℚ) = 0 := by
      rw [hfibres r (by omega), coeff_trace_matrix_pow_eq_zero_of_lt
        (cycleBivariateOperator K) (cycleBivariateOperator_outerConstant_zero K) r (n 0) hr,
        map_zero, mul_zero]
    exact_mod_cast h
  have hle := turns_le_of_cutFibres_zero (FalseCuts hK hn) (falseTurns hK hn) (n 0)
    (fun A => by rw [card_falseCuts hK hn]; exact falseTurns_pos hK hn A) hzero
  have hcount := twoFace_twice_card_eq_trace_of_cutFibres (FalseCuts hK hn) (falseTurns hK hn)
    (cycleBivariateOperator K) (n 0) (n 1) (falseTurns_pos hK hn) hle (card_falseCuts hK hn)
    (fun r hr => hfibres r (by have := (Finset.mem_Icc.mp hr).1; omega))
  calc
    (connectedGraphDefectCount K n (0 : ℤ) : ℚ) =
        2 * (Nat.card (TraceTwoFaceFalseMatching K n) : ℚ) := by
      exact_mod_cast count_twoFaces_eq_twice_false K n
    _ = twoFaceCycleFromTrace (cycleBivariateOperator K) (n 0) (n 1) := hcount
    _ = twoFaceCycleCoefficient K (n 0) (n 1) :=
      twoFaceCycleFromTrace_cycleBivariateOperator K (n 0) (n 1) (hn 0) (hn 1)

end
end GinibreProducts.ActualCycleCountReduction
