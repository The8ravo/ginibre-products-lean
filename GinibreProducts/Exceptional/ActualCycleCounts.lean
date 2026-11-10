import GinibreProducts.Ribbon.TraceCycleFiniteCuts
import GinibreProducts.Series.CycleVanishing
import GinibreProducts.Series.CycleEndToEnd
import GinibreProducts.Ribbon.CycleCutPacketEquiv
import GinibreProducts.Ribbon.CycleRootedPacketCounting

/-!
# The original one-face and two-face zero-defect coefficients

Every actual lower cut is identified with its rooted packet at the same
extracted lower count. Counting those packets supplies the geometric fibre
identities needed by the finite cut-sum theorem. Neither periodic words
nor distinct original cut occurrences are quotiented out.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace GinibreProducts.ActualCycleCounts
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open Ribbon Ribbon.TraceCycleFiniteCuts Ribbon.CycleRootedPacketCounting

local instance oneCutsFintype {K n : ℕ} (hK : 0 < K) (hn : 0 < n)
    (A : OneMatching (K := K) (n := n)) : Fintype (OneCuts hK hn A) :=
  Fintype.ofFinite _

local instance falseCutsFintype {K : ℕ} {n : Fin 2 → ℕ}
    (hK : 0 < K) (hn : ∀ j, 0 < n j) (A : TraceTwoFaceFalseMatching K n) :
    Fintype (FalseCuts hK hn A) := Fintype.ofFinite _

/-- Count the uncut matchings by first fixing their turn number. Within each
fibre, the cut choices have the same cardinality. -/
private theorem card_eq_cut_sum {U : Type*} [Fintype U] (Cuts : U → Type*)
    [∀ u, Fintype (Cuts u)] (turns : U → ℕ) (R : ℕ) (degree : ℕ → ℕ) (w : ℕ → ℚ)
    (hpos : ∀ u, 0 < turns u) (hdegree : ∀ r, 0 < r → 0 < degree r)
    (hcuts : ∀ u, Nat.card (Cuts u) = degree (turns u))
    (hfibres : ∀ r, 0 < r → (Nat.card {p : Sigma Cuts // turns p.1 = r} : ℚ) = w r)
    (hzero : ∀ r, R < r → w r = 0) :
    (Nat.card U : ℚ) = ∑ r ∈ Finset.Icc 1 R, w r / (degree r : ℚ) := by
  classical
  have hle (u : U) : turns u ≤ R := by
    by_contra h
    have hc : 0 < Nat.card (Cuts u) := (hcuts u).symm ▸ hdegree _ (hpos u)
    obtain ⟨c⟩ := (Nat.card_pos_iff.mp hc).1
    letI : Nonempty {p : Sigma Cuts // turns p.1 = turns u} := ⟨⟨⟨u, c⟩, rfl⟩⟩
    have hp : 0 < (Nat.card {p : Sigma Cuts // turns p.1 = turns u} : ℚ) :=
      Nat.cast_pos.mpr Nat.card_pos
    rw [hfibres _ (hpos u), hzero _ (lt_of_not_ge h)] at hp
    exact (lt_irrefl 0) hp
  have hsplit : Nat.card U = ∑ r ∈ Finset.Icc 1 R, Nat.card {u : U // turns u = r} := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.Icc 1 R) (f := turns)
        (fun u _ => Finset.mem_Icc.mpr ⟨hpos u, hle u⟩))
  rw [hsplit, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrpos : 0 < r := (Finset.mem_Icc.mp hr).1
  have hc : Nat.card {p : Sigma Cuts // turns p.1 = r} =
      Nat.card {u : U // turns u = r} * degree r := by
    rw [Nat.card_congr (Equiv.subtypeSigmaEquiv Cuts (fun u => turns u = r)), Nat.card_sigma]
    simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using
      (Finset.sum_const_nat (s := Finset.univ) fun (u : {u : U // turns u = r}) _ =>
        (hcuts u.1).trans (congrArg degree u.property))
  have hcast : (Nat.card {p : Sigma Cuts // turns p.1 = r} : ℚ) =
      (Nat.card {u : U // turns u = r} : ℚ) * (degree r : ℚ) := by exact_mod_cast hc
  rw [← hfibres r hrpos, hcast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (hdegree r hrpos).ne')]

theorem oneFaceCycleCount (K n : ℕ) (hK : 0 < K) (hn : 0 < n) :
    (connectedGraphDefectCount K (fun _ : Fin 1 => n) (0 : ℤ) : ℚ) =
      oneFaceCycleCoefficient K n := by
  letI : NeZero K := ⟨hK.ne'⟩
  let w (r : ℕ) := (n : ℚ) * PowerSeries.coeff n (Matrix.trace (cycleDiagonalOperator K ^ r))
  have hfibres (r : ℕ) (hr : 0 < r) : (Nat.card (OneCutFibre hK hn r) : ℚ) = w r := by
    have hcard : Nat.card (OneCutFibre hK hn r) =
        Nat.card (RootedPacketAtLowerCount K true r (fun _ : Fin 1 => n)) :=
      Nat.card_congr (CycleCutPacketEquiv.oneCutFibrePacketEquiv (K := K) (fun _ => hn) r)
    rw [hcard]
    exact natCard_oneRootedPacket (K := K) hr n
  have hcount := card_eq_cut_sum (OneCuts hK hn) (oneTurns hK hn) n (fun r => 2 * r) w
    (oneTurns_pos hK hn) (fun r hr => by omega) (card_oneCuts hK hn) hfibres
    (fun r hr => by simp only [w, coeff_trace_matrix_pow_eq_zero_of_lt _
      (cycleDiagonalOperator_outerConstant_zero K) r n hr, mul_zero])
  calc
    (connectedGraphDefectCount K (fun _ : Fin 1 => n) (0 : ℤ) : ℚ) =
        (Nat.card (OneMatching (K := K) (n := n)) : ℚ) := by
      exact_mod_cast (TraceCycleFiniteCuts.card_matching K (fun _ : Fin 1 => n)).symm
    _ = oneFaceCycleFromTrace (cycleDiagonalOperator K) n := by
      rw [hcount, oneFaceCycleFromTrace_eq_cut_sum]
      simp only [w, Nat.cast_mul, Nat.cast_ofNat, oneFaceCutWeight]
    _ = oneFaceCycleCoefficient K n := oneFaceCycleFromTrace_cycleDiagonalOperator K n hn

theorem twoFaceCycleCount (K : ℕ) (n : Fin 2 → ℕ)
    (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    (connectedGraphDefectCount K n (0 : ℤ) : ℚ) = twoFaceCycleCoefficient K (n 0) (n 1) := by
  letI : NeZero K := ⟨hK.ne'⟩
  let w (r : ℕ) := (n 0 : ℚ) * (n 1 : ℚ) * PowerSeries.coeff (n 1)
    (PowerSeries.coeff (n 0) (Matrix.trace (cycleBivariateOperator K ^ r)))
  have hfibres (r : ℕ) (hr : 0 < r) : (Nat.card (FalseCutFibre hK hn r) : ℚ) = w r := by
    have hcard : Nat.card (FalseCutFibre hK hn r) =
        Nat.card (RootedPacketAtLowerCount K false r n) :=
      Nat.card_congr (CycleCutPacketEquiv.twoFalseCutFibrePacketEquiv (K := K) hn r)
    rw [hcard]
    simpa only [w, bivariateCoeff] using natCard_twoRootedPacket_function (K := K) hr n
  have hcount := card_eq_cut_sum (FalseCuts hK hn) (falseTurns hK hn) (n 0) id w
    (falseTurns_pos hK hn) (fun _ h => h) (card_falseCuts hK hn) hfibres
    (fun r hr => by simp only [w, coeff_trace_matrix_pow_eq_zero_of_lt _
      (cycleBivariateOperator_outerConstant_zero K) r (n 0) hr, map_zero, mul_zero])
  calc
    (connectedGraphDefectCount K n (0 : ℤ) : ℚ) =
        2 * (Nat.card (TraceTwoFaceFalseMatching K n) : ℚ) := by
      exact_mod_cast count_twoFaces_eq_twice_false K n
    _ = twoFaceCycleFromTrace (cycleBivariateOperator K) (n 0) (n 1) := by
      rw [hcount, Finset.mul_sum, twoFaceCycleFromTrace_eq_cut_sum]
      apply Finset.sum_congr rfl
      intro r _
      simp only [w, id_eq, twoFaceCutWeight]
      ring
    _ = twoFaceCycleCoefficient K (n 0) (n 1) :=
      twoFaceCycleFromTrace_cycleBivariateOperator K (n 0) (n 1) (hn 0) (hn 1)

end
end GinibreProducts.ActualCycleCounts
