import GinibreProducts.Series.CycleCutCounting
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Grouping actual finite cut occurrences by their number of lower turns

The proof counts cuts on each marked object, then groups those same
occurrences by their turn number. It uses no quotient by rotations.
Geometric identifications with the original matching fibres remain explicit
inputs of the coefficient-level corollaries.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.CycleCutFibreSums
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev CutFibre {U : Type*} (Cuts : U → Type*) (turns : U → ℕ) (r : ℕ) :=
  {p : Sigma Cuts // turns p.1 = r}

variable {U : Type*} [Fintype U] (Cuts : U → Type*) [∀ u, Fintype (Cuts u)]
  (turns : U → ℕ)

theorem card_eq_sum_cutFibres (R : ℕ) (degree : ℕ → ℕ)
    (hrange : ∀ u, turns u ∈ Finset.Icc 1 R)
    (hdegree : ∀ u, 0 < degree (turns u))
    (hcuts : ∀ u, Nat.card (Cuts u) = degree (turns u)) :
    (Nat.card U : ℚ) = ∑ r ∈ Finset.Icc 1 R,
      (Nat.card (CutFibre Cuts turns r) : ℚ) / (degree r : ℚ) := by
  classical
  have hcancel := sum_markedCuts_div_card Cuts (fun u => degree (turns u)) hdegree
    (fun u => by simpa only [Nat.card_eq_fintype_card] using hcuts u) (fun _ => 1)
  have hsplit := Finset.sum_fiberwise_of_maps_to'
    (s := (Finset.univ : Finset (Sigma Cuts))) (t := Finset.Icc 1 R)
    (g := fun p : Sigma Cuts => turns p.1)
    (fun p _ => hrange p.1) (fun r => (1 : ℚ) / (degree r : ℚ))
  have hinner (r : ℕ) :
      (∑ _p ∈ (Finset.univ : Finset (Sigma Cuts)).filter (fun p => turns p.1 = r),
        (1 : ℚ) / (degree r : ℚ)) =
          (Nat.card (CutFibre Cuts turns r) : ℚ) / (degree r : ℚ) := by
    rw [Nat.card_eq_fintype_card]
    change _ = (Fintype.card {p : Sigma Cuts // turns p.1 = r} : ℚ) / _
    rw [Fintype.card_subtype]
    simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul]
  symm
  calc
    (∑ r ∈ Finset.Icc 1 R,
      (Nat.card (CutFibre Cuts turns r) : ℚ) / (degree r : ℚ)) =
        ∑ r ∈ Finset.Icc 1 R,
          ∑ _p ∈ (Finset.univ : Finset (Sigma Cuts)).filter (fun p => turns p.1 = r),
            (1 : ℚ) / (degree r : ℚ) := by
      apply Finset.sum_congr rfl
      intro r _
      exact (hinner r).symm
    _ = ∑ p : Sigma Cuts, (1 : ℚ) / (degree (turns p.1) : ℚ) := hsplit
    _ = ∑ u : U, ∑ _c : Cuts u, (1 : ℚ) / (degree (turns u) : ℚ) :=
      Fintype.sum_sigma _
    _ = (Nat.card U : ℚ) := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Nat.card_eq_fintype_card] using hcancel

/-- An absent cut fibre bounds every object's turn number, because every
object has a genuine nonempty set of cuts. -/
theorem turns_le_of_cutFibres_zero (R : ℕ)
    (hcuts : ∀ u, 0 < Nat.card (Cuts u))
    (hzero : ∀ r, R < r → Nat.card (CutFibre Cuts turns r) = 0) :
    ∀ u, turns u ≤ R := by
  classical
  intro u
  by_contra h
  have hu : 0 < Fintype.card (Cuts u) := by
    simpa only [Nat.card_eq_fintype_card] using hcuts u
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp hu
  letI : Nonempty (CutFibre Cuts turns (turns u)) := ⟨⟨⟨u, c⟩, rfl⟩⟩
  have hp : 0 < Fintype.card (CutFibre Cuts turns (turns u)) := Fintype.card_pos
  have hz := hzero (turns u) (by omega)
  rw [Nat.card_eq_fintype_card] at hz
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Once actual cut fibres are counted, the factor `1/(2r)` is forced. -/
theorem oneFace_card_eq_trace_of_cutFibres
    (A : Matrix ι ι (PowerSeries ℚ)) (n : ℕ)
    (hpos : ∀ u, 0 < turns u) (hle : ∀ u, turns u ≤ n)
    (hcuts : ∀ u, Nat.card (Cuts u) = 2 * turns u)
    (hfibres : ∀ r ∈ Finset.Icc 1 n,
      (Nat.card (CutFibre Cuts turns r) : ℚ) =
        (n : ℚ) * PowerSeries.coeff n (Matrix.trace (A ^ r))) :
    (Nat.card U : ℚ) = oneFaceCycleFromTrace A n := by
  rw [oneFaceCycleFromTrace_eq_cut_sum]
  calc
    (Nat.card U : ℚ) = ∑ r ∈ Finset.Icc 1 n,
      (Nat.card (CutFibre Cuts turns r) : ℚ) / ((2 * r : ℕ) : ℚ) :=
      card_eq_sum_cutFibres Cuts turns n (fun r => 2 * r)
        (fun u => Finset.mem_Icc.mpr ⟨hpos u, hle u⟩)
        (fun u => by have := hpos u; omega) hcuts
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hfibres r hr]
      simp only [Nat.cast_mul, Nat.cast_ofNat, oneFaceCutWeight]

/-- The false-role annular fibre has `r` cuts. Actual Boolean reflection
then doubles its cardinality, giving the literal `2/r` coefficient. -/
theorem twoFace_twice_card_eq_trace_of_cutFibres
    (A : Matrix ι ι IteratedCycleSeries) (n₁ n₂ : ℕ)
    (hpos : ∀ u, 0 < turns u) (hle : ∀ u, turns u ≤ n₁)
    (hcuts : ∀ u, Nat.card (Cuts u) = turns u)
    (hfibres : ∀ r ∈ Finset.Icc 1 n₁,
      (Nat.card (CutFibre Cuts turns r) : ℚ) =
        (n₁ : ℚ) * (n₂ : ℚ) * PowerSeries.coeff n₂
          (PowerSeries.coeff n₁ (Matrix.trace (A ^ r)))) :
    2 * (Nat.card U : ℚ) = twoFaceCycleFromTrace A n₁ n₂ := by
  have hcard := card_eq_sum_cutFibres Cuts turns n₁ id
    (fun u => Finset.mem_Icc.mpr ⟨hpos u, hle u⟩) hpos hcuts
  rw [hcard, Finset.mul_sum, twoFaceCycleFromTrace_eq_cut_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [hfibres r hr]
  unfold twoFaceCutWeight
  change 2 * ((n₁ : ℚ) * (n₂ : ℚ) * _ / (r : ℚ)) = _
  ring

end
end GinibreProducts.CycleCutFibreSums
