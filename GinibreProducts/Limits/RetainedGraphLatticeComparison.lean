import GinibreProducts.Limits.MarkedCornerLatticeBound
import GinibreProducts.Limits.RetainedGraphCoordinates
import GinibreProducts.Limits.RetainedGraphRiemann

/-! The graph integral and face convolution use the same side and corner arrays. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits.RetainedGraphIntegral
noncomputable section

open Ribbon ActualMapClass Estimates

/-! The edge envelope is independent of the order of its two sides. -/

theorem markedCornerEdgeWeight_sideOrder {Face Edge : Type*} [DecidableEq Edge]
    {d n : Face → ℕ} (S T : Edge × Bool ≃ FreeSide d)
    (hT : ∀ p, (S.symm (T p)).1 = p.1)
    (J : Finset Edge) (m : LiteralSideCounts d n) (e : Edge) :
    markedCornerEdgeWeight T J m e = markedCornerEdgeWeight S J m e := by
  let b := fun i => (S.symm (T (e, i))).2
  have hside (i : Bool) : T (e, i) = S (e, b i) := by
    calc
      _ = S (S.symm (T (e, i))) := (S.apply_symm_apply _).symm
      _ = _ := by
        apply congrArg S
        exact Prod.ext (hT (e, i)) (show (S.symm (T (e, i))).2 = b i from rfl)
  have hne : b false ≠ b true := by
    intro he
    have hp := T.injective ((hside false).trans (by rw [he, ← hside true]))
    exact Bool.false_ne_true (congrArg (fun p : Edge × Bool => p.2) hp)
  unfold markedCornerEdgeWeight
  rw [hside false, hside true]
  cases h0 : b false <;> cases h1 : b true
  · exact (hne (h0.trans h1.symm)).elim
  · rfl
  · simp only [mul_comm, add_comm]
  · exact (hne (h0.trans h1.symm)).elim

variable {E s V : ℕ} (A : RetainedMarkedMap E s V)

local instance comparisonEdgeFintype : Fintype A.map.Edge := Fintype.ofFinite _
local instance comparisonEdgeDecidableEq : DecidableEq A.map.Edge := Classical.decEq _

theorem markedGraphWeight_eq_lattice (n : Fin s → ℕ) (m : AdmissibleCounts A n) :
    markedGraphWeight A n m =
      markedCornerGraphTerm (sideDimensions A) (retainedIncidence A) ∅ n
        (literalCoordinates A n m) := by
  classical
  unfold markedGraphWeight markedCornerGraphTerm
  congr 1
  · simp only [markedCornerLatticeWeight, literalCoordinates_corner]
  · apply Finset.prod_congr rfl
    intro e _
    simp only [markedCornerEdgeWeight, Finset.notMem_empty, if_false,
      markedCornerFreeCount, literalCoordinates_side,
      countOnEdge_eq_sum_coordinates, sideWeight]

theorem markedGraphSum_eq_lattice (n : Fin s → ℕ) :
    markedGraphSum A n =
      markedCornerGraphSum (sideDimensions A) (retainedIncidence A) ∅ n := by
  unfold markedGraphSum markedCornerGraphSum
  simp_rw [markedGraphWeight_eq_lattice A n]
  exact (literalCoordinates A n).sum_comp _

theorem onBoundary_iff_literal (n : Fin s → ℕ) (B : ℕ) (m : AdmissibleCounts A n) :
    onBoundary A n B m ↔ ∃ σ : FaceSide (sideDimensions A),
      (literalCoordinates A n m).val σ ≤ B := by
  constructor
  · rintro (⟨σ, hσ⟩ | ⟨r, hr⟩)
    · refine ⟨⟨(sideCoordinates A σ).1, some (sideCoordinates A σ).2⟩, ?_⟩
      rw [literalCoordinates_side A n m (sideCoordinates A σ), Equiv.symm_apply_apply]
      exact hσ
    · exact ⟨⟨r, none⟩, by simpa only [literalCoordinates_corner] using hr⟩
  · rintro ⟨⟨r, i⟩, hi⟩
    cases i with
    | none =>
      exact Or.inr ⟨r, by simpa only [literalCoordinates_corner] using hi⟩
    | some i =>
      refine Or.inl ⟨(sideCoordinates A).symm ⟨r, i⟩, ?_⟩
      rw [← literalCoordinates_side A n m (⟨r, i⟩ : FreeSide (sideDimensions A))]
      exact hi

set_option maxHeartbeats 1000000 in
theorem normalizedBoundarySum_eq_lattice (a : ℝ) (n : Fin s → ℕ) (B : ℕ) :
    normalizedBoundarySum A a n B = a ^ (-((E : ℝ) - s) / 2) *
      markedCornerBoundarySum (sideDimensions A) (retainedIncidence A) n B := by
  classical
  unfold normalizedBoundarySum markedCornerBoundarySum
  apply congrArg (fun z : ℝ => a ^ (-((E : ℝ) - s) / 2) * z)
  let f := fun m : LiteralSideCounts (sideDimensions A) n =>
    if ∃ σ : FaceSide (sideDimensions A), m.val σ ≤ B then
      markedCornerGraphTerm (sideDimensions A) (retainedIncidence A) ∅ n m else 0
  change _ = ∑ m : LiteralSideCounts (sideDimensions A) n, f m
  rw [← (literalCoordinates A n).sum_comp f]
  apply Finset.sum_congr rfl
  intro m _
  dsimp only [f]
  rw [markedGraphWeight_eq_lattice A n, if_congr (onBoundary_iff_literal A n B m) rfl rfl]

/-- The sharp compact boundary bound in the actual diagram coordinates. -/
theorem normalizedBoundarySum_compact_bound {ε M : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a η : ℝ} (n : Fin s → ℕ), 1 ≤ a → 0 ≤ η → 2 * η ≤ ε →
      (∀ f, ε ≤ (n f : ℝ) / a) → (∀ f, (n f : ℝ) / a ≤ M) →
      normalizedBoundarySum A a n ⌊(η * a)⌋₊ ≤ C * (η + a⁻¹) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, hb⟩ :=
    markedCornerBoundarySum_compact_bound (sideDimensions A) (retainedIncidence A) (M := M) hε
  refine ⟨C, hC, fun n ha hη hηε hlo hhi => ?_⟩
  rw [normalizedBoundarySum_eq_lattice]
  simpa only [edge_card A, Fintype.card_fin, neg_div] using hb n ha hη hηε hlo hhi

end
end GinibreProducts.Limits.RetainedGraphIntegral
