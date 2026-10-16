import GinibreProducts.Estimates.GraphLatticeBoundary
import GinibreProducts.Estimates.BoundaryRescaling

/-!
# Rescaling the actual graph lattice boundary

The integer boundary estimate retains every original side occurrence.  Its
face exponents sum to `E / 2 - 1 / 4`; the edge normalization therefore leaves
exactly the fourth root of the rescaled boundary width.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Estimates
noncomputable section
attribute [local instance] Classical.propDecidable

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

omit [DecidableEq Edge] in
/-- The real boundary cutoff is exactly its integer floor, including equality
at the cutoff and zero side counts. -/
theorem normalizedGraphBoundarySideSum_eq_floor (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η)
    (n : Face → ℕ) :
    normalizedGraphBoundarySideSum d S a η n =
      a ^ (-(Fintype.card Edge : ℝ) / 2) *
        integerGraphBoundarySideSum d S (Nat.floor (2 * η * a)) n := by
  unfold normalizedGraphBoundarySideSum integerGraphBoundarySideSum
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  have hcut : (∃ σ : FaceSide d, (m.val σ : ℝ) / a ≤ 2 * η) ↔
      ∃ σ : FaceSide d, m.val σ ≤ Nat.floor (2 * η * a) := by
    apply exists_congr
    intro σ
    rw [div_le_iff₀ ha, Nat.le_floor_iff (by positivity : 0 ≤ 2 * η * a)]
  by_cases hm : ∃ σ : FaceSide d, (m.val σ : ℝ) / a ≤ 2 * η
  · simp only [if_pos hm, if_pos (hcut.mp hm)]
  · have hm' : ¬ ∃ σ : FaceSide d, m.val σ ≤ Nat.floor (2 * η * a) :=
      fun h => hm (hcut.mpr h)
    simp only [if_neg hm, if_neg hm']

omit [DecidableEq Edge] in
/-- Fixing the small side removes one quarter from the total face exponent.
The identity uses all `d f + 1` side occurrences, including marked sides. -/
theorem boundary_face_exponent (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (f : Face) :
    (d f : ℝ) / 4 +
        ∑ g ∈ (Finset.univ : Finset Face).erase f, ((d g : ℝ) + 1) / 4 =
      (Fintype.card Edge : ℝ) / 2 - 1 / 4 := by
  have hc := Fintype.card_congr S.sides
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma,
    Fintype.card_option, Fintype.card_fin] at hc
  have hcR : (Fintype.card Edge : ℝ) * 2 =
      ∑ g : Face, ((d g : ℝ) + 1) := by
    exact_mod_cast hc
  have he : (∑ g ∈ (Finset.univ : Finset Face).erase f, ((d g : ℝ) + 1)) +
      ((d f : ℝ) + 1) = ∑ g : Face, ((d g : ℝ) + 1) :=
    Finset.sum_erase_add _ _ (Finset.mem_univ f)
  rw [← Finset.sum_div]
  linarith

omit [DecidableEq Edge] in

/-- Uniform upper perimeter bounds control each face term after the exact
edge normalization.  No lower bound on an individual side is used. -/
theorem normalized_boundary_face_term_le (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) {M a : ℝ} (hM : 0 < M) (ha : 0 < a)
    (n : Face → ℕ) (hn : ∀ g, (n g : ℝ) + 1 ≤ (M + 1) * a) (f : Face) :
    a ^ (-(Fintype.card Edge : ℝ) / 2) *
        (((n f : ℝ) + 1) ^ ((d f : ℝ) / 4) *
          ∏ g ∈ (Finset.univ : Finset Face).erase f,
            ((n g : ℝ) + 1) ^ (((d g : ℝ) + 1) / 4)) ≤
      (M + 1) ^ ((Fintype.card Edge : ℝ) / 2 - 1 / 4) *
        a ^ (-1 / 4 : ℝ) := by
  have hM1 : 0 < M + 1 := by linarith
  have hbase : 0 < (M + 1) * a := mul_pos hM1 ha
  have hsingle : ((n f : ℝ) + 1) ^ ((d f : ℝ) / 4) ≤
      ((M + 1) * a) ^ ((d f : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) (hn f) (by positivity)
  have hprod :
      (∏ g ∈ (Finset.univ : Finset Face).erase f,
        ((n g : ℝ) + 1) ^ (((d g : ℝ) + 1) / 4)) ≤
      ∏ g ∈ (Finset.univ : Finset Face).erase f,
        ((M + 1) * a) ^ (((d g : ℝ) + 1) / 4) := by
    apply Finset.prod_le_prod
    · intro g _
      positivity
    · intro g _
      exact Real.rpow_le_rpow (by positivity) (hn g) (by positivity)
  have hpower :
      (((n f : ℝ) + 1) ^ ((d f : ℝ) / 4) *
        ∏ g ∈ (Finset.univ : Finset Face).erase f,
          ((n g : ℝ) + 1) ^ (((d g : ℝ) + 1) / 4)) ≤
      ((M + 1) * a) ^ ((Fintype.card Edge : ℝ) / 2 - 1 / 4) := by
    calc
      _ ≤ ((M + 1) * a) ^ ((d f : ℝ) / 4) *
          ∏ g ∈ (Finset.univ : Finset Face).erase f,
            ((M + 1) * a) ^ (((d g : ℝ) + 1) / 4) :=
        mul_le_mul hsingle hprod (by positivity) (by positivity)
      _ = _ := by
        rw [← Real.rpow_sum_of_pos hbase, ← Real.rpow_add hbase,
          boundary_face_exponent d S f]
  calc
    _ ≤ a ^ (-(Fintype.card Edge : ℝ) / 2) *
        ((M + 1) * a) ^ ((Fintype.card Edge : ℝ) / 2 - 1 / 4) :=
      mul_le_mul_of_nonneg_left hpower (Real.rpow_nonneg ha.le _)
    _ = (M + 1) ^ ((Fintype.card Edge : ℝ) / 2 - 1 / 4) *
        (a ^ (-(Fintype.card Edge : ℝ) / 2) *
          a ^ ((Fintype.card Edge : ℝ) / 2 - 1 / 4)) := by
      rw [Real.mul_rpow hM1.le ha.le]
      ring
    _ = _ := by
      rw [← Real.rpow_add ha]
      rw [show -(Fintype.card Edge : ℝ) / 2 +
        ((Fintype.card Edge : ℝ) / 2 - 1 / 4) = (-1 / 4 : ℝ) by ring]

/-- The actual normalized singular graph boundary has a uniform fourth-root
bound on a compact positive perimeter range. -/
theorem normalizedGraphBoundarySideSum_compact_bound (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (ε M : ℝ) (_hε : 0 < ε) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a η : ℝ) (n : Face → ℕ),
      1 ≤ a → 0 ≤ η → η ≤ ε / 4 →
      (∀ f, ε ≤ (n f : ℝ) / a ∧ (n f : ℝ) / a ≤ M) →
      normalizedGraphBoundarySideSum d S a η n ≤
        C * (η + 1 / a) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, hBound⟩ := integerGraphBoundarySideSum_bound d S
  let L : ℝ := (M + 1) ^ ((Fintype.card Edge : ℝ) / 2 - 1 / 4)
  let N : ℝ := (Fintype.card (FaceSide d) : ℝ) + 1
  refine ⟨C * L * N * (2 : ℝ) ^ (1 / 4 : ℝ), by dsimp [L, N]; positivity, ?_⟩
  intro a η n ha hη hηε hn
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hCut : ∀ f, 2 * Nat.floor (2 * η * a) ≤ n f := fun f =>
    boundary_floor_half_perimeter ha0 hη hηε (hn f).1
  have hPer : ∀ f, (n f : ℝ) + 1 ≤ (M + 1) * a := by
    intro f
    have h := (div_le_iff₀ ha0).mp (hn f).2
    nlinarith
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hTerm (σ : FaceSide d) :
      (a ^ (-(Fintype.card Edge : ℝ) / 2) *
          (((n σ.1 : ℝ) + 1) ^ ((d σ.1 : ℝ) / 4) *
            ∏ f ∈ (Finset.univ : Finset Face).erase σ.1,
              ((n f : ℝ) + 1) ^ (((d f : ℝ) + 1) / 4))) *
        ((Nat.floor (2 * η * a) : ℝ) + 1) ^ (1 / 4 : ℝ) ≤
      L * ((2 : ℝ) ^ (1 / 4 : ℝ) * (η + 1 / a) ^ (1 / 4 : ℝ)) := by
    calc
      _ ≤ (L * a ^ (-1 / 4 : ℝ)) *
          ((Nat.floor (2 * η * a) : ℝ) + 1) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (normalized_boundary_face_term_le d S hM ha0 n hPer σ.1) (by positivity)
      _ = L * (a ^ (-1 / 4 : ℝ) *
          ((Nat.floor (2 * η * a) : ℝ) + 1) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (boundary_floor_quarter_rescaling ha0 hη) hL
  calc
    _ = a ^ (-(Fintype.card Edge : ℝ) / 2) *
        integerGraphBoundarySideSum d S (Nat.floor (2 * η * a)) n :=
      normalizedGraphBoundarySideSum_eq_floor d S ha0 hη n
    _ ≤ a ^ (-(Fintype.card Edge : ℝ) / 2) *
        (C * ((Nat.floor (2 * η * a) : ℝ) + 1) ^ (1 / 4 : ℝ) *
          ∑ σ : FaceSide d,
            (((n σ.1 : ℝ) + 1) ^ ((d σ.1 : ℝ) / 4) *
              ∏ f ∈ (Finset.univ : Finset Face).erase σ.1,
                ((n f : ℝ) + 1) ^ (((d f : ℝ) + 1) / 4))) :=
      mul_le_mul_of_nonneg_left (hBound n (Nat.floor (2 * η * a)) hCut)
        (Real.rpow_nonneg ha0.le _)
    _ = C * ∑ σ : FaceSide d,
        (a ^ (-(Fintype.card Edge : ℝ) / 2) *
            (((n σ.1 : ℝ) + 1) ^ ((d σ.1 : ℝ) / 4) *
              ∏ f ∈ (Finset.univ : Finset Face).erase σ.1,
                ((n f : ℝ) + 1) ^ (((d f : ℝ) + 1) / 4))) *
          ((Nat.floor (2 * η * a) : ℝ) + 1) ^ (1 / 4 : ℝ) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      ring
    _ ≤ C * ∑ _σ : FaceSide d,
        L * ((2 : ℝ) ^ (1 / 4 : ℝ) * (η + 1 / a) ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => hTerm σ)) hC.le
    _ = C * ((Fintype.card (FaceSide d) : ℝ) *
        (L * ((2 : ℝ) ^ (1 / 4 : ℝ) * (η + 1 / a) ^ (1 / 4 : ℝ)))) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ C * (N * (L * ((2 : ℝ) ^ (1 / 4 : ℝ) *
        (η + 1 / a) ^ (1 / 4 : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply mul_le_mul_of_nonneg_right
      · dsimp [N]
        linarith
      · positivity
    _ = (C * L * N * (2 : ℝ) ^ (1 / 4 : ℝ)) *
        (η + 1 / a) ^ (1 / 4 : ℝ) := by ring

end
end GinibreProducts.Estimates
