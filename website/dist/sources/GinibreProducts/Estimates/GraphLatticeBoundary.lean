import GinibreProducts.Limits.FaceConvolution
import GinibreProducts.Limits.RestrictedGraphConvolution
import GinibreProducts.Estimates.FixedSingularFace
import GinibreProducts.Estimates.SideSumDefinition

/-!
# The actual singular lattice boundary

The boundary is the union of the events that one of the original side counts
is at most `2ηa`.  The normalization and the edge kernel are those of
`normalizedGraphSideSum`.  All one-side faces are retained in the definition.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Estimates
noncomputable section
attribute [local instance] Classical.propDecidable

open Limits

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

/-- The actual normalized graph-side sum restricted to its singular boundary. -/
def normalizedGraphBoundarySideSum (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (a η : ℝ) (n : Face → ℕ) : ℝ :=
  a ^ (-(Fintype.card Edge : ℝ) / 2) *
    ∑ m : LiteralSideCounts d n,
      if (∃ σ : FaceSide d, (m.val σ : ℝ) / a ≤ 2 * η) then
        (∏ f, (m.val ⟨f, none⟩ : ℝ)) *
          ∏ e, graphEdgeWeight
            (m.val (S.sides (e, false)) + m.val (S.sides (e, true)))
      else 0

/-- The same literal boundary with an integer cutoff before rescaling. -/
def integerGraphBoundarySideSum (d : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (b : ℕ) (n : Face → ℕ) : ℝ :=
  ∑ m : LiteralSideCounts d n,
    if (∃ σ : FaceSide d, m.val σ ≤ b) then
      (∏ f, (m.val ⟨f, none⟩ : ℝ)) *
        ∏ e, graphEdgeWeight
          (m.val (S.sides (e, false)) + m.val (S.sides (e, true)))
    else 0

/-- For one fixed face, the marked unrestricted convolution has its precise
quarter-power growth, including a face with only its marked side. -/
theorem marked_singleFace_singular_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (n : ℝ) * singleFaceKernelSum d n (fun _ => singularSideWeight) ≤
        C * ((n : ℝ) + 1) ^ (((d : ℝ) + 1) / 4) := by
  obtain ⟨C, hC, hBound⟩ := singularFaceConvolution_fixed_bound (d + 1) (Nat.succ_pos d)
  refine ⟨C, hC, fun n => ?_⟩
  rw [singleFaceKernelSum_constant]
  change (n : ℝ) * singularFaceConvolution (d + 1) n ≤ _
  have hBase : 0 < (n : ℝ) + 1 := by positivity
  have hWeight : 0 ≤ fractionalWeight (((d : ℝ) + 1) / 4 - 1) n :=
    (fractionalWeight_pos _ _).le
  have hId : ((n : ℝ) + 1) * fractionalWeight (((d : ℝ) + 1) / 4 - 1) n =
      ((n : ℝ) + 1) ^ (((d : ℝ) + 1) / 4) := by
    unfold fractionalWeight
    rw [Real.rpow_sub_one hBase.ne']
    field_simp [hBase.ne']
  calc
    _ ≤ (n : ℝ) * (C * fractionalWeight (((d : ℝ) + 1) / 4 - 1) n) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      simpa only [Nat.cast_add, Nat.cast_one] using hBound n
    _ = C * ((n : ℝ) * fractionalWeight (((d : ℝ) + 1) / 4 - 1) n) := by ring
    _ ≤ C * (((n : ℝ) + 1) * fractionalWeight (((d : ℝ) + 1) / 4 - 1) n) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) hWeight) hC.le
    _ = _ := by rw [hId]

/-- If at most half the face perimeter is removed, the marked remaining
convolution costs at most a factor two.  This avoids any sign split in the
remaining quarter-power exponent. -/
theorem marked_remaining_fractionalWeight_le (d n q : ℕ) (hqn : 2 * q ≤ n) :
    (n : ℝ) * fractionalWeight ((d : ℝ) / 4 - 1) (n - q) ≤
      2 * ((n : ℝ) + 1) ^ ((d : ℝ) / 4) := by
  have hq : q ≤ n := by omega
  have hBase : 0 < ((n - q : ℕ) : ℝ) + 1 := by positivity
  have hCast : ((n - q : ℕ) : ℝ) = (n : ℝ) - (q : ℝ) := Nat.cast_sub hq
  have hqReal : 2 * (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hqn
  have hRatio : (n : ℝ) / (((n - q : ℕ) : ℝ) + 1) ≤ 2 := by
    apply (div_le_iff₀ hBase).mpr
    rw [hCast]
    linarith
  have hPower : ((((n - q : ℕ) : ℝ) + 1) ^ ((d : ℝ) / 4)) ≤
      ((n : ℝ) + 1) ^ ((d : ℝ) / 4) := by
    apply Real.rpow_le_rpow hBase.le
    · rw [hCast]
      linarith [Nat.cast_nonneg (α := ℝ) q]
    · positivity
  unfold fractionalWeight
  rw [Real.rpow_sub_one hBase.ne']
  calc
    _ = ((n : ℝ) / (((n - q : ℕ) : ℝ) + 1)) *
        ((((n - q : ℕ) : ℝ) + 1) ^ ((d : ℝ) / 4)) := by ring
    _ ≤ _ := mul_le_mul hRatio hPower (Real.rpow_nonneg hBase.le _) (by norm_num)

/-- The actual restricted face sum has a fourth-root gain at any specified
side. Its constant depends only on the fixed number of remaining sides. -/
theorem marked_restricted_singleFace_singular_bound (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n b : ℕ) (i : Option (Fin d)), 2 * b ≤ n →
      (n : ℝ) * restrictedSingleFaceSum d n i b singularSideWeight ≤
        C * ((n : ℝ) + 1) ^ ((d : ℝ) / 4) *
          ((b : ℝ) + 1) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, hBound⟩ := singularFaceConvolution_fixed_bound d hd
  refine ⟨8 * C, by positivity, ?_⟩
  intro n b i hbn
  have hTerm (q : ℕ) (hq : q ∈ Finset.range (min b n + 1)) :
      (n : ℝ) * singularFaceConvolution d (n - q) ≤
        2 * C * ((n : ℝ) + 1) ^ ((d : ℝ) / 4) := by
    have hqb : q ≤ b := by have := Finset.mem_range.mp hq; omega
    have hqn : 2 * q ≤ n := by omega
    calc
      _ ≤ (n : ℝ) * (C * fractionalWeight ((d : ℝ) / 4 - 1) (n - q)) :=
        mul_le_mul_of_nonneg_left (hBound _) (Nat.cast_nonneg n)
      _ = C * ((n : ℝ) * fractionalWeight ((d : ℝ) / 4 - 1) (n - q)) := by ring
      _ ≤ C * (2 * ((n : ℝ) + 1) ^ ((d : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (marked_remaining_fractionalWeight_le d n q hqn) hC.le
      _ = _ := by ring
  have hPartial : (∑ q ∈ Finset.range (min b n + 1), singularSideWeight q) ≤
      4 * ((b : ℝ) + 1) ^ (1 / 4 : ℝ) := by
    apply (sum_singularSideWeight_le (min b n)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow (by positivity)
    · exact_mod_cast Nat.add_le_add_right (min_le_left b n) 1
    · norm_num
  rw [restrictedSingularFaceSum_eq_slice, Finset.mul_sum]
  calc
    _ ≤ ∑ q ∈ Finset.range (min b n + 1),
        (2 * C * ((n : ℝ) + 1) ^ ((d : ℝ) / 4)) * singularSideWeight q := by
      apply Finset.sum_le_sum
      intro q hq
      have h := mul_le_mul_of_nonneg_right (hTerm q hq) (singularSideWeight_pos q).le
      convert h using 1 ; ring
    _ = (2 * C * ((n : ℝ) + 1) ^ ((d : ℝ) / 4)) *
        (∑ q ∈ Finset.range (min b n + 1), singularSideWeight q) := by
      rw [Finset.mul_sum]
    _ ≤ (2 * C * ((n : ℝ) + 1) ^ ((d : ℝ) / 4)) *
        (4 * ((b : ℝ) + 1) ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hPartial (by positivity)
    _ = _ := by ring

/-- A one-side face contributes zero to its marked boundary below half its
perimeter.  The zero-perimeter case is killed by its mark as well. -/
theorem marked_restricted_singleFace_zero (n b : ℕ) (i : Option (Fin 0))
    (hbn : 2 * b ≤ n) :
    (n : ℝ) * restrictedSingleFaceSum 0 n i b singularSideWeight = 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  · rw [restrictedSingularFaceSum_eq_slice, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro q hq
    have hqb : q ≤ b := by have := Finset.mem_range.mp hq; omega
    have hqn : q < n := by omega
    simp only [singularFaceConvolution_zero, if_neg (Nat.ne_of_gt (Nat.sub_pos_of_lt hqn)),
      mul_zero]

/-- The restricted marked-face estimate, including the separate one-side
case, has a positive constant depending only on its fixed side count. -/
theorem marked_restricted_singleFace_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n b : ℕ) (i : Option (Fin d)), 2 * b ≤ n →
      (n : ℝ) * restrictedSingleFaceSum d n i b singularSideWeight ≤
        C * ((n : ℝ) + 1) ^ ((d : ℝ) / 4) *
          ((b : ℝ) + 1) ^ (1 / 4 : ℝ) := by
  by_cases hd : d = 0
  · subst d
    refine ⟨1, by norm_num, fun n b i hbn => ?_⟩
    rw [marked_restricted_singleFace_zero n b i hbn]
    positivity
  · exact marked_restricted_singleFace_singular_bound d (Nat.pos_of_ne_zero hd)

private def graphBoundaryTerm (d n : Face → ℕ) (S : SideIncidence (Edge := Edge) d)
    (m : LiteralSideCounts d n) : ℝ :=
  (∏ f, (m.val ⟨f, none⟩ : ℝ)) *
    ∏ e, graphEdgeWeight (m.val (S.sides (e, false)) + m.val (S.sides (e, true)))
omit [DecidableEq Face] [DecidableEq Edge] in

private theorem graphBoundaryTerm_nonneg (d n : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (m : LiteralSideCounts d n) :
    0 ≤ graphBoundaryTerm d n S m := by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun f _ => Nat.cast_nonneg _)
  · exact Finset.prod_nonneg (fun e _ => Real.rpow_nonneg (by positivity) _)

omit [DecidableEq Face] in

private theorem graphBoundaryTerm_le_separated (d n : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (m : LiteralSideCounts d n) :
    graphBoundaryTerm d n S m ≤
      (∏ f, (n f : ℝ)) * ∏ σ, singularSideWeight (m.val σ) := by
  have hEdge : (∏ e, graphEdgeWeight
      (m.val (S.sides (e, false)) + m.val (S.sides (e, true)))) ≤
      ∏ σ, singularSideWeight (m.val σ) := by
    simpa only [mixedGraphEdgeWeight, Finset.notMem_empty, if_false,
      mixedGraphSideWeight, graphEdgeWeight, sideWeight] using
      prod_mixedGraphEdgeWeight_le S ∅ m.val
  apply mul_le_mul
  · apply Finset.prod_le_prod
    · intro f _
      exact Nat.cast_nonneg _
    · intro f _
      exact_mod_cast literal_marked_count_le d n m f
  · exact hEdge
  · exact Finset.prod_nonneg (fun e _ => Real.rpow_nonneg (by positivity) _)
  · exact Finset.prod_nonneg (fun f _ => Nat.cast_nonneg _)

/-- A specified small side factors into its restricted marked face and the
unrestricted marked convolutions on all other actual faces. -/
theorem graph_boundary_one_side_le (d n : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) (f : Face) (i : Option (Fin (d f))) (b : ℕ) :
    (∑ m : LiteralSideCounts d n,
      if m.val ⟨f, i⟩ ≤ b then graphBoundaryTerm d n S m else 0) ≤
      ((n f : ℝ) * restrictedSingleFaceSum (d f) (n f) i b singularSideWeight) *
        ∏ g ∈ (Finset.univ : Finset Face).erase f,
          (n g : ℝ) * singleFaceKernelSum (d g) (n g) (fun _ => singularSideWeight) := by
  classical
  calc
    _ ≤ ∑ m : LiteralSideCounts d n, (∏ g, (n g : ℝ)) *
        (if m.val ⟨f, i⟩ ≤ b then ∏ σ, singularSideWeight (m.val σ) else 0) := by
      apply Finset.sum_le_sum
      intro m _
      split_ifs with hm
      · exact graphBoundaryTerm_le_separated d n S m
      · simp only [mul_zero, le_refl]
    _ = (∏ g, (n g : ℝ)) * restrictedGraphSideKernelSum d n ⟨f, i⟩ b singularSideWeight := by
      rw [restrictedGraphSideKernelSum, Finset.mul_sum]
    _ = (∏ g, (n g : ℝ)) *
        (restrictedSingleFaceSum (d f) (n f) i b singularSideWeight *
          ∏ g ∈ (Finset.univ : Finset Face).erase f,
            singleFaceKernelSum (d g) (n g) (fun _ => singularSideWeight)) := by
      rw [restrictedGraphSideKernelSum_eq_prod]
    _ = _ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun g => (n g : ℝ)) (Finset.mem_univ f),
        Finset.prod_mul_distrib]
      ring

/-- The integer boundary has a fourth-root factor before any compact-window
rescaling.  The finite sum is over the genuine original side occurrences. -/
theorem integerGraphBoundarySideSum_bound (d : Face → ℕ)
    (S : SideIncidence (Edge := Edge) d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : Face → ℕ) (b : ℕ), (∀ f, 2 * b ≤ n f) →
      integerGraphBoundarySideSum d S b n ≤ C * ((b : ℝ) + 1) ^ (1 / 4 : ℝ) *
        ∑ σ : FaceSide d,
          (((n σ.1 : ℝ) + 1) ^ ((d σ.1 : ℝ) / 4) *
            ∏ f ∈ (Finset.univ : Finset Face).erase σ.1,
              ((n f : ℝ) + 1) ^ (((d f : ℝ) + 1) / 4)) := by
  classical
  let fullC : Face → ℝ := fun f => Classical.choose (marked_singleFace_singular_bound (d f))
  let smallC : Face → ℝ := fun f => Classical.choose (marked_restricted_singleFace_bound (d f))
  let C : Face → ℝ := fun f => 1 + fullC f + smallC f
  have hFullC (f : Face) : 0 < fullC f :=
    (Classical.choose_spec (marked_singleFace_singular_bound (d f))).1
  have hSmallC (f : Face) : 0 < smallC f :=
    (Classical.choose_spec (marked_restricted_singleFace_bound (d f))).1
  have hC (f : Face) : 0 < C f := by dsimp [C]; linarith [hFullC f, hSmallC f]
  have hFull (f : Face) (n : ℕ) :
      (n : ℝ) * singleFaceKernelSum (d f) n (fun _ => singularSideWeight) ≤
        C f * ((n : ℝ) + 1) ^ (((d f : ℝ) + 1) / 4) := by
    apply ((Classical.choose_spec (marked_singleFace_singular_bound (d f))).2 n).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    dsimp [C]
    linarith [hSmallC f]
  have hSmall (f : Face) (n b : ℕ) (i : Option (Fin (d f))) (hbn : 2 * b ≤ n) :
      (n : ℝ) * restrictedSingleFaceSum (d f) n i b singularSideWeight ≤
        C f * ((n : ℝ) + 1) ^ ((d f : ℝ) / 4) * ((b : ℝ) + 1) ^ (1 / 4 : ℝ) := by
    apply ((Classical.choose_spec (marked_restricted_singleFace_bound (d f))).2 n b i hbn).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    dsimp [C]
    linarith [hFullC f]
  refine ⟨∏ f, C f, Finset.prod_pos (fun f _ => hC f), ?_⟩
  intro n b hbn
  have hOne (σ : FaceSide d) :
      (∑ m : LiteralSideCounts d n,
        if m.val σ ≤ b then graphBoundaryTerm d n S m else 0) ≤
      (∏ f, C f) * ((b : ℝ) + 1) ^ (1 / 4 : ℝ) *
        (((n σ.1 : ℝ) + 1) ^ ((d σ.1 : ℝ) / 4) *
          ∏ f ∈ (Finset.univ : Finset Face).erase σ.1,
            ((n f : ℝ) + 1) ^ (((d f : ℝ) + 1) / 4)) := by
    rcases σ with ⟨f, i⟩
    have hCf : 0 < C f := hC f
    apply (graph_boundary_one_side_le d n S f i b).trans
    calc
      _ ≤ (C f * ((n f : ℝ) + 1) ^ ((d f : ℝ) / 4) *
          ((b : ℝ) + 1) ^ (1 / 4 : ℝ)) *
          ∏ g ∈ (Finset.univ : Finset Face).erase f,
            C g * ((n g : ℝ) + 1) ^ (((d g : ℝ) + 1) / 4) := by
        apply mul_le_mul (hSmall f (n f) b i (hbn f))
        · apply Finset.prod_le_prod
          · intro g _
            apply mul_nonneg (Nat.cast_nonneg _)
            apply Finset.sum_nonneg
            intro m _
            exact Finset.prod_nonneg (fun j _ => (singularSideWeight_pos _).le)
          · intro g _
            exact hFull g (n g)
        · exact Finset.prod_nonneg (fun g _ => by
            apply mul_nonneg (Nat.cast_nonneg _)
            apply Finset.sum_nonneg
            intro m _
            exact Finset.prod_nonneg (fun j _ => (singularSideWeight_pos _).le))
        · positivity
      _ = _ := by
        rw [Finset.prod_mul_distrib,
          ← Finset.mul_prod_erase Finset.univ C (Finset.mem_univ f)]
        ring
  calc
    _ ≤ ∑ m : LiteralSideCounts d n, ∑ σ : FaceSide d,
        if m.val σ ≤ b then graphBoundaryTerm d n S m else 0 := by
      apply Finset.sum_le_sum
      intro m _
      by_cases hm : ∃ σ : FaceSide d, m.val σ ≤ b
      · obtain ⟨σ, hσ⟩ := hm
        rw [if_pos (show ∃ σ : FaceSide d, m.val σ ≤ b from ⟨σ, hσ⟩)]
        change graphBoundaryTerm d n S m ≤ _
        have hSingle := Finset.single_le_sum
          (f := fun τ : FaceSide d => if m.val τ ≤ b then graphBoundaryTerm d n S m else 0)
          (fun τ _ => by
            split_ifs
            · exact graphBoundaryTerm_nonneg d n S m
            · rfl)
          (Finset.mem_univ σ)
        simpa only [if_pos hσ] using hSingle
      · rw [if_neg hm]
        apply Finset.sum_nonneg
        intro σ _
        split_ifs
        · exact graphBoundaryTerm_nonneg d n S m
        · rfl
    _ = ∑ σ : FaceSide d, ∑ m : LiteralSideCounts d n,
        if m.val σ ≤ b then graphBoundaryTerm d n S m else 0 := Finset.sum_comm
    _ ≤ ∑ σ : FaceSide d, (∏ f, C f) * ((b : ℝ) + 1) ^ (1 / 4 : ℝ) *
        (((n σ.1 : ℝ) + 1) ^ ((d σ.1 : ℝ) / 4) *
          ∏ f ∈ (Finset.univ : Finset Face).erase σ.1,
            ((n f : ℝ) + 1) ^ (((d f : ℝ) + 1) / 4)) :=
      Finset.sum_le_sum (fun σ _ => hOne σ)
    _ = _ := by rw [Finset.mul_sum]

end
end GinibreProducts.Estimates
