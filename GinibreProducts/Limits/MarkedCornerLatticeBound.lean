import GinibreProducts.Limits.MarkedCornerLattice

/-! Fixed-diagram power and compact boundary estimates for the lattice
with all strip sides retained. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Limits
noncomputable section

open Estimates

/-- Positive lower and upper bounds on a rescaled perimeter control every
real power, including negative powers for short faces. -/
private theorem perimeter_add_one_rpow_le (n : ℕ) (p : ℝ) {a ε M : ℝ}
    (ha : 1 ≤ a) (hε : 0 < ε)
    (hn₁ : ε ≤ (n : ℝ) / a) (hn₂ : (n : ℝ) / a ≤ M) :
    ((n : ℝ) + 1) ^ p ≤ max (ε ^ p) ((M + 1) ^ p) * a ^ p := by
  have ha₀ : 0 < a := by linarith
  have hratio₁ : ε ≤ ((n : ℝ) + 1) / a := by
    rw [add_div]
    exact hn₁.trans (le_add_of_nonneg_right (div_nonneg zero_le_one ha₀.le))
  have hratio₂ : ((n : ℝ) + 1) / a ≤ M + 1 := by
    rw [add_div]
    exact add_le_add hn₂ ((div_le_iff₀ ha₀).2 (by simpa using ha))
  have hbound : (((n : ℝ) + 1) / a) ^ p ≤ max (ε ^ p) ((M + 1) ^ p) := by
    by_cases hp : 0 ≤ p
    · exact (Real.rpow_le_rpow (hε.le.trans hratio₁) hratio₂ hp).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hε hratio₁ (le_of_lt (lt_of_not_ge hp))).trans
        (le_max_left _ _)
  calc
    ((n : ℝ) + 1) ^ p = (((n : ℝ) + 1) / a * a) ^ p := by
      rw [div_mul_cancel₀ _ ha₀.ne']
    _ = (((n : ℝ) + 1) / a) ^ p * a ^ p := by
      rw [Real.mul_rpow (hε.le.trans hratio₁) ha₀.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg ha₀.le p)

/-- Simultaneously rescale any finite product of perimeter powers. -/
private theorem prod_perimeter_add_one_rpow_le {Face : Type*} [Fintype Face]
    (n : Face → ℕ) (p : Face → ℝ) {a ε M : ℝ}
    (ha : 1 ≤ a) (hε : 0 < ε)
    (hn₁ : ∀ f, ε ≤ (n f : ℝ) / a) (hn₂ : ∀ f, (n f : ℝ) / a ≤ M) :
    (∏ f, ((n f : ℝ) + 1) ^ p f) ≤
      (∏ f, max (ε ^ p f) ((M + 1) ^ p f)) * a ^ (∑ f, p f) := by
  calc
    _ ≤ ∏ f, max (ε ^ p f) ((M + 1) ^ p f) * a ^ p f :=
      Finset.prod_le_prod (fun f _ => by positivity)
        (fun f _ => perimeter_add_one_rpow_le (n f) (p f) ha hε (hn₁ f) (hn₂ f))
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (show 0 < a by linarith)]

variable {Face Edge : Type*} [Fintype Face] [DecidableEq Face]
  [Fintype Edge] [DecidableEq Edge]

omit [DecidableEq Face] in
private theorem sum_card_singular_strip_sides (d : Face → ℕ)
    (S : Edge × Bool ≃ FreeSide d) (J : Finset Edge) :
    (∑ f, (markedCornerRegularSides S J f)ᶜ.card) =
      2 * (Fintype.card Edge - J.card) := by
  classical
  let P (σ : FreeSide d) : Prop := (S.symm σ).1 ∉ J
  let e : (Σ f : Face, {i : Fin (d f) // P ⟨f, i⟩}) ≃ {σ : FreeSide d // P σ} :=
    { toFun := fun ⟨f, i⟩ => ⟨⟨f, i.val⟩, i.property⟩
      invFun := fun ⟨⟨f, i⟩, hi⟩ => ⟨f, ⟨i, hi⟩⟩
      left_inv := by rintro ⟨f, i, hi⟩; rfl
      right_inv := by rintro ⟨⟨f, i⟩, hi⟩; rfl }
  have hcard := Fintype.card_congr <| (e.trans (S.symm.subtypeEquiv (fun _ => Iff.rfl))).trans
    (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : Edge => x ∉ J))
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_bool] at hcard
  calc
    _ = ∑ f : Face, Fintype.card {i : Fin (d f) // P ⟨f, i⟩} := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Fintype.card_subtype]
      congr 1
      ext i
      simp [P, markedCornerRegularSides]
    _ = Fintype.card {e : Edge // e ∉ J} * 2 := hcard
    _ = _ := by rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.mul_comm]

/-- One singular edge gives two side factors of parameter one quarter,
and the marked corner of each face contributes parameter one half. -/
theorem markedCornerGraphSum_compact_bound (d : Face → ℕ) (S : Edge × Bool ≃ FreeSide d)
    (J : Finset Edge) {ε M : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ} (n : Face → ℕ), 1 ≤ a →
      (∀ f, ε ≤ (n f : ℝ) / a) → (∀ f, (n f : ℝ) / a ≤ M) →
      markedCornerGraphSum d S J n ≤
        C * a ^ (((Fintype.card Edge : ℝ) - J.card - Fintype.card Face) / 2) := by
  classical
  let R (f : Face) : Finset (Fin (d f)) := markedCornerRegularSides S J f
  let p (f : Face) : ℝ := ((R f)ᶜ.card : ℝ) / 4 - 1 / 2
  choose C hC hbound using fun f : Face => markedCornerFaceSum_bound ((R f)ᶜ.card)
  let U : Face → ℝ := fun f => (22 : ℝ) ^ (R f).card * C f
  have hU (f : Face) : 0 < U f := mul_pos (by positivity) (hC f)
  let c : ℝ := ∏ f, max (ε ^ p f) ((M + 1) ^ p f)
  have hc : 0 < c := Finset.prod_pos (fun f _ => (Real.rpow_pos_of_pos hε _).trans_le (le_max_left _ _))
  refine ⟨(∏ f, U f) * c, mul_pos (Finset.prod_pos fun f _ => hU f) hc, ?_⟩
  intro a n ha hlow hhigh
  have hcard : (∑ f, ((R f)ᶜ.card : ℝ)) = 2 * ((Fintype.card Edge - J.card : ℕ) : ℝ) := by
    exact_mod_cast sum_card_singular_strip_sides d S J
  rw [Nat.cast_sub (Finset.card_le_univ J)] at hcard
  have hp : (∑ f, p f) = ((Fintype.card Edge : ℝ) - J.card - Fintype.card Face) / 2 := by
    simp only [p, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcard]
    ring
  calc
    _ ≤ ∏ f, singleFaceKernelSum (d f) (n f) (markedCornerFaceKernel (R f)) :=
      markedCornerGraphSum_le_prod_face d S J n
    _ ≤ ∏ f, U f * ((n f : ℝ) + 1) ^ p f := by
      apply Finset.prod_le_prod
      · intro f _
        apply Finset.sum_nonneg
        intro m _
        apply Finset.prod_nonneg
        intro i _
        exact markedCornerFaceKernel_nonneg _ _ _
      · intro f _
        exact hbound f (n f) (R f) rfl
    _ = (∏ f, U f) * ∏ f, ((n f : ℝ) + 1) ^ p f := Finset.prod_mul_distrib
    _ ≤ (∏ f, U f) * (c * a ^ (∑ f, p f)) :=
      mul_le_mul_of_nonneg_left (prod_perimeter_add_one_rpow_le n p ha hε hlow hhigh)
        (Finset.prod_nonneg (fun f _ => (hU f).le))
    _ = _ := by rw [hp, mul_assoc]

/-- Compact-window bound on the normalized lattice boundary at a real
rescaled width. Every face contributes its own marked-corner coordinate. -/
theorem markedCornerBoundarySum_compact_bound (d : Face → ℕ) (S : Edge × Bool ≃ FreeSide d)
    {ε M : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a η : ℝ} (n : Face → ℕ), 1 ≤ a → 0 ≤ η → 2 * η ≤ ε →
      (∀ f, ε ≤ (n f : ℝ) / a) → (∀ f, (n f : ℝ) / a ≤ M) →
      a ^ (-(((Fintype.card Edge : ℝ) - Fintype.card Face) / 2)) *
        markedCornerBoundarySum d S n (Nat.floor (η * a)) ≤ C * (η + a⁻¹) ^ (1 / 4 : ℝ) := by
  classical
  obtain ⟨B, hB, hBound⟩ := markedCornerBoundarySum_bound d S
  let p (f g : Face) : ℝ := (d g : ℝ) / 4 - 1 / 2 - if g = f then 1 / 4 else 0
  let u (f : Face) : ℝ := ∏ g, max (ε ^ p f g) ((M + 1) ^ p f g)
  have hu (f : Face) : 0 < u f :=
    Finset.prod_pos (fun g _ => (Real.rpow_pos_of_pos hε _).trans_le (le_max_left _ _))
  let c : ℝ := ∑ σ : FaceSide d, u σ.1
  have hc : 0 ≤ c := Finset.sum_nonneg (fun σ _ => (hu σ.1).le)
  refine ⟨B * (c + 1), mul_pos hB (by linarith), ?_⟩
  intro a η n ha hη h2η hlow hhigh
  let b : ℕ := Nat.floor (η * a)
  let e : ℝ := ((Fintype.card Edge : ℝ) - Fintype.card Face) / 2
  have ha₀ : 0 < a := by linarith
  have hna (f : Face) : ε * a ≤ (n f : ℝ) := (le_div_iff₀ ha₀).mp (hlow f)
  have hn (f : Face) : 0 < n f := by exact_mod_cast (mul_pos hε ha₀).trans_le (hna f)
  have hbReal : (b : ℝ) ≤ η * a := Nat.floor_le (by positivity)
  have hb (f : Face) : 2 * b ≤ n f := by
    have h := mul_le_mul_of_nonneg_right h2η ha₀.le
    exact_mod_cast (show (2 : ℝ) * b ≤ n f by linarith [hna f])
  have hcard : (∑ f, d f) = 2 * Fintype.card Edge := by
    simpa [markedCornerRegularSides] using sum_card_singular_strip_sides d S (∅ : Finset Edge)
  have hreal : (∑ f, (d f : ℝ)) = 2 * (Fintype.card Edge : ℝ) := by exact_mod_cast hcard
  have hp (f : Face) : (∑ g, p f g) = e - 1 / 4 := by
    simp only [p, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hreal]
    rw [show (∑ g : Face, (if g = f then 1 / 4 else 0 : ℝ)) = 1 / 4 by simp]
    dsimp [e]
    ring
  have hSingle (f : Face) :
      ((n f : ℝ) + 1) ^ ((d f : ℝ) / 4 - 3 / 4) *
          ∏ g ∈ (Finset.univ : Finset Face).erase f,
            ((n g : ℝ) + 1) ^ ((d g : ℝ) / 4 - 1 / 2) ≤
        u f * a ^ (e - 1 / 4) := by
    have hh := prod_perimeter_add_one_rpow_le n (p f) ha hε hlow hhigh
    rw [hp f, ← Finset.mul_prod_erase _ _ (Finset.mem_univ f)] at hh
    apply le_trans _ hh
    apply le_of_eq
    congr 1
    · simp [p]
      congr 1
      ring
    · apply Finset.prod_congr rfl
      intro g hg
      simp only [p, if_neg (Finset.mem_erase.mp hg).1, sub_zero]
  have hbQuarter : (((b : ℝ) + 1) ^ (1 / 4 : ℝ)) ≤
      (η + a⁻¹) ^ (1 / 4 : ℝ) * a ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) ha₀.le]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    rw [add_mul, inv_mul_cancel₀ ha₀.ne']
    linarith
  have hsum : (∑ σ : FaceSide d, ((n σ.1 : ℝ) + 1) ^ ((d σ.1 : ℝ) / 4 - 3 / 4) *
      ∏ g ∈ (Finset.univ : Finset Face).erase σ.1,
        ((n g : ℝ) + 1) ^ ((d g : ℝ) / 4 - 1 / 2)) ≤ c * a ^ (e - 1 / 4) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun σ _ => hSingle σ.1)
  have haPow : a ^ (-e) * a ^ (1 / 4 : ℝ) * a ^ (e - 1 / 4) = 1 := by
    rw [← Real.rpow_add ha₀, ← Real.rpow_add ha₀,
      show -e + 1 / 4 + (e - 1 / 4) = 0 by ring, Real.rpow_zero]
  change a ^ (-e) * markedCornerBoundarySum d S n b ≤ _
  calc
    _ ≤ a ^ (-e) * (B * ((b : ℝ) + 1) ^ (1 / 4 : ℝ) * _) :=
      mul_le_mul_of_nonneg_left (hBound n b hn hb) (by positivity)
    _ ≤ a ^ (-e) * (B * ((η + a⁻¹) ^ (1 / 4 : ℝ) * a ^ (1 / 4 : ℝ)) *
        (c * a ^ (e - 1 / 4))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hbQuarter hB.le) hsum
        (Finset.sum_nonneg (fun σ _ => by positivity)) (by positivity)
    _ = B * c * (η + a⁻¹) ^ (1 / 4 : ℝ) := by
      calc
        _ = (a ^ (-e) * a ^ (1 / 4 : ℝ) * a ^ (e - 1 / 4)) *
            (B * c * (η + a⁻¹) ^ (1 / 4 : ℝ)) := by ring
        _ = _ := by rw [haPow, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hB.le) (by positivity)

end
end GinibreProducts.Limits
