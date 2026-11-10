import GinibreProducts.Estimates.EndpointKernelBounds

/-! The endpoint asymptotic in the shifted weights used by the lattice sum. -/

set_option autoImplicit false

namespace GinibreProducts.Estimates

noncomputable section

universe u

theorem edgeSingular_mul_uniform_shifted (c : ℝ) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ (K : ℕ) (ι : Type u) [Fintype ι] (d : FiniteFussMultiplier K ι),
      0 < K → d.Bounded c m → ∀ (s t : EdgeState K) (p q : ℕ), T ≤ min p q →
      |bivariateWeightedTerm (rho K) (d.series * edgeSingular K s t) (p, q) -
        (d.criticalMass * (edgeEndpointMass K s * edgeEndpointMass K t)) *
          (bCoefficientPrefactor K * sideWeight (p + q))| ≤
      ε * ((d.criticalMass * (edgeEndpointMass K s * edgeEndpointMass K t)) *
        (bCoefficientPrefactor K * sideWeight (p + q))) := by
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨T, hT⟩ := edgeSingular_mul_uniform.{u} c m (ε / 4) hε4
  obtain ⟨S, hS⟩ := exists_nat_ge (6 / ε)
  refine ⟨max T (max S 3), ?_⟩
  intro K ι _ d hK hd s t p q hpq
  have hTpq : T ≤ min p q := (le_max_left _ _).trans hpq
  have hp : max T (max S 3) ≤ p := hpq.trans (min_le_left _ _)
  have hSpq : S ≤ p := by omega
  have h3pq : 3 ≤ p := by omega
  let n := p + q
  have hn : 0 < n := by dsimp [n]; omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hSn : (S : ℝ) ≤ n := by exact_mod_cast (show S ≤ n by dsimp [n]; omega)
  have h3n : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by dsimp [n]; omega)
  have hsmall : 3 / (n : ℝ) ≤ ε / 2 := by
    apply (div_le_iff₀ hnR).mpr
    calc
      (3 : ℝ) = (ε / 2) * (6 / ε) := by
        field_simp [hε.ne']
        ring
      _ ≤ (ε / 2) * n := mul_le_mul_of_nonneg_left (hS.trans hSn) (by positivity)
  have hone : 3 / (n : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hnR).mpr
    rw [one_mul]
    exact h3n
  let W := d.criticalMass * (edgeEndpointMass K s * edgeEndpointMass K t)
  let A := bCoefficientLeading K n
  let B := bCoefficientPrefactor K * sideWeight n
  let x := bivariateWeightedTerm (rho K) (d.series * edgeSingular K s t) (p, q)
  have hraw : |x - W * A| ≤ (ε / 4) * (W * A) := hT K ι d hK hd s t p q hTpq
  have hA : 0 < A := bCoefficientLeading_pos hK hn
  have hW : 0 ≤ W :=
    (mul_nonneg_iff_of_pos_right hA).mp
      ((mul_nonneg_iff_of_pos_left hε4).mp ((abs_nonneg _).trans hraw))
  have hP := (bCoefficientPrefactor_pos hK).le
  have hWB : 0 ≤ W * B := mul_nonneg hW (mul_nonneg hP (sideWeight_nonneg n))
  have hshift : |W * A - W * B| ≤ (3 / (n : ℝ)) * (W * B) := by
    change |W * bCoefficientLeading K n - W * (bCoefficientPrefactor K * sideWeight n)| ≤ _
    rw [bCoefficientLeading_eq_prefactor hK hn, ← mul_sub, abs_mul, abs_of_nonneg hW,
      ← mul_sub, abs_mul, abs_of_nonneg hP]
    calc
      _ ≤ W * (bCoefficientPrefactor K * ((3 / (n : ℝ)) * sideWeight n)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Limits.raw_singularWeight_error hn) hP) hW
      _ = _ := by dsimp [B]; ring
  have hcomp : W * A ≤ 2 * (W * B) := by
    have hh : W * A - W * B ≤ W * B := (le_abs_self _).trans
      (hshift.trans ((mul_le_mul_of_nonneg_right hone hWB).trans_eq (one_mul _)))
    linarith
  change |x - W * B| ≤ ε * (W * B)
  calc
    _ ≤ |x - W * A| + |W * A - W * B| := by
      have hh := abs_add_le (x - W * A) (W * A - W * B)
      rwa [sub_add_sub_cancel] at hh
    _ ≤ (ε / 4) * (2 * (W * B)) + (ε / 2) * (W * B) :=
      add_le_add (hraw.trans (mul_le_mul_of_nonneg_left hcomp hε4.le))
        (hshift.trans (mul_le_mul_of_nonneg_right hsmall hWB))
    _ = _ := by ring

end

end GinibreProducts.Estimates
