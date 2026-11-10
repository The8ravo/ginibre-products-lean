import GinibreProducts.Estimates.FiniteFussMultiplier

/-! Constructors for finite Fuss multipliers and their critical masses. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Estimates.FiniteFussMultiplier

noncomputable section

variable {K : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- One monomial with coefficient one. -/
def monomial (K alpha beta mu nu : ℕ) : FiniteFussMultiplier K Unit where
  weight _ := 1
  alpha _ := alpha
  beta _ := beta
  mu _ := mu
  nu _ := nu
  weight_nonneg _ := zero_le_one

@[simp] theorem series_monomial (K alpha beta mu nu : ℕ) :
    (monomial K alpha beta mu nu).series =
      bivariateU ^ alpha * bivariateV ^ beta *
        bivariateFussLeft K ^ mu * bivariateFussRight K ^ nu := by
  rw [series_eq_monomials]
  simp [monomial]

@[simp] theorem criticalMass_monomial (K alpha beta mu nu : ℕ) :
    (monomial K alpha beta mu nu).criticalMass =
      rho K ^ (alpha + beta) * tau K ^ (mu + nu) := by
  simp [criticalMass, termCriticalMass, monomial]

theorem bounded_monomial {c : ℝ} {s alpha beta mu nu : ℕ}
    (ha : alpha ≤ s) (hb : beta ≤ s)
    (hm : (mu : ℝ) ≤ c * ((K : ℝ) + 1))
    (hn : (nu : ℝ) ≤ c * ((K : ℝ) + 1)) :
    (monomial K alpha beta mu nu).Bounded c s :=
  fun _ => ⟨ha, hb, hm, hn⟩

variable (d : FiniteFussMultiplier K ι) (e : FiniteFussMultiplier K κ)

def mul : FiniteFussMultiplier K (ι × κ) where
  weight p := d.weight p.1 * e.weight p.2
  alpha p := d.alpha p.1 + e.alpha p.2
  beta p := d.beta p.1 + e.beta p.2
  mu p := d.mu p.1 + e.mu p.2
  nu p := d.nu p.1 + e.nu p.2
  weight_nonneg p := mul_nonneg (d.weight_nonneg p.1) (e.weight_nonneg p.2)

private theorem termSeries_mul (i : ι) (j : κ) :
    (d.mul e).termSeries (i, j) = d.termSeries i * e.termSeries j := by
  simp only [termSeries_eq_monomial, mul]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  simp only [pow_add]
  ring

@[simp] theorem series_mul : (d.mul e).series = d.series * e.series := by
  simp only [series, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
    termSeries_mul]
  exact Finset.sum_comm

private theorem termCriticalMass_mul (i : ι) (j : κ) :
    (d.mul e).termCriticalMass (i, j) =
      d.termCriticalMass i * e.termCriticalMass j := by
  simp only [termCriticalMass, mul, pow_add]
  ring

@[simp] theorem criticalMass_mul : (d.mul e).criticalMass = d.criticalMass * e.criticalMass := by
  simp only [criticalMass, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
    termCriticalMass_mul]
  exact Finset.sum_comm

theorem bounded_mul {c₁ c₂ : ℝ} {s₁ s₂ : ℕ} (hd : d.Bounded c₁ s₁)
    (he : e.Bounded c₂ s₂) : (d.mul e).Bounded (c₁ + c₂) (s₁ + s₂) := by
  intro p
  rcases hd p.1 with ⟨ha, hb, hm, hn⟩
  rcases he p.2 with ⟨ha', hb', hm', hn'⟩
  refine ⟨add_le_add ha ha', add_le_add hb hb', ?_, ?_⟩
  · simpa only [mul, Nat.cast_add, add_mul] using add_le_add hm hm'
  · simpa only [mul, Nat.cast_add, add_mul] using add_le_add hn hn'

def add : FiniteFussMultiplier K (ι ⊕ κ) where
  weight := Sum.elim d.weight e.weight
  alpha := Sum.elim d.alpha e.alpha
  beta := Sum.elim d.beta e.beta
  mu := Sum.elim d.mu e.mu
  nu := Sum.elim d.nu e.nu
  weight_nonneg p := by
    cases p with
    | inl i => exact d.weight_nonneg i
    | inr j => exact e.weight_nonneg j

@[simp] theorem series_add : (d.add e).series = d.series + e.series := by
  simp only [series, Fintype.sum_sum_type]
  rfl

@[simp] theorem criticalMass_add : (d.add e).criticalMass = d.criticalMass + e.criticalMass := by
  simp only [criticalMass, Fintype.sum_sum_type]
  rfl

theorem bounded_add {c : ℝ} {s : ℕ} (hd : d.Bounded c s) (he : e.Bounded c s) :
    (d.add e).Bounded c s := by
  intro p
  cases p with
  | inl i => exact hd i
  | inr i => exact he i

section Sum

variable {κs : ι → Type*} [∀ i, Fintype (κs i)]
variable (f : ∀ i, FiniteFussMultiplier K (κs i))

/-- Use a finite subtype as the base index to sum over a finset. -/
def sum : FiniteFussMultiplier K (Σ i, κs i) where
  weight p := (f p.1).weight p.2
  alpha p := (f p.1).alpha p.2
  beta p := (f p.1).beta p.2
  mu p := (f p.1).mu p.2
  nu p := (f p.1).nu p.2
  weight_nonneg p := (f p.1).weight_nonneg p.2

@[simp] theorem series_sum : (sum f).series = ∑ i, (f i).series := by
  simp only [series, Fintype.sum_sigma]
  rfl

@[simp] theorem criticalMass_sum : (sum f).criticalMass = ∑ i, (f i).criticalMass := by
  simp only [criticalMass, Fintype.sum_sigma]
  rfl

theorem bounded_sum {c : ℝ} {s : ℕ} (h : ∀ i, (f i).Bounded c s) :
    (sum f).Bounded c s := fun p => h p.1 p.2

end Sum

theorem bounded_mono {c₁ c₂ : ℝ} {s₁ s₂ : ℕ} (h : d.Bounded c₁ s₁)
    (hc : c₁ ≤ c₂) (hs : s₁ ≤ s₂) : d.Bounded c₂ s₂ := by
  intro i
  rcases h i with ⟨ha, hb, hm, hn⟩
  have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ (K : ℝ) + 1 by positivity)
  exact ⟨ha.trans hs, hb.trans hs, hm.trans hmul, hn.trans hmul⟩

end
end GinibreProducts.Estimates.FiniteFussMultiplier
