import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-!
# Conditional uniform assembly on moving windows

These are abstract analytic assembly lemmas. They do not prove a Gaussian
diagram expansion, a bound on its tail, or the comparison of fixed diagrams.
The truncation theorem explicitly requires those inputs separately.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter

namespace GinibreProducts.UniformAssembly

variable {I X E : Type*}

/-- Uniform comparison along a filter, allowing the admissible window to move. -/
def UniformlyCloseOn [NormedAddCommGroup E] (L : Filter I) (W : I → Set X)
    (f g : I → X → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in L, ∀ x ∈ W n, ‖f n x - g n x‖ < ε

/-- A single eventual norm bound valid on the entire moving window. -/
def EventuallyBoundedOn [NormedAddCommGroup E] (L : Filter I) (W : I → Set X)
    (f : I → X → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in L, ∀ x ∈ W n, ‖f n x‖ ≤ C

section Additive
variable [NormedAddCommGroup E] {L : Filter I} {W : I → Set X}
variable {f g f' g' : I → X → E}

theorem UniformlyCloseOn.refl (f : I → X → E) : UniformlyCloseOn L W f f := by
  intro ε hε
  exact Filter.Eventually.of_forall fun n x hx => by simpa using hε

theorem UniformlyCloseOn.add (h : UniformlyCloseOn L W f g)
    (h' : UniformlyCloseOn L W f' g') :
    UniformlyCloseOn L W (fun n x => f n x + f' n x)
      (fun n x => g n x + g' n x) := by
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity), h' (ε / 2) (by positivity)]
    with n hn hn'
  intro x hx
  rw [add_sub_add_comm]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith [hn x hx, hn' x hx])

theorem uniformlyCloseOn_finset_sum {D : Type*} (s : Finset D)
    (a b : D → I → X → E) (h : ∀ i ∈ s, UniformlyCloseOn L W (a i) (b i)) :
    UniformlyCloseOn L W (fun n x => ∑ i ∈ s, a i n x)
      (fun n x => ∑ i ∈ s, b i n x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UniformlyCloseOn.refl (L := L) (W := W) (fun _ _ => (0 : E))
  | @insert i s hi ih =>
      rw [Finset.forall_mem_insert] at h
      simpa only [Finset.sum_insert hi] using h.1.add (ih h.2)

/-- Finite comparison and a common small-tail cutoff imply uniform comparison.
The cutoff may depend on the tolerance; its eventual threshold is uniform in `x`.
This is a conditional application lemma, not a claim that diagram inputs hold. -/
theorem uniformlyCloseOn_of_truncations
    (p q : ℕ → I → X → E)
    (hfinite : ∀ k, UniformlyCloseOn L W (p k) (q k))
    (htails : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      ∀ᶠ n in L, ∀ x ∈ W n,
        ‖f n x - p k n x‖ < ε ∧ ‖g n x - q k n x‖ < ε) :
    UniformlyCloseOn L W f g := by
  intro ε hε
  obtain ⟨k, hk⟩ := htails (ε / 3) (by positivity)
  filter_upwards [hk, hfinite k (ε / 3) (by positivity)] with n hn hmid
  intro x hx
  have htriangle := dist_triangle4 (f n x) (p k n x) (q k n x) (g n x)
  simp only [dist_eq_norm, norm_sub_rev (q k n x) (g n x)] at htriangle
  linarith [(hn x hx).1, (hn x hx).2, hmid x hx]

/-- Separate tail estimates with all sufficiently large cutoffs supply the
common cutoff required by `uniformlyCloseOn_of_truncations`. -/
theorem uniformlyCloseOn_of_separate_truncations
    (p q : ℕ → I → X → E)
    (hfinite : ∀ k, UniformlyCloseOn L W (p k) (q k))
    (htailF : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
      ∀ᶠ n in L, ∀ x ∈ W n, ‖f n x - p k n x‖ < ε)
    (htailG : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
      ∀ᶠ n in L, ∀ x ∈ W n, ‖g n x - q k n x‖ < ε) :
    UniformlyCloseOn L W f g := by
  apply uniformlyCloseOn_of_truncations p q hfinite
  intro ε hε
  obtain ⟨KF, hKF⟩ := htailF ε hε
  obtain ⟨KG, hKG⟩ := htailG ε hε
  refine ⟨max KF KG, ?_⟩
  filter_upwards [hKF _ (le_max_left _ _), hKG _ (le_max_right _ _)] with n hn hn'
  exact fun x hx => ⟨hn x hx, hn' x hx⟩

end Additive

section Multiplicative
variable [NormedRing E] {L : Filter I} {W : I → Set X}
variable {f g f' g' : I → X → E}

theorem EventuallyBoundedOn.mul (hf : EventuallyBoundedOn L W f)
    (hg : EventuallyBoundedOn L W g) :
    EventuallyBoundedOn L W (fun n x => f n x * g n x) := by
  obtain ⟨B, hB, hboundF⟩ := hf
  obtain ⟨C, hC, hboundG⟩ := hg
  refine ⟨B * C, mul_nonneg hB hC, ?_⟩
  filter_upwards [hboundF, hboundG] with n hn hn'
  intro x hx
  exact norm_mul_le_of_le (hn x hx) (hn' x hx)

/-- A bounded product comparison, with two cross-factor norm bounds. -/
theorem UniformlyCloseOn.mul (h : UniformlyCloseOn L W f g)
    (h' : UniformlyCloseOn L W f' g')
    (hf : EventuallyBoundedOn L W f) (hg' : EventuallyBoundedOn L W g') :
    UniformlyCloseOn L W (fun n x => f n x * f' n x)
      (fun n x => g n x * g' n x) := by
  obtain ⟨B, hB, hboundF⟩ := hf
  obtain ⟨C, hC, hboundG'⟩ := hg'
  intro ε hε
  let δ : ℝ := ε / (B + C + 1)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hδ : (B + C + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [h δ hd, h' δ hd, hboundF, hboundG'] with n hn hn' hbn hcn
  intro x hx
  have heq : f n x * f' n x - g n x * g' n x =
      f n x * (f' n x - g' n x) + (f n x - g n x) * g' n x := by noncomm_ring
  rw [heq]
  calc
    ‖f n x * (f' n x - g' n x) + (f n x - g n x) * g' n x‖
        ≤ ‖f n x * (f' n x - g' n x)‖ + ‖(f n x - g n x) * g' n x‖ := norm_add_le _ _
    _ ≤ B * δ + δ * C := add_le_add
      (norm_mul_le_of_le (hbn x hx) (hn' x hx).le)
      (norm_mul_le_of_le (hn x hx).le (hcn x hx))
    _ < ε := by nlinarith

end Multiplicative

section FiniteProducts
variable [NormedCommRing E] {L : Filter I} {W : I → Set X}

theorem eventuallyBoundedOn_finset_prod {D : Type*} (s : Finset D)
    (a : D → I → X → E) (h : ∀ i ∈ s, EventuallyBoundedOn L W (a i)) :
    EventuallyBoundedOn L W (fun n x => ∏ i ∈ s, a i n x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨‖(1 : E)‖, norm_nonneg _, .of_forall fun _ _ _ => by simp⟩
  | @insert i s hi ih =>
      rw [Finset.forall_mem_insert] at h
      simpa only [Finset.prod_insert hi] using h.1.mul (ih h.2)

/-- A finite product of pairwise uniformly close, eventually uniformly bounded
factors is uniformly close, including when the admissible windows move. -/
theorem uniformlyCloseOn_finset_prod {D : Type*} (s : Finset D)
    (a b : D → I → X → E)
    (hclose : ∀ i ∈ s, UniformlyCloseOn L W (a i) (b i))
    (hboundA : ∀ i ∈ s, EventuallyBoundedOn L W (a i))
    (hboundB : ∀ i ∈ s, EventuallyBoundedOn L W (b i)) :
    UniformlyCloseOn L W (fun n x => ∏ i ∈ s, a i n x)
      (fun n x => ∏ i ∈ s, b i n x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UniformlyCloseOn.refl (L := L) (W := W) (fun _ _ => (1 : E))
  | @insert i s hi ih =>
      simp only [Finset.forall_mem_insert] at hclose hboundA hboundB
      simpa only [Finset.prod_insert hi] using
        hclose.1.mul (ih hclose.2 hboundA.2 hboundB.2) hboundA.1
          (eventuallyBoundedOn_finset_prod s b hboundB.2)

end FiniteProducts

end GinibreProducts.UniformAssembly
