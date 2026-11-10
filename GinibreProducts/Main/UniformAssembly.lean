import Mathlib.Analysis.Asymptotics.Lemmas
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
open Asymptotics Filter Topology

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

private def windowFilter (L : Filter I) (W : I → Set X) : Filter (I × X) :=
  L.comap Prod.fst ⊓ 𝓟 {p | p.2 ∈ W p.1}

private theorem eventually_windowFilter {L : Filter I} {W : I → Set X} {P : I × X → Prop} :
    (∀ᶠ p in windowFilter L W, P p) ↔ ∀ᶠ i in L, ∀ x ∈ W i, P (i, x) := by
  rw [windowFilter, eventually_inf_principal, eventually_comap]
  refine eventually_congr <| .of_forall fun i => ?_
  constructor
  · exact fun h x => h (i, x) rfl
  · rintro h ⟨_, x⟩ rfl
    exact h x

variable [NormedAddCommGroup E] {L : Filter I} {W : I → Set X} {f g : I → X → E} in
private theorem close_iff_isLittleO :
    UniformlyCloseOn L W f g ↔
      (fun p => f p.1 p.2 - g p.1 p.2) =o[windowFilter L W] (fun _ => (1 : ℝ)) := by
  simp only [isLittleO_one_iff, Metric.tendsto_nhds, dist_eq_norm, sub_zero,
    eventually_windowFilter, UniformlyCloseOn]

variable [NormedAddCommGroup E] {L : Filter I} {W : I → Set X} {f : I → X → E} in
private theorem bounded_iff_isBigO :
    EventuallyBoundedOn L W f ↔
      (fun p => f p.1 p.2) =O[windowFilter L W] (fun _ => (1 : ℝ)) := by
  simp only [isBigO_iff, norm_one, mul_one, eventually_windowFilter, EventuallyBoundedOn]
  refine ⟨fun ⟨C, _, h⟩ => ⟨C, h⟩, fun ⟨C, h⟩ => ⟨max C 0, le_max_right .., ?_⟩⟩
  exact h.mono fun _ h x hx => (h x hx).trans (le_max_left ..)

section Additive
variable [NormedAddCommGroup E] {L : Filter I} {W : I → Set X}
variable {f g f' g' : I → X → E}

theorem UniformlyCloseOn.refl (f : I → X → E) : UniformlyCloseOn L W f f := by
  intro ε hε
  exact Filter.Eventually.of_forall fun n x hx => by simpa using hε

theorem UniformlyCloseOn.add (h : UniformlyCloseOn L W f g)
    (h' : UniformlyCloseOn L W f' g') :
    UniformlyCloseOn L W (fun n x => f n x + f' n x)
      (fun n x => g n x + g' n x) :=
  close_iff_isLittleO.mpr <| by
    simpa only [add_sub_add_comm] using (close_iff_isLittleO.mp h).add (close_iff_isLittleO.mp h')

theorem uniformlyCloseOn_finset_sum {D : Type*} (s : Finset D)
    (a b : D → I → X → E) (h : ∀ i ∈ s, UniformlyCloseOn L W (a i) (b i)) :
    UniformlyCloseOn L W (fun n x => ∑ i ∈ s, a i n x) (fun n x => ∑ i ∈ s, b i n x) :=
  close_iff_isLittleO.mpr <| by
    simpa only [Finset.sum_sub_distrib] using
      (IsLittleO.sum (s := s) fun i hi => close_iff_isLittleO.mp (h i hi))

theorem UniformlyCloseOn.symm (hfg : UniformlyCloseOn L W f g) :
    UniformlyCloseOn L W g f :=
  close_iff_isLittleO.mpr <| by
    simpa only [neg_sub] using (close_iff_isLittleO.mp hfg).neg_left

theorem UniformlyCloseOn.trans {h : I → X → E} (hfg : UniformlyCloseOn L W f g)
    (hgh : UniformlyCloseOn L W g h) : UniformlyCloseOn L W f h :=
  close_iff_isLittleO.mpr <| (close_iff_isLittleO.mp hfg).triangle (close_iff_isLittleO.mp hgh)

theorem UniformlyCloseOn.eventuallyBoundedOn (hfg : UniformlyCloseOn L W f g)
    (hg : EventuallyBoundedOn L W g) : EventuallyBoundedOn L W f :=
  bounded_iff_isBigO.mpr <|
    (close_iff_isLittleO.mp hfg).isBigO.congr_of_sub.mpr (bounded_iff_isBigO.mp hg)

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
    EventuallyBoundedOn L W (fun n x => f n x * g n x) :=
  bounded_iff_isBigO.mpr <| by
    simpa only [mul_one] using (bounded_iff_isBigO.mp hf).mul (bounded_iff_isBigO.mp hg)

/-- A bounded product comparison, with two cross-factor norm bounds. -/
theorem UniformlyCloseOn.mul (h : UniformlyCloseOn L W f g)
    (h' : UniformlyCloseOn L W f' g')
    (hf : EventuallyBoundedOn L W f) (hg' : EventuallyBoundedOn L W g') :
    UniformlyCloseOn L W (fun n x => f n x * f' n x)
      (fun n x => g n x * g' n x) := by
  apply close_iff_isLittleO.mpr
  have hf' := (bounded_iff_isBigO.mp hf).mul_isLittleO (close_iff_isLittleO.mp h')
  have hg := (close_iff_isLittleO.mp h).mul_isBigO (bounded_iff_isBigO.mp hg')
  simpa only [mul_one, mul_sub, sub_mul, sub_add_sub_cancel] using hf'.add hg

end Multiplicative

section FiniteProducts
variable [NormedCommRing E] {L : Filter I} {W : I → Set X}

theorem eventuallyBoundedOn_finset_prod {D : Type*} (s : Finset D)
    (a : D → I → X → E) (h : ∀ i ∈ s, EventuallyBoundedOn L W (a i)) :
    EventuallyBoundedOn L W (fun n x => ∏ i ∈ s, a i n x) :=
  bounded_iff_isBigO.mpr <| by
    simpa only [Finset.prod_apply, Finset.prod_const_one] using
      (IsBigO.finsetProd (s := s) fun i hi => bounded_iff_isBigO.mp (h i hi))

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
