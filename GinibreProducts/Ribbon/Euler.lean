import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import GinibreProducts.Ribbon.FlagMultigraph



/-!
# Euler inequality for finite real flag maps

The even products of the three flag involutions have common invariant space
of dimension at most two. Scott's rank inequality and the fixed-space
Grassmann identity then give the Euler bound for the actual vertex, edge,
and face quotients. The argument applies to nonorientable maps as well.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped BigOperators InnerProductSpace
open Equiv
namespace GinibreProducts.Ribbon.Euler
noncomputable section

def orderedProd {α : Type*} {m : ℕ}
    (τ : Fin m → Equiv.Perm α) : Equiv.Perm α := (List.ofFn τ).prod
def permLinear {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) : EuclideanSpace ℝ α ≃ₗ[ℝ] EuclideanSpace ℝ α where
  toFun f := WithLp.toLp 2 (fun x => f (τ.symm x))
  invFun f := WithLp.toLp 2 (fun x => f (τ x))
  left_inv f := by apply PiLp.ext; intro x; simp
  right_inv f := by apply PiLp.ext; intro x; simp
  map_add' f g := by apply PiLp.ext; intro x; rfl
  map_smul' c f := by apply PiLp.ext; intro x; rfl

@[simp] theorem permLinear_apply {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (f : EuclideanSpace ℝ α) (x : α) :
    permLinear τ f x = f (τ.symm x) := rfl

@[simp] theorem permLinear_mul {α : Type*} [Fintype α] [DecidableEq α]
    (σ τ : Equiv.Perm α) :
    permLinear (σ * τ) = permLinear σ * permLinear τ := by
  ext f x
  rfl

@[simp] theorem permLinear_one {α : Type*} [Fintype α] [DecidableEq α] :
    permLinear (1 : Equiv.Perm α) = 1 := by
  ext f x
  rfl

def permDiff {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) : EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ α :=
  (permLinear τ).toLinearMap - LinearMap.id

private theorem mem_ker_permDiff_iff {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (f : EuclideanSpace ℝ α) :
    f ∈ LinearMap.ker (permDiff τ) ↔ ∀ x, f (τ x) = f x := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h x
    have hx := congrArg (fun z : EuclideanSpace ℝ α => z (τ x)) h
    have : f x - f (τ x) = 0 := by simpa [permDiff] using hx
    linarith
  · intro h
    apply PiLp.ext
    intro x
    simp only [permDiff, LinearMap.sub_apply, LinearEquiv.coe_coe,
      LinearMap.id_coe, id_eq]
    have hx := h (τ.symm x)
    have hx' : f x = f (τ.symm x) := by simpa using hx
    exact sub_eq_zero.mpr hx'.symm

private theorem invariant_pow {α : Type*} (τ : Equiv.Perm α)
    (f : EuclideanSpace ℝ α) (hf : ∀ x, f (τ x) = f x) (m : ℕ) (x : α) :
    f ((τ ^ m) x) = f x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      exact hf x

theorem inner_permDiff {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (f g : EuclideanSpace ℝ α) :
    ⟪f, permDiff τ g⟫_ℝ =
      ∑ x, f x * (g (τ.symm x) - g x) := by
  rw [PiLp.inner_apply]
  simp [permDiff, mul_comm]

theorem inner_permDiff_eq_zero_of_invariant {α : Type*}
    [Fintype α] [DecidableEq α] (τ : Equiv.Perm α)
    (f g : EuclideanSpace ℝ α) (hf : ∀ x, f (τ x) = f x) :
    ⟪f, permDiff τ g⟫_ℝ = 0 := by
  rw [inner_permDiff]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have hrew : (∑ x, f x * g (τ.symm x)) = ∑ x, f (τ x) * g x := by
    rw [← Equiv.sum_comp (τ : α ≃ α) (fun x => f x * g (τ.symm x))]
    simp
  rw [hrew]
  simp_rw [hf]
  exact sub_self _

theorem invariant_of_inner_permDiff_eq_zero {α : Type*}
    [Fintype α] [DecidableEq α] (τ : Equiv.Perm α)
    (f : EuclideanSpace ℝ α) (horth : ∀ g, ⟪f, permDiff τ g⟫_ℝ = 0) :
    ∀ x, f (τ x) = f x := by
  intro x
  have h := horth (WithLp.toLp 2 (fun y => if y = x then (1 : ℝ) else 0))
  rw [inner_permDiff] at h
  simp_rw [mul_sub] at h
  rw [Finset.sum_sub_distrib] at h
  have h₁ : (∑ y, f y * (if τ.symm y = x then (1 : ℝ) else 0)) = f (τ x) := by
    rw [← Equiv.sum_comp (τ : α ≃ α)
      (fun y => f y * (if τ.symm y = x then (1 : ℝ) else 0))]
    simp
  have h₂ : (∑ y, f y * (if y = x then (1 : ℝ) else 0)) = f x := by simp
  rw [h₁, h₂] at h
  linarith

def factorRangeSpan {α I : Type*} [Fintype α] [DecidableEq α]
    (τ : I → Equiv.Perm α) : Submodule ℝ (EuclideanSpace ℝ α) :=
  ⨆ i, LinearMap.range (permDiff (τ i))

theorem mem_orthogonal_factorRangeSpan_iff {α I : Type*}
    [Fintype α] [DecidableEq α] (τ : I → Equiv.Perm α)
    (f : EuclideanSpace ℝ α) :
    f ∈ (factorRangeSpan τ)ᗮ ↔ ∀ i x, f (τ i x) = f x := by
  constructor
  · intro hf i
    apply invariant_of_inner_permDiff_eq_zero (τ i) f
    intro g
    exact ((factorRangeSpan τ).mem_orthogonal' f).mp hf (permDiff (τ i) g)
      (le_iSup (fun j => LinearMap.range (permDiff (τ j))) i ⟨g, rfl⟩)
  · intro hf
    rw [Submodule.mem_orthogonal']
    intro u hu
    have hle : factorRangeSpan τ ≤ (ℝ ∙ f)ᗮ := by
      rw [factorRangeSpan]
      refine iSup_le fun i => ?_
      rintro _ ⟨g, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [real_inner_comm]
      exact inner_permDiff_eq_zero_of_invariant (τ i) f g (hf i)
    have huf := hle hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at huf
    simpa [real_inner_comm] using huf

def suffixAfter {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} (T : Fin m → V ≃ₗ[ℝ] V) (i : Fin m) : V ≃ₗ[ℝ] V :=
  ((List.ofFn T).drop (i.1 + 1)).prod

theorem sum_diff_suffix_eq_prod_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} (T : Fin m → V ≃ₗ[ℝ] V) (v : V) :
    (∑ i : Fin m, ((T i) ((suffixAfter T i) v) - (suffixAfter T i) v)) =
      (List.ofFn T).prod v - v := by
  induction m with
  | zero => exact (sub_self v).symm
  | succ m ih =>
      rw [Fin.sum_univ_succ]
      rw [List.ofFn_succ, List.prod_cons, LinearEquiv.mul_apply]
      have h0 : suffixAfter T 0 = (List.ofFn (fun i : Fin m => T i.succ)).prod := by
        simp [suffixAfter, List.ofFn_succ]
      have hs : ∀ i : Fin m,
          suffixAfter T i.succ = suffixAfter (fun j : Fin m => T j.succ) i := by
        intro i
        simp [suffixAfter, List.ofFn_succ]
      rw [h0]
      simp_rw [hs]
      rw [ih (fun i : Fin m => T i.succ)]
      abel

abbrev RangeFamily {α I : Type*} [Fintype α] [DecidableEq α]
    (τ : I → Equiv.Perm α) :=
  ∀ i, LinearMap.range (permDiff (τ i))

def rangeSumMap {α I : Type*} [Fintype α] [DecidableEq α] [Fintype I]
    (τ : I → Equiv.Perm α) : RangeFamily τ →ₗ[ℝ] EuclideanSpace ℝ α where
  toFun v := ∑ i, (v i : EuclideanSpace ℝ α)
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [← Finset.smul_sum]

theorem range_rangeSumMap {α I : Type*} [Fintype α] [DecidableEq α]
    [Fintype I] [DecidableEq I] (τ : I → Equiv.Perm α) :
    LinearMap.range (rangeSumMap τ) = factorRangeSpan τ := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      le_iSup (fun j => LinearMap.range (permDiff (τ j))) i (v i).2
  · rw [factorRangeSpan]
    refine iSup_le fun i => ?_
    rintro _ ⟨v, rfl⟩
    let z : LinearMap.range (permDiff (τ i)) := ⟨permDiff (τ i) v, ⟨v, rfl⟩⟩
    let w : RangeFamily τ := Function.update (fun _ => 0) i z
    refine ⟨w, ?_⟩
    change (∑ c, ((w c : LinearMap.range (permDiff (τ c))) :
      EuclideanSpace ℝ α)) = _
    rw [Finset.sum_eq_single i]
    · rw [show w i = z by simp [w]]
    · intro b _ hbi
      simp [w, hbi]
    · simp

private theorem listProd_apply_eq_of_forall_mem {V : Type*}
    [AddCommGroup V] [Module ℝ V] (l : List (V ≃ₗ[ℝ] V)) (v : V)
    (h : ∀ A ∈ l, A v = v) : l.prod v = v := by
  induction l with
  | nil => simp
  | cons A l ih =>
      rw [List.prod_cons, LinearEquiv.mul_apply, ih (fun B hB => h B (by simp [hB]))]
      exact h A (by simp)

theorem all_diff_suffix_zero_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} (T : Fin m → V ≃ₗ[ℝ] V) (v : V) :
    (∀ i, T i ((suffixAfter T i) v) = (suffixAfter T i) v) ↔
      ∀ i, T i v = v := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
      let U : Fin m → V ≃ₗ[ℝ] V := fun i => T i.succ
      have h0 : suffixAfter T 0 = (List.ofFn U).prod := by
        simp [suffixAfter, List.ofFn_succ, U]
      have hs : ∀ i : Fin m, suffixAfter T i.succ = suffixAfter U i := by
        intro i
        simp [suffixAfter, List.ofFn_succ, U]
      constructor
      · intro h
        have htailSuffix : ∀ i, U i ((suffixAfter U i) v) = (suffixAfter U i) v := by
          intro i
          simpa [U, hs] using h i.succ
        have htail : ∀ i, U i v = v := (ih U v).mp htailSuffix
        intro i
        refine Fin.cases ?_ (fun j => by simpa [U] using htail j) i
        have hprodFix : (List.ofFn U).prod v = v := by
          apply listProd_apply_eq_of_forall_mem
          intro A hA
          simp only [List.mem_ofFn] at hA
          obtain ⟨j, rfl⟩ := hA
          exact htail j
        simpa [h0, hprodFix] using h 0
      · intro h i
        have hsuffixFix : (suffixAfter T i) v = v := by
          unfold suffixAfter
          apply listProd_apply_eq_of_forall_mem
          intro A hA
          have hA' : A ∈ List.ofFn T :=
            (List.drop_sublist (i.1 + 1) (List.ofFn T)).subset hA
          simp only [List.mem_ofFn] at hA'
          obtain ⟨j, rfl⟩ := hA'
          exact h j
        simpa [hsuffixFix] using h i

def cocycleMap {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (τ : Fin m → Equiv.Perm α) : EuclideanSpace ℝ α →ₗ[ℝ] RangeFamily τ where
  toFun v i :=
    ⟨permDiff (τ i) ((suffixAfter (fun j => permLinear (τ j)) i) v),
      ⟨(suffixAfter (fun j => permLinear (τ j)) i) v, rfl⟩⟩
  map_add' f g := by
    funext i
    apply Subtype.ext
    simp
  map_smul' c f := by
    funext i
    apply Subtype.ext
    simp

def permLinearMonoidHom {α : Type*} [Fintype α] [DecidableEq α] :
    Equiv.Perm α →* (EuclideanSpace ℝ α ≃ₗ[ℝ] EuclideanSpace ℝ α) where
  toFun := permLinear
  map_one' := permLinear_one
  map_mul' := permLinear_mul

theorem orderedProd_permLinear {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (τ : Fin m → Equiv.Perm α) :
    (List.ofFn (fun i => permLinear (τ i))).prod = permLinear (orderedProd τ) := by
  have h := map_list_prod (permLinearMonoidHom (α := α)) (List.ofFn τ)
  change permLinear ((List.ofFn τ).prod) =
    (List.map permLinear (List.ofFn τ)).prod at h
  rw [List.map_ofFn] at h
  exact h.symm

theorem rangeSumMap_cocycleMap {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (τ : Fin m → Equiv.Perm α) (v : EuclideanSpace ℝ α) :
    rangeSumMap τ (cocycleMap τ v) = permLinear (orderedProd τ) v - v := by
  have hleft : rangeSumMap τ (cocycleMap τ v) =
      ∑ i, permDiff (τ i) ((suffixAfter (fun j => permLinear (τ j)) i) v) := by
    rfl
  rw [hleft]
  simpa only [permDiff, LinearMap.sub_apply, LinearEquiv.coe_coe,
    LinearMap.id_coe, id_eq, orderedProd_permLinear] using
    (sum_diff_suffix_eq_prod_sub (fun i => permLinear (τ i)) v)

theorem ker_cocycleMap {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (τ : Fin m → Equiv.Perm α) :
    LinearMap.ker (cocycleMap τ) = (factorRangeSpan τ)ᗮ := by
  ext v
  rw [LinearMap.mem_ker, mem_orthogonal_factorRangeSpan_iff]
  have hcocycle : cocycleMap τ v = 0 ↔ ∀ i, permDiff (τ i)
      ((suffixAfter (fun j => permLinear (τ j)) i) v) = 0 := by
    constructor
    · intro h i
      have hi := congrArg (fun z => ((z i : LinearMap.range (permDiff (τ i))) :
        EuclideanSpace ℝ α)) h
      simpa [cocycleMap] using hi
    · intro h
      funext i
      apply Subtype.ext
      simpa [cocycleMap] using h i
  rw [hcocycle]
  simp only [permDiff, LinearMap.sub_apply, LinearEquiv.coe_coe,
    LinearMap.id_coe, id_eq, sub_eq_zero]
  rw [all_diff_suffix_zero_iff]
  constructor
  · intro h i x
    have hx := congrArg (fun z : EuclideanSpace ℝ α => z (τ i x)) (h i)
    simpa using hx.symm
  · intro h i
    apply PiLp.ext
    intro x
    have hx := h i ((τ i).symm x)
    simpa using hx.symm

/-- Scott's inequality with arbitrary common invariant dimension. -/
theorem twice_rangeRank_le_sum_rank {α : Type*}
    [Fintype α] [DecidableEq α] {m : ℕ}
    (τ : Fin m → Equiv.Perm α) (hprod : orderedProd τ = 1) :
    2 * Module.finrank ℝ (factorRangeSpan τ) ≤
      ∑ i, Module.finrank ℝ (LinearMap.range (permDiff (τ i))) := by
  let B := rangeSumMap τ
  let D := cocycleMap τ
  let r := Module.finrank ℝ (factorRangeSpan τ)
  let c := Module.finrank ℝ (factorRangeSpan τ)ᗮ
  let d := ∑ i, Module.finrank ℝ (LinearMap.range (permDiff (τ i)))
  have hdomain : Module.finrank ℝ (RangeFamily τ) = d := by
    simp only [Module.finrank_pi_fintype, d]
  have htotal : r + c = Fintype.card α := by
    simpa only [r, c, finrank_euclideanSpace] using
      (factorRangeSpan τ).finrank_add_finrank_orthogonal
  have hrangeB : Module.finrank ℝ (LinearMap.range B) = r := by
    rw [show LinearMap.range B = factorRangeSpan τ by
      exact range_rangeSumMap τ]
  have hkerB : Module.finrank ℝ (LinearMap.ker B) = d - r := by
    have h := LinearMap.finrank_range_add_finrank_ker B
    rw [hrangeB, hdomain] at h
    omega
  have hkerD : Module.finrank ℝ (LinearMap.ker D) = c := by
    rw [show LinearMap.ker D = (factorRangeSpan τ)ᗮ by exact ker_cocycleMap τ]
  have hrangeD : Module.finrank ℝ (LinearMap.range D) = r := by
    have h := LinearMap.finrank_range_add_finrank_ker D
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ α) = Fintype.card α := by simp
    rw [hkerD, hdim] at h
    omega
  have hrange_le : LinearMap.range D ≤ LinearMap.ker B := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    change rangeSumMap τ (cocycleMap τ v) = 0
    rw [rangeSumMap_cocycleMap, hprod]
    simp
  have hle := Submodule.finrank_mono hrange_le
  rw [hrangeD, hkerB] at hle
  change 2 * r ≤ d
  omega

/-- If the common invariant space has dimension at most two, the sum of
permutation-difference ranks is at least twice `card α - 2`. -/
theorem twice_card_sub_two_le_sum_rank {α : Type*}
    [Fintype α] [DecidableEq α] {m : ℕ}
    (τ : Fin m → Equiv.Perm α) (hprod : orderedProd τ = 1)
    (hinv : Module.finrank ℝ (factorRangeSpan τ)ᗮ ≤ 2) :
    2 * (Fintype.card α - 2) ≤
      ∑ i, Module.finrank ℝ (LinearMap.range (permDiff (τ i))) := by
  have hscott := twice_rangeRank_le_sum_rank τ hprod
  have htotal : Module.finrank ℝ (factorRangeSpan τ) +
      Module.finrank ℝ (factorRangeSpan τ)ᗮ = Fintype.card α := by
    simpa only [finrank_euclideanSpace] using
      (factorRangeSpan τ).finrank_add_finrank_orthogonal
  omega




/-- Each even-move-invariant function yields a pair swapped by every flag move. -/
theorem pair_equivariant {α β : Type*} (M : GinibreProducts.Ribbon.FlagMap α)
    (f : α → β)
    (ha : ∀ x, f (M.r0 (M.r1 x)) = f x)
    (hb : ∀ x, f (M.r1 (M.r2 x)) = f x) :
    ∀ i x, (f (M.system.generator i x), f (M.r1 (M.system.generator i x))) =
      Equiv.prodComm β β (f x, f (M.r1 x)) := by
  have h01 (x : α) : f (M.r0 x) = f (M.r1 x) := by
    have h := ha (M.r1 x)
    rw [M.involutive1] at h
    exact h
  have h21 (x : α) : f (M.r2 x) = f (M.r1 x) := by
    have h := (hb (M.r2 x)).symm
    rw [M.involutive2] at h
    exact h
  have h10 (x : α) : f (M.r1 (M.r0 x)) = f x := by
    have h := (h01 (M.r0 x)).symm
    rw [M.involutive0] at h
    exact h
  intro i
  refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) i
  · intro x
    exact Prod.ext (h01 x) (h10 x)
  · intro x
    exact Prod.ext rfl (congrArg f (M.involutive1 x))
  · intro x
    exact Prod.ext (h21 x) (hb x)

/-- Values on one flag and its r1-neighbor determine an invariant function. -/
theorem evenInvariant_ext {α β : Type*} (M : GinibreProducts.Ribbon.FlagMap α)
    (hM : M.system.IsConnected) (x₀ : α) (f g : α → β)
    (hfa : ∀ x, f (M.r0 (M.r1 x)) = f x)
    (hfb : ∀ x, f (M.r1 (M.r2 x)) = f x)
    (hga : ∀ x, g (M.r0 (M.r1 x)) = g x)
    (hgb : ∀ x, g (M.r1 (M.r2 x)) = g x)
    (h₀ : (f x₀, f (M.r1 x₀)) = (g x₀, g (M.r1 x₀))) : f = g := by
  let T : GinibreProducts.Ribbon.PermutationSystem (Fin 3) (β × β) :=
    ⟨fun _ => Equiv.prodComm β β⟩
  have hp : (fun x => (f x, f (M.r1 x))) =
      (fun x => (g x, g (M.r1 x))) :=
    M.system.hom_ext hM T _ _ (pair_equivariant M f hfa hfb)
      (pair_equivariant M g hga hgb) x₀ h₀
  funext x
  exact congrArg Prod.fst (congrFun hp x)

def evenFactors {α : Type*} (M : GinibreProducts.Ribbon.FlagMap α) :
    Fin 3 → Equiv.Perm α :=
  Fin.cases (M.r0 * M.r1)
    (Fin.cases (M.r1 * M.r2) (fun _ => M.r2 * M.r0))

theorem evenFactors_product {α : Type*} (M : GinibreProducts.Ribbon.FlagMap α) :
    orderedProd (evenFactors M) = 1 := by
  classical
  ext x
  simp [orderedProd, evenFactors, List.ofFn_succ, Equiv.Perm.mul_apply]
  rw [M.involutive2, M.involutive1, M.involutive0]

/-- The common invariant space of the even products has dimension at most two. -/
theorem evenInvariant_finrank_le_two {α : Type*} [Fintype α] [DecidableEq α]
    (M : GinibreProducts.Ribbon.FlagMap α) (hM : M.system.IsConnected) (x₀ : α) :
    Module.finrank ℝ (factorRangeSpan (evenFactors M))ᗮ ≤ 2 := by
  let S := (factorRangeSpan (evenFactors M))ᗮ
  let E : S →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun f => (f.val x₀, f.val (M.r1 x₀))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hE : Function.Injective E := by
    intro f g hfg
    have hf := (mem_orthogonal_factorRangeSpan_iff (evenFactors M) f.val).mp f.property
    have hg := (mem_orthogonal_factorRangeSpan_iff (evenFactors M) g.val).mp g.property
    have hfa : ∀ x, f.val (M.r0 (M.r1 x)) = f.val x := by
      simpa only [evenFactors, Fin.cases_zero, Equiv.Perm.mul_apply] using hf 0
    have hfb : ∀ x, f.val (M.r1 (M.r2 x)) = f.val x := by
      simpa only [evenFactors, Fin.cases_succ, Fin.cases_zero, Equiv.Perm.mul_apply]
        using hf (Fin.succ 0)
    have hga : ∀ x, g.val (M.r0 (M.r1 x)) = g.val x := by
      simpa only [evenFactors, Fin.cases_zero, Equiv.Perm.mul_apply] using hg 0
    have hgb : ∀ x, g.val (M.r1 (M.r2 x)) = g.val x := by
      simpa only [evenFactors, Fin.cases_succ, Fin.cases_zero, Equiv.Perm.mul_apply]
        using hg (Fin.succ 0)
    apply Subtype.ext
    apply PiLp.ext
    intro x
    exact congrFun (evenInvariant_ext M hM x₀ f.val g.val
      hfa hfb hga hgb hfg) x
  have hdim := LinearMap.finrank_le_finrank_of_injective hE
  simpa [S] using hdim

/-- The connected flag system supplies the Scott lower bound. -/
theorem evenFactors_scott {α : Type*} [Fintype α] [DecidableEq α]
    (M : GinibreProducts.Ribbon.FlagMap α) (hM : M.system.IsConnected) (x₀ : α) :
    2 * (Fintype.card α - 2) ≤
      ∑ i, Module.finrank ℝ (LinearMap.range (permDiff (evenFactors M i))) :=
  twice_card_sub_two_le_sum_rank (evenFactors M) (evenFactors_product M)
    (evenInvariant_finrank_le_two M hM x₀)



/-- Functions on the two-move quotient are exactly common invariant functions. -/
def commonFunctionsEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (p q : Equiv.Perm α) :
    (Quotient (GinibreProducts.Ribbon.twoMoveSetoid p q) → ℝ) ≃ₗ[ℝ]
      (LinearMap.ker (permDiff p) ⊓ LinearMap.ker (permDiff q) :
        Submodule ℝ (EuclideanSpace ℝ α)) where
  toFun g := ⟨WithLp.toLp 2 (fun x => g (Quotient.mk _ x)), by
    constructor
    · change (WithLp.toLp 2 (fun x => g (Quotient.mk _ x))) ∈
        LinearMap.ker (permDiff p)
      rw [mem_ker_permDiff_iff]
      intro x
      apply congrArg g
      apply Quotient.sound
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
    · change (WithLp.toLp 2 (fun x => g (Quotient.mk _ x))) ∈
        LinearMap.ker (permDiff q)
      rw [mem_ker_permDiff_iff]
      intro x
      apply congrArg g
      apply Quotient.sound
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))⟩
  invFun f := Quotient.lift (fun x => f.val x) (by
    intro x y hxy
    have hp := (mem_ker_permDiff_iff p f.val).mp f.property.1
    have hq := (mem_ker_permDiff_iff q f.val).mp f.property.2
    change Relation.EqvGen (fun x y => p x = y ∨ q x = y) x y at hxy
    induction hxy with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact (hp x).symm
      · exact (hq x).symm
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ hxy hyz => exact hxy.trans hyz)
  left_inv g := by
    funext z
    induction z using Quotient.inductionOn with
    | h x => rfl
  right_inv f := by
    apply Subtype.ext
    apply PiLp.ext
    intro x
    rfl
  map_add' g h := by apply Subtype.ext; apply PiLp.ext; intro x; rfl
  map_smul' c g := by apply Subtype.ext; apply PiLp.ext; intro x; rfl

theorem commonInvariant_finrank {α : Type*} [Fintype α] [DecidableEq α]
    (p q : Equiv.Perm α) :
    Module.finrank ℝ (LinearMap.ker (permDiff p) ⊓ LinearMap.ker (permDiff q) :
      Submodule ℝ (EuclideanSpace ℝ α)) =
      Nat.card (Quotient (GinibreProducts.Ribbon.twoMoveSetoid p q)) := by
  classical
  letI := Quotient.fintype (GinibreProducts.Ribbon.twoMoveSetoid p q)
  rw [← LinearEquiv.finrank_eq (commonFunctionsEquiv p q)]
  simp [Nat.card_eq_fintype_card]

/-- Functions on an involution quotient are precisely its fixed functions. -/
def involutionFunctionsEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (hp : Function.Involutive p) :
    (Quotient (GinibreProducts.Ribbon.involutionSetoid p hp) → ℝ) ≃ₗ[ℝ]
      LinearMap.ker (permDiff p) where
  toFun g := ⟨WithLp.toLp 2 (fun x => g (Quotient.mk _ x)), by
    rw [mem_ker_permDiff_iff]
    intro x
    apply congrArg g
    apply Quotient.sound
    exact Or.inr (hp x)⟩
  invFun f := Quotient.lift (fun x => f.val x) (by
    intro x y hxy
    have hf := (mem_ker_permDiff_iff p f.val).mp f.property
    change x = y ∨ p x = y at hxy
    rcases hxy with rfl | rfl
    · rfl
    · exact (hf x).symm)
  left_inv g := by
    funext z
    induction z using Quotient.inductionOn with
    | h x => rfl
  right_inv f := by
    apply Subtype.ext
    apply PiLp.ext
    intro x
    rfl
  map_add' g h := by apply Subtype.ext; apply PiLp.ext; intro x; rfl
  map_smul' c g := by apply Subtype.ext; apply PiLp.ext; intro x; rfl

/-- Every free involution quotient fiber contains exactly two flags. -/
theorem card_involutionQuotient {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (hp : Function.Involutive p) (hfree : ∀ x, p x ≠ x) :
    Fintype.card α =
      2 * Nat.card (Quotient (GinibreProducts.Ribbon.involutionSetoid p hp)) := by
  classical
  let s := GinibreProducts.Ribbon.involutionSetoid p hp
  letI : Fintype (Quotient s) := Quotient.fintype s
  let π : α → Quotient s := Quotient.mk s
  have hfiber (z : Quotient s) :
      (Finset.univ.filter fun x => π x = z).card = 2 := by
    induction z using Quotient.inductionOn with
    | h x =>
      have hf : (Finset.univ.filter fun y => π y = π x) = {x, p x} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        change (Quotient.mk s y = Quotient.mk s x) ↔ y = x ∨ y = p x
        rw [Quotient.eq_iff_equiv]
        change (y = x ∨ p y = x) ↔ y = x ∨ y = p x
        have hy : p y = x ↔ y = p x := by
          constructor
          · intro h
            have hh := congrArg p h
            rw [hp] at hh
            exact hh
          · intro h
            rw [h, hp]
        rw [hy]
      rw [hf]
      simp [(hfree x).symm]
  rw [← Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset (Quotient s))) (f := π) (by simp)]
  simp [hfiber, Nat.card_eq_fintype_card, Nat.mul_comm]
  exact Fintype.card_congr (Equiv.refl (Quotient s))

theorem twice_involutionFixed_finrank {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (hp : Function.Involutive p) (hfree : ∀ x, p x ≠ x) :
    2 * Module.finrank ℝ (LinearMap.ker (permDiff p)) = Fintype.card α := by
  classical
  letI := Quotient.fintype (GinibreProducts.Ribbon.involutionSetoid p hp)
  rw [← LinearEquiv.finrank_eq (involutionFunctionsEquiv p hp)]
  simpa only [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
    using (card_involutionQuotient p hp hfree).symm

/-- Orthogonality to the fixed space of an involution implies anti-invariance. -/
theorem antiInvariant_of_orthogonal_fixed {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (hp : Function.Involutive p)
    (f : EuclideanSpace ℝ α) (hf : f ∈ (LinearMap.ker (permDiff p))ᗮ) :
    ∀ x, f (p x) = -f x := by
  intro x
  let g : EuclideanSpace ℝ α :=
    EuclideanSpace.single x 1 + EuclideanSpace.single (p x) 1
  have hg : g ∈ LinearMap.ker (permDiff p) := by
    rw [mem_ker_permDiff_iff]
    intro y
    have hy : p y = x ↔ y = p x := by
      constructor
      · intro h
        have hh := congrArg p h
        rw [hp] at hh
        exact hh
      · intro h
        rw [h, hp]
    have hy' : p y = p x ↔ y = x := p.injective.eq_iff
    simp only [g, PiLp.add_apply, PiLp.single_apply]
    simp only [hy, hy']
    exact add_comm _ _
  have ho := Submodule.inner_right_of_mem_orthogonal hg hf
  have hsum : f x + f (p x) = 0 := by
    simpa [g, EuclideanSpace.inner_single_left, inner_add_left] using ho
  linarith

/-- Grassmann plus orthogonality doubles the common fixed-space dimension. -/
theorem twice_common_le_productFixed {α : Type*} [Fintype α] [DecidableEq α]
    (p q : Equiv.Perm α) (hp : Function.Involutive p) (hq : Function.Involutive q)
    (hpfree : ∀ x, p x ≠ x) (hqfree : ∀ x, q x ≠ x) :
    2 * Module.finrank ℝ
      (LinearMap.ker (permDiff p) ⊓ LinearMap.ker (permDiff q) :
        Submodule ℝ (EuclideanSpace ℝ α)) ≤
      Module.finrank ℝ (LinearMap.ker (permDiff (p * q))) := by
  let U := LinearMap.ker (permDiff p)
  let V := LinearMap.ker (permDiff q)
  let K := LinearMap.ker (permDiff (p * q))
  let A := U ⊓ V
  let B := (U ⊔ V)ᗮ
  have hU := twice_involutionFixed_finrank p hp hpfree
  have hV := twice_involutionFixed_finrank q hq hqfree
  have hUV : Module.finrank ℝ U + Module.finrank ℝ V = Fintype.card α := by
    change 2 * Module.finrank ℝ U = _ at hU
    change 2 * Module.finrank ℝ V = _ at hV
    omega
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U V
  have horth : Module.finrank ℝ (U ⊔ V : Submodule ℝ (EuclideanSpace ℝ α)) +
      Module.finrank ℝ B = Fintype.card α := by
    simpa only [B, finrank_euclideanSpace] using
      (U ⊔ V).finrank_add_finrank_orthogonal
  have hBA : Module.finrank ℝ B = Module.finrank ℝ A := by
    change Module.finrank ℝ (U ⊔ V : Submodule ℝ (EuclideanSpace ℝ α)) +
      Module.finrank ℝ A = _ at hgrass
    omega
  have hAK : A ≤ K := by
    intro f hf
    have hfp := (mem_ker_permDiff_iff p f).mp hf.1
    have hfq := (mem_ker_permDiff_iff q f).mp hf.2
    rw [mem_ker_permDiff_iff]
    intro x
    change f (p (q x)) = f x
    rw [hfp, hfq]
  have hBK : B ≤ K := by
    intro f hf
    have hfp := antiInvariant_of_orthogonal_fixed p hp f
      (Submodule.orthogonal_le (le_sup_left : U ≤ U ⊔ V) hf)
    have hfq := antiInvariant_of_orthogonal_fixed q hq f
      (Submodule.orthogonal_le (le_sup_right : V ≤ U ⊔ V) hf)
    rw [mem_ker_permDiff_iff]
    intro x
    change f (p (q x)) = f x
    rw [hfp, hfq, neg_neg]
  have hdisjoint : Disjoint A B :=
    (U ⊔ V).orthogonal_disjoint.mono_left
      ((inf_le_left : A ≤ U).trans le_sup_left)
  have hsum : Module.finrank ℝ (A ⊔ B : Submodule ℝ (EuclideanSpace ℝ α)) =
      Module.finrank ℝ A + Module.finrank ℝ B := by
    have hinf : (A ⊓ B : Submodule ℝ (EuclideanSpace ℝ α)) = ⊥ := hdisjoint.eq_bot
    have h := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [hinf, finrank_bot, add_zero] at h
    exact h
  have hle := Submodule.finrank_mono (sup_le hAK hBK)
  rw [hsum, hBA] at hle
  change 2 * Module.finrank ℝ A ≤ Module.finrank ℝ K
  omega

/-- Upper bound needed by the Euler argument; an inequality is sufficient. -/
theorem rank_pair_add_twice_common_le_card {α : Type*} [Fintype α] [DecidableEq α]
    (p q : Equiv.Perm α) (hp : Function.Involutive p) (hq : Function.Involutive q)
    (hpfree : ∀ x, p x ≠ x) (hqfree : ∀ x, q x ≠ x) :
    Module.finrank ℝ (LinearMap.range (permDiff (p * q))) +
      2 * Nat.card (Quotient (GinibreProducts.Ribbon.twoMoveSetoid p q)) ≤
      Fintype.card α := by
  have hker := twice_common_le_productFixed p q hp hq hpfree hqfree
  rw [commonInvariant_finrank p q] at hker
  have hrank := LinearMap.finrank_range_add_finrank_ker (permDiff (p * q))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ α) = Fintype.card α := by simp
  rw [hdim] at hrank
  omega



/-- Scott in a form that avoids natural subtraction. -/
theorem twice_card_le_sum_rank_add_four {α : Type*}
    [Fintype α] [DecidableEq α] {m : ℕ}
    (τ : Fin m → Equiv.Perm α) (hprod : orderedProd τ = 1)
    (hinv : Module.finrank ℝ (factorRangeSpan τ)ᗮ ≤ 2) :
    2 * Fintype.card α ≤
      (∑ i, Module.finrank ℝ (LinearMap.range (permDiff (τ i)))) + 4 := by
  have hscott := twice_rangeRank_le_sum_rank τ hprod
  have htotal : Module.finrank ℝ (factorRangeSpan τ) +
      Module.finrank ℝ (factorRangeSpan τ)ᗮ = Fintype.card α := by
    simpa only [finrank_euclideanSpace] using
      (factorRangeSpan τ).finrank_add_finrank_orthogonal
  omega

theorem twoMoveSetoid_comm {α : Type*} (p q : Equiv.Perm α) :
    GinibreProducts.Ribbon.twoMoveSetoid p q =
      GinibreProducts.Ribbon.twoMoveSetoid q p := by
  unfold GinibreProducts.Ribbon.twoMoveSetoid
  congr 1
  funext x y
  exact propext or_comm

/-- The actual strip-edge quotient has exactly four flags per edge. -/
theorem card_flags_eq_four_edges {α : Type} [Fintype α] [DecidableEq α]
    (M : GinibreProducts.Ribbon.FlagMap α) :
    Fintype.card α = 4 * Nat.card M.Edge := by
  classical
  letI : Fintype M.Halfedge := M.toMultigraph.dartFintype
  have hhalf := card_involutionQuotient M.r2 M.involutive2 M.free2
  change Fintype.card α = 2 * Nat.card M.Halfedge at hhalf
  have hgraph := M.toMultigraph.card_dart_eq_two_mul_edgeCount
  have hgraph' : Nat.card M.Halfedge = 2 * M.toMultigraph.edgeCount := by
    calc
      Nat.card M.Halfedge = Nat.card M.toMultigraph.Dart :=
        Nat.card_congr (Equiv.refl _)
      _ = 2 * M.toMultigraph.edgeCount := by
        simpa only [Nat.card_eq_fintype_card] using hgraph
  have hedge := M.natCard_edge_eq_edgeCount
  omega

/-- The Euler upper bound for an actual connected real flag map.
No orientability assumption is used. -/
theorem connectedFlag_euler_le {α : Type} [Fintype α] [DecidableEq α]
    (M : GinibreProducts.Ribbon.FlagMap α) (hM : M.system.IsConnected) (x₀ : α) :
    Nat.card M.Vertex + Nat.card M.Face ≤ Nat.card M.Edge + 2 := by
  let rF := Module.finrank ℝ (LinearMap.range (permDiff (M.r0 * M.r1)))
  let rV := Module.finrank ℝ (LinearMap.range (permDiff (M.r1 * M.r2)))
  let rE := Module.finrank ℝ (LinearMap.range (permDiff (M.r2 * M.r0)))
  have hs := twice_card_le_sum_rank_add_four (evenFactors M)
    (evenFactors_product M) (evenInvariant_finrank_le_two M hM x₀)
  have hF := rank_pair_add_twice_common_le_card M.r0 M.r1
    M.involutive0 M.involutive1 M.free0 M.free1
  have hV := rank_pair_add_twice_common_le_card M.r1 M.r2
    M.involutive1 M.involutive2 M.free1 M.free2
  have hE := rank_pair_add_twice_common_le_card M.r2 M.r0
    M.involutive2 M.involutive0 M.free2 M.free0
  change rF + 2 * Nat.card M.Face ≤ Fintype.card α at hF
  change rV + 2 * Nat.card M.Vertex ≤ Fintype.card α at hV
  rw [twoMoveSetoid_comm M.r2 M.r0] at hE
  change rE + 2 * Nat.card M.Edge ≤ Fintype.card α at hE
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] at hs
  change 2 * Fintype.card α ≤ (rF + (rV + rE)) + 4 at hs
  have hcard := card_flags_eq_four_edges M
  omega
end
end GinibreProducts.Ribbon.Euler

namespace GinibreProducts.Ribbon.FlagMap

/-- A connected finite flag map satisfies the surface Euler upper bound. -/
theorem euler_le {α : Type} [Fintype α] (M : FlagMap α)
    (hM : M.system.IsConnected) (x₀ : α) :
    Nat.card M.Vertex + Nat.card M.Face ≤ Nat.card M.Edge + 2 := by
  classical
  exact Euler.connectedFlag_euler_le M hM x₀

/-- The Euler upper bound with nonemptiness supplied as an instance. -/
theorem euler_le_of_nonempty {α : Type} [Fintype α] [Nonempty α] (M : FlagMap α)
    (hM : M.system.IsConnected) :
    Nat.card M.Vertex + Nat.card M.Face ≤ Nat.card M.Edge + 2 :=
  M.euler_le hM (Classical.choice inferInstance)

/-- The actual number of faces is bounded by the incidence graph's defect. -/
theorem face_le_defect_add_two {α : Type} [Fintype α] (M : FlagMap α)
    (hM : M.system.IsConnected) (x₀ : α) :
    (Nat.card M.Face : ℤ) ≤ M.toMultigraph.defect + 2 := by
  classical
  letI : Fintype M.Vertex := M.toMultigraph.vertexFintype
  have heuler := M.euler_le hM x₀
  have hedge := M.natCard_edge_eq_edgeCount
  have hvertex : Nat.card M.Vertex = Fintype.card M.toMultigraph.Vertex := by
    calc
      Nat.card M.Vertex = Nat.card M.toMultigraph.Vertex :=
        Nat.card_congr (Equiv.refl _)
      _ = Fintype.card M.toMultigraph.Vertex := Nat.card_eq_fintype_card
  change (Nat.card M.Face : ℤ) ≤ (M.toMultigraph.edgeCount : ℤ) -
    (Fintype.card M.toMultigraph.Vertex : ℤ) + 2
  omega

/-- Identifying the actual face count and defect supplies the main index bound. -/
theorem faceIndex_sub_two_le_defect {α : Type} [Fintype α] (M : FlagMap α)
    (hM : M.system.IsConnected) (x₀ : α) {k : ℕ} {h : ℤ}
    (hface : Nat.card M.Face = k) (hdefect : M.toMultigraph.defect = h) :
    (k : ℤ) - 2 ≤ h := by
  have hbound := M.face_le_defect_add_two hM x₀
  rw [hface, hdefect] at hbound
  omega

/-- Defect minus one permits at most one labelled face. -/
theorem faceIndex_le_one_of_defect_eq_neg_one {α : Type} [Fintype α] (M : FlagMap α)
    (hM : M.system.IsConnected) (x₀ : α) {k : ℕ}
    (hface : Nat.card M.Face = k) (hdefect : M.toMultigraph.defect = -1) :
    k ≤ 1 := by
  have hbound := M.faceIndex_sub_two_le_defect hM x₀ hface hdefect
  omega

/-- Defect zero permits at most two labelled faces. -/
theorem faceIndex_le_two_of_defect_eq_zero {α : Type} [Fintype α] (M : FlagMap α)
    (hM : M.system.IsConnected) (x₀ : α) {k : ℕ}
    (hface : Nat.card M.Face = k) (hdefect : M.toMultigraph.defect = 0) :
    k ≤ 2 := by
  have hbound := M.faceIndex_sub_two_le_defect hM x₀ hface hdefect
  omega

end GinibreProducts.Ribbon.FlagMap
