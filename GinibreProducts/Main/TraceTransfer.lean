import GinibreProducts.Main.UniformAssembly
import GinibreProducts.Cumulants.TraceCumulants
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Preimage

/-! Trace windows, the finite moment identity, and restriction to a block. -/

set_option autoImplicit false
open Filter

namespace GinibreProducts.Cumulants

open MeasureTheory

noncomputable section

section

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ]

private def blockEmbedding (f : ι ↪ κ) : Finset ι ↪ Finset κ :=
  ⟨fun B => B.map f, Finset.map_injective f⟩

private theorem sup_map_blocks (f : ι ↪ κ) (A : Finset (Finset ι)) :
    (A.map (blockEmbedding f)).sup id = (A.sup id).map f := by
  rw [Finset.sup_map]
  exact (Finset.apply_sup_eq_sup_comp (s := A) (f := id) (fun B : Finset ι => B.map f)
    (fun B C => Finset.map_union (f := f) B C) (Finset.map_empty f)).symm

private theorem supIndep_map_blocks (f : ι ↪ κ) (A : Finset (Finset ι)) :
    (A.map (blockEmbedding f)).SupIndep id ↔ A.SupIndep id := by
  rw [Finset.supIndep_map, Finset.supIndep_iff_pairwiseDisjoint,
    Finset.supIndep_iff_pairwiseDisjoint]
  change (∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → a ≠ b → Disjoint (a.map f) (b.map f)) ↔
    (∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → a ≠ b → Disjoint a b)
  simp only [Finset.disjoint_map]

private theorem bot_mem_map_blocks (f : ι ↪ κ) (A : Finset (Finset ι)) :
    ⊥ ∈ A.map (blockEmbedding f) ↔ ⊥ ∈ A := by
  change (∅ : Finset κ) ∈ A.map _ ↔ (∅ : Finset ι) ∈ A
  rw [← Finset.map_empty f]
  exact Finset.mem_map' (blockEmbedding f) (s := A) (a := ∅)

private def finpartitionMap (f : ι ↪ κ) {t : Finset ι} (P : Finpartition t) :
    Finpartition (t.map f) where
  parts := P.parts.map (blockEmbedding f)
  supIndep := (supIndep_map_blocks f P.parts).mpr P.supIndep
  sup_parts := (sup_map_blocks f P.parts).trans (congrArg (fun B => B.map f) P.sup_parts)
  bot_notMem := fun h => P.bot_notMem ((bot_mem_map_blocks f P.parts).mp h)

private def finpartitionMapEquiv (f : ι ↪ κ) (t : Finset ι) :
    Finpartition t ≃ Finpartition (t.map f) := by
  apply Equiv.ofBijective (finpartitionMap f)
  constructor
  · intro P Q h
    exact Finpartition.ext ((Finset.map_injective (blockEmbedding f))
      (congrArg Finpartition.parts h))
  · intro Q
    have hsub : Q.parts ⊆ t.powerset.map (blockEmbedding f) := by
      intro B hB
      obtain ⟨C, hC, rfl⟩ := Finset.subset_map_iff.mp (Q.le hB)
      exact Finset.mem_map_of_mem _ (Finset.mem_powerset.mpr hC)
    obtain ⟨A, _, hA⟩ := Finset.subset_map_iff.mp hsub
    have hsup : (A.map (blockEmbedding f)).sup id = t.map f := hA ▸ Q.sup_parts
    have hbot : ⊥ ∉ A.map (blockEmbedding f) := hA ▸ Q.bot_notMem
    refine ⟨⟨A, (supIndep_map_blocks f A).mp (hA ▸ Q.supIndep),
      Finset.map_injective f ((sup_map_blocks f A).symm.trans hsup),
      fun h => hbot ((bot_mem_map_blocks f A).mpr h)⟩, Finpartition.ext hA.symm⟩

/-- Relabeling the faces relabels each block in the partition sum. -/
private theorem partitionSum_map [CommSemiring R] (w : Finset κ → R)
    (f : ι ↪ κ) (t : Finset ι) :
    partitionSum (fun B => w (B.map f)) t = partitionSum w (t.map f) := by
  unfold partitionSum
  apply Fintype.sum_equiv (finpartitionMapEquiv f t)
  intro P
  change partitionProduct _ P = partitionProduct w (finpartitionMap f P)
  simp [partitionProduct, finpartitionMap, blockEmbedding, Finset.prod_map]

end

private theorem traceSubsetMoment_map {r s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (f : Fin r ↪ Fin s) (t : Finset (Fin r)) :
    traceSubsetMoment N K (fun a => n (f a)) t = traceSubsetMoment N K n (t.map f) := by
  unfold traceSubsetMoment
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    exact (Finset.prod_coe_sort t (fun j => normalizedTrace N K (n (f j)) ω)).trans
      ((Finset.prod_map t f (fun j => normalizedTrace N K (n j) ω)).symm.trans
        (Finset.prod_coe_sort (t.map f) (fun j => normalizedTrace N K (n j) ω)).symm)

/-- The connected weight for a selected block is the connected weight of its enumeration. -/
theorem traceConnectedSum_subset_relabeling {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (B : Finset (Fin s)) (e : Fin B.card ≃ B)
    (hB : B.Nonempty) :
    traceConnectedSum N K n B =
      traceConnectedSum N K (fun a => n (e a).1) Finset.univ := by
  classical
  let f : Fin B.card ↪ Fin s := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
  have hmap : Finset.univ.map f = B := by
    dsimp only [f]
    rw [← Finset.map_map, Finset.map_univ_equiv, Finset.univ_eq_attach, Finset.attach_map_val]
  have hfull : (Finset.univ : Finset (Fin B.card)).Nonempty :=
    Finset.map_nonempty.mp (hmap.symm ▸ hB)
  let w (t : Finset (Fin B.card)) := traceConnectedSum N K n (t.map f)
  have hw : SatisfiesMomentCumulantRelation (traceSubsetMoment N K (fun a => n (f a))) w := by
    intro t
    rw [traceSubsetMoment_map, traceSubsetMoment_eq_partitionSum]
    exact (partitionSum_map (traceConnectedSum N K n) f t).symm
  have h := momentCumulant_unique_nonempty hw
    (traceSubsetMoment_eq_partitionSum N K (fun a => n (f a))) Finset.univ hfull
  have hf : (fun a => n (f a)) = (fun a => n (e a).1) := by
    funext a
    rfl
  simpa only [w, hmap, hf] using h

end
end GinibreProducts.Cumulants

namespace GinibreProducts
noncomputable section

/-- The entire admissible window for the varying-factor ensemble. -/
def tracePowerWindow (K : ℕ → ℕ) (s : ℕ) (ε M : ℝ) :
    ℕ → Set (Fin s → ℕ) :=
  fun N => {n | powerWindow N (K N) ε M n}

theorem wishartComparisonUniform_iff_uniformlyCloseOn
    (K : ℕ → ℕ) (s : ℕ) (ε M : ℝ) :
    WishartComparisonUniform K s ε M ↔
      UniformAssembly.UniformlyCloseOn atTop (tracePowerWindow K s ε M)
        (fun N n => mixedTraceMoment N (K N) n)
        (fun N n => mixedTraceMoment N 1 (matchedPowers (K N) n)) := by
  simp only [WishartComparisonUniform, UniformAssembly.UniformlyCloseOn,
    tracePowerWindow, Set.mem_setOf_eq, Real.norm_eq_abs]

/-- The exact finite partition identity for the model's mixed trace moment. -/
theorem mixedTraceMoment_eq_partitionSum {s : ℕ}
    (N K : ℕ) (n : Fin s → ℕ) :
    mixedTraceMoment N K n =
      Cumulants.partitionSum (Cumulants.traceConnectedSum N K n) Finset.univ := by
  exact (Cumulants.traceSubsetMoment_univ_eq_mixedTraceMoment N K n).symm.trans
    (Cumulants.traceSubsetMoment_eq_partitionSum N K n Finset.univ)

/-- Restricting the face labels preserves the entire admissible power window. -/
theorem powerWindow_reindex {r s N K : ℕ} {ε M : ℝ}
    {n : Fin s → ℕ} (hn : powerWindow N K ε M n) (f : Fin r → Fin s) :
    powerWindow N K ε M (fun a => n (f a)) :=
  fun a => hn (f a)

/-- Relabel a nonempty block to transfer the bound for its full connected sum. -/
theorem traceConnectedSum_subset_eventuallyBoundedOn
    {K : ℕ → ℕ} {s : ℕ} {ε M : ℝ} {B : Finset (Fin s)} (hB : B.Nonempty)
    (hfull : UniformAssembly.EventuallyBoundedOn atTop (tracePowerWindow K B.card ε M)
      (fun N n => Cumulants.traceConnectedSum N (K N) n Finset.univ)) :
    UniformAssembly.EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => Cumulants.traceConnectedSum N (K N) n B) := by
  classical
  let e : Fin B.card ≃ B := B.equivFin.symm
  obtain ⟨C, hC, hbound⟩ := hfull
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with N hN
  intro n hn
  rw [Cumulants.traceConnectedSum_subset_relabeling N (K N) n B e hB]
  exact hN (fun a => n (e a).1) (powerWindow_reindex hn (fun a => (e a).1))

end
end GinibreProducts
