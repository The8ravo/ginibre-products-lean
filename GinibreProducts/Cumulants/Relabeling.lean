import GinibreProducts.Cumulants.Finite
import Mathlib.Data.Finset.Preimage

/-!
# Cumulants commute with injective relabeling

The partition bijection in this file maps every block through an actual
embedding of the index types. Its inverse takes the preimage of each block.
Consequently partition sums, and then the recursively constructed cumulants,
commute with relabeling. No moment normalization is needed: the recursion
never uses the value of a moment at the empty set.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Cumulants

noncomputable section

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ]

private def blockMapEmbedding (f : ι ↪ κ) : Finset ι ↪ Finset κ :=
  ⟨fun B => B.map f, Finset.map_injective f⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- The image of a preimage recovers a block supported on the image set. -/
private theorem map_preimage_of_subset (f : ι ↪ κ) {t : Finset ι}
    {B : Finset κ} (hB : B ⊆ t.map f) :
    (B.preimage f f.injective.injOn).map f = B := by
  obtain ⟨A, _, hA⟩ := Finset.subset_map_iff.mp hB
  rw [hA, Finset.preimage_map]

/-- Map every block of a finite partition through the index embedding. -/
private def finpartitionMap (f : ι ↪ κ) {t : Finset ι} (P : Finpartition t) :
    Finpartition (t.map f) :=
  Finpartition.ofExistsUnique (P.parts.map (blockMapEmbedding f))
    (by
      intro B hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
      exact Finset.map_subset_map.mpr (P.subset hA))
    (by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨A, ⟨hA, haA⟩, huniq⟩ := P.existsUnique_mem ha
      refine ⟨A.map f, ⟨Finset.mem_map_of_mem (blockMapEmbedding f) hA,
        Finset.mem_map_of_mem f haA⟩, ?_⟩
      intro B hB
      obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp hB.1
      have hCA : C = A := huniq C ⟨hC, (Finset.mem_map' f).mp hB.2⟩
      exact congrArg (fun D : Finset ι => D.map f) hCA)
    (by
      intro h
      obtain ⟨A, hA, hAempty⟩ := Finset.mem_map.mp h
      have hmap : A.map f = ∅ := hAempty
      exact P.ne_empty hA (Finset.map_eq_empty.mp hmap))

private theorem finpartitionMap_parts (f : ι ↪ κ) {t : Finset ι}
    (P : Finpartition t) :
    (finpartitionMap f P).parts = P.parts.map (blockMapEmbedding f) := rfl

/-- Pull every block of a partition of the image set back to the original set. -/
private def finpartitionPullback (f : ι ↪ κ) {t : Finset ι}
    (P : Finpartition (t.map f)) : Finpartition t :=
  Finpartition.ofExistsUnique
    (P.parts.image (fun B => B.preimage f f.injective.injOn))
    (by
      intro B hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      exact Finset.preimage_subset (P.subset hA))
    (by
      intro a ha
      obtain ⟨A, ⟨hA, haA⟩, huniq⟩ :=
        P.existsUnique_mem (Finset.mem_map_of_mem f ha)
      refine ⟨A.preimage f f.injective.injOn,
        ⟨Finset.mem_image.mpr ⟨A, hA, rfl⟩, Finset.mem_preimage.mpr haA⟩, ?_⟩
      intro B hB
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB.1
      have hCA : C = A := huniq C ⟨hC, Finset.mem_preimage.mp hB.2⟩
      exact congrArg (fun D : Finset κ => D.preimage f f.injective.injOn) hCA)
    (by
      intro h
      obtain ⟨A, hA, hAempty⟩ := Finset.mem_image.mp h
      have hmap := map_preimage_of_subset f (P.subset hA)
      have hAeq : A = ∅ := by
        simpa only [hAempty, Finset.map_empty] using hmap.symm
      exact P.ne_empty hA hAeq)

private theorem finpartitionMap_injective (f : ι ↪ κ) {t : Finset ι} :
    Function.Injective (finpartitionMap f : Finpartition t → Finpartition (t.map f)) := by
  intro P Q h
  apply Finpartition.ext
  apply Finset.map_injective (blockMapEmbedding f)
  exact congrArg Finpartition.parts h

private theorem finpartitionMap_pullback (f : ι ↪ κ) {t : Finset ι}
    (P : Finpartition (t.map f)) :
    finpartitionMap f (finpartitionPullback f P) = P := by
  apply Finpartition.ext
  change
    (P.parts.image (fun B => B.preimage f f.injective.injOn)).map
      (blockMapEmbedding f) = P.parts
  ext B
  constructor
  · intro hB
    obtain ⟨A, hA, hAB⟩ := Finset.mem_map.mp hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
    have hCB : C = B := (map_preimage_of_subset f (P.subset hC)).symm.trans hAB
    exact hCB ▸ hC
  · intro hB
    refine Finset.mem_map.mpr ⟨B.preimage f f.injective.injOn,
      Finset.mem_image.mpr ⟨B, hB, rfl⟩, ?_⟩
    exact map_preimage_of_subset f (P.subset hB)

/-- An injective relabeling gives a genuine bijection of set partitions. -/
private def finpartitionMapEquiv (f : ι ↪ κ) (t : Finset ι) :
    Finpartition t ≃ Finpartition (t.map f) where
  toFun := finpartitionMap f
  invFun := finpartitionPullback f
  left_inv P := finpartitionMap_injective f (finpartitionMap_pullback f (finpartitionMap f P))
  right_inv := finpartitionMap_pullback f

private theorem partitionProduct_finpartitionMap [CommMonoid R]
    (w : Finset κ → R) (f : ι ↪ κ) {t : Finset ι} (P : Finpartition t) :
    partitionProduct w (finpartitionMap f P) =
      partitionProduct (fun B => w (B.map f)) P := by
  unfold partitionProduct
  rw [finpartitionMap_parts, Finset.prod_map]
  rfl

/-- Partition sums commute with any injective relabeling of the marked indices. -/
theorem partitionSum_map [CommSemiring R] (w : Finset κ → R)
    (f : ι ↪ κ) (t : Finset ι) :
    partitionSum (fun B => w (B.map f)) t = partitionSum w (t.map f) := by
  unfold partitionSum
  apply Fintype.sum_equiv (finpartitionMapEquiv f t)
  intro P
  exact (partitionProduct_finpartitionMap w f P).symm

/-- Cumulants depend only on the nonempty moments; the empty moment is unused. -/
theorem jointCumulant_congr_nonempty [CommRing R]
    (moment₁ moment₂ : Finset ι → R)
    (hmoment : ∀ t : Finset ι, t.Nonempty → moment₁ t = moment₂ t) :
    jointCumulant moment₁ = jointCumulant moment₂ := by
  funext t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases ht : t.Nonempty
    · rw [jointCumulant_recursion moment₁ ht, jointCumulant_recursion moment₂ ht,
        hmoment t ht]
      congr 1
      apply Fintype.sum_congr
      intro P
      unfold partitionProduct
      apply Finset.prod_congr rfl
      intro B hB
      exact ih B (ssubset_of_mem_parts_of_ne_indiscrete ht P.1 P.2 hB)
    · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst t
      simp

/-- The recursively constructed cumulants commute with injective relabeling.
This includes the empty set and does not require the empty moment to be one. -/
theorem jointCumulant_map [CommRing R] (moment : Finset κ → R)
    (f : ι ↪ κ) (t : Finset ι) :
    jointCumulant (fun B => moment (B.map f)) t =
      jointCumulant moment (t.map f) := by
  by_cases ht : t.Nonempty
  · let w : Finset ι → R := fun B => jointCumulant moment (B.map f)
    have hmoment : ∀ B : Finset ι, B.Nonempty →
        moment (B.map f) = partitionSum w B := by
      intro B hB
      change moment (B.map f) =
        partitionSum (fun A => jointCumulant moment (A.map f)) B
      rw [partitionSum_map]
      apply jointCumulant_partitionSum_nonempty
      obtain ⟨a, ha⟩ := hB
      exact ⟨f a, Finset.mem_map_of_mem f ha⟩
    calc
      jointCumulant (fun B => moment (B.map f)) t =
          jointCumulant (partitionSum w) t :=
        congrFun (jointCumulant_congr_nonempty _ _ hmoment) t
      _ = w t := jointCumulant_partitionSum_eq w t ht
      _ = jointCumulant moment (t.map f) := rfl
  · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    subst t
    simp

end

end GinibreProducts.Cumulants
