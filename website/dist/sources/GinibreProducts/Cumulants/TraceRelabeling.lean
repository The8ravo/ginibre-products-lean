import GinibreProducts.Cumulants.TraceCumulants
import GinibreProducts.Cumulants.Relabeling

/-!
# Relabeling selected actual Gaussian traces

The selected moments are integrals of the actual normalized matrix traces.
Their relabeling identity follows from reindexing the finite product inside
that integral.  Generic finite cumulant naturality then identifies a selected
block with a full family indexed by its cardinality.
-/

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace GinibreProducts.Cumulants

open GinibreProducts.Probability

noncomputable section

/-- The literal embedding of a cardinality-indexed enumeration of a selected block. -/
def traceSubsetEmbedding {s : ℕ} (B : Finset (Fin s))
    (e : Fin B.card ≃ B) : Fin B.card ↪ Fin s where
  toFun a := (e a).1
  inj' := fun _ _ h => e.injective (Subtype.ext h)

@[simp] theorem traceSubsetEmbedding_apply {s : ℕ} (B : Finset (Fin s))
    (e : Fin B.card ≃ B) (a : Fin B.card) :
    traceSubsetEmbedding B e a = (e a).1 := rfl

/-- Enumerating every new index recovers exactly the selected original block. -/
@[simp] theorem map_univ_traceSubsetEmbedding {s : ℕ} (B : Finset (Fin s))
    (e : Fin B.card ≃ B) :
    (Finset.univ : Finset (Fin B.card)).map (traceSubsetEmbedding B e) = B := by
  classical
  ext j
  constructor
  · intro hj
    rcases Finset.mem_map.mp hj with ⟨a, _, rfl⟩
    exact (e a).2
  · intro hj
    refine Finset.mem_map.mpr ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)

/-- The enumerated total degree is exactly the sum over the selected block. -/
theorem sum_traceSubset_relabeling {s : ℕ} (n : Fin s → ℕ)
    (B : Finset (Fin s)) (e : Fin B.card ≃ B) :
    (∑ a : Fin B.card, n (e a).1) = ∑ j ∈ B, n j := by
  calc
    (∑ a : Fin B.card, n (e a).1) = ∑ j : B, n j.1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ j ∈ B, n j := Finset.sum_coe_sort B n

/-- Positive degrees on a selected block remain positive after enumeration. -/
theorem traceSubset_relabeling_pos {s : ℕ} (n : Fin s → ℕ)
    (B : Finset (Fin s)) (e : Fin B.card ≃ B)
    (hn : ∀ j ∈ B, 0 < n j) : ∀ a : Fin B.card, 0 < n (e a).1 :=
  fun a => hn (e a).1 (e a).2

/-- Injective relabeling preserves the actual Gaussian integral of any selected
product of normalized traces. -/
theorem traceSubsetMoment_map {r s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (f : Fin r ↪ Fin s) (t : Finset (Fin r)) :
    traceSubsetMoment N K (fun a => n (f a)) t =
      traceSubsetMoment N K n (t.map f) := by
  unfold traceSubsetMoment
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    change (∏ j : t, normalizedTrace N K (n (f j.1)) ω) =
      ∏ j : t.map f, normalizedTrace N K (n j.1) ω
    calc
      (∏ j : t, normalizedTrace N K (n (f j.1)) ω) =
          ∏ j ∈ t, normalizedTrace N K (n (f j)) ω :=
        Finset.prod_coe_sort t (fun j => normalizedTrace N K (n (f j)) ω)
      _ = ∏ j ∈ t.map f, normalizedTrace N K (n j) ω :=
        (Finset.prod_map t f (fun j => normalizedTrace N K (n j) ω)).symm
      _ = ∏ j : t.map f, normalizedTrace N K (n j.1) ω :=
        (Finset.prod_coe_sort (t.map f) (fun j => normalizedTrace N K (n j) ω)).symm

/-- A selected actual moment is the full actual moment of its enumerated family. -/
theorem traceSubsetMoment_subset_relabeling {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (B : Finset (Fin s)) (e : Fin B.card ≃ B) :
    traceSubsetMoment N K n B =
      traceSubsetMoment N K (fun a => n (e a).1) Finset.univ := by
  simpa only [map_univ_traceSubsetEmbedding, traceSubsetEmbedding_apply] using
    (traceSubsetMoment_map N K n (traceSubsetEmbedding B e) Finset.univ).symm

/-- The selected actual moment also agrees with the original full-family
mixed-trace definition after enumerating the selected faces. -/
theorem traceSubsetMoment_subset_eq_mixedTraceMoment {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (B : Finset (Fin s)) (e : Fin B.card ≃ B) :
    traceSubsetMoment N K n B =
      mixedTraceMoment N K (fun a => n (e a).1) := by
  rw [traceSubsetMoment_subset_relabeling N K n B e,
    traceSubsetMoment_univ_eq_mixedTraceMoment]

/-- Canonical cumulants inherit the proved relabeling identity of actual moments. -/
theorem jointCumulant_traceSubsetMoment_map {r s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (f : Fin r ↪ Fin s) (t : Finset (Fin r)) :
    jointCumulant (traceSubsetMoment N K (fun a => n (f a))) t =
      jointCumulant (traceSubsetMoment N K n) (t.map f) := by
  have hmoment : traceSubsetMoment N K (fun a => n (f a)) =
      fun u => traceSubsetMoment N K n (u.map f) := by
    funext u
    exact traceSubsetMoment_map N K n f u
  rw [hmoment]
  exact jointCumulant_map (traceSubsetMoment N K n) f t

/-- The cumulant of a selected block is the full cumulant of its enumerated
actual traces.  This identity includes the empty-block convention. -/
theorem jointCumulant_traceSubsetMoment_subset_relabeling {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (B : Finset (Fin s)) (e : Fin B.card ≃ B) :
    jointCumulant (traceSubsetMoment N K n) B =
      jointCumulant (traceSubsetMoment N K (fun a => n (e a).1)) Finset.univ := by
  simpa only [map_univ_traceSubsetEmbedding, traceSubsetEmbedding_apply] using
    (jointCumulant_traceSubsetMoment_map N K n
      (traceSubsetEmbedding B e) Finset.univ).symm

/-- The exact connected Wick sum for a nonempty selected block is the full
connected sum of the enumerated traces. -/
theorem traceConnectedSum_subset_relabeling {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (B : Finset (Fin s)) (e : Fin B.card ≃ B)
    (hB : B.Nonempty) :
    traceConnectedSum N K n B =
      traceConnectedSum N K (fun a => n (e a).1) Finset.univ := by
  have hfull : (Finset.univ : Finset (Fin B.card)).Nonempty := by
    rcases hB with ⟨j, hj⟩
    exact ⟨e.symm ⟨j, hj⟩, Finset.mem_univ _⟩
  calc
    traceConnectedSum N K n B = jointCumulant (traceSubsetMoment N K n) B :=
      (jointCumulant_traceSubsetMoment_eq_connectedSum N K n B hB).symm
    _ = jointCumulant (traceSubsetMoment N K (fun a => n (e a).1)) Finset.univ :=
      jointCumulant_traceSubsetMoment_subset_relabeling N K n B e
    _ = traceConnectedSum N K (fun a => n (e a).1) Finset.univ :=
      jointCumulant_traceSubsetMoment_eq_connectedSum N K _ Finset.univ hfull

end
end GinibreProducts.Cumulants
