import GinibreProducts.Cumulants.PairingComponents
import Mathlib.Logic.Equiv.Prod

/-!
# Independent face decorations and connected matching cumulants

An independent label is assigned to every face. Matching edges carry a kernel
of the labels and slots at their two endpoints. Actual restriction and assembly
of these labels extend the matching-component bijection, so the finite sums of
these explicit decorated weights satisfy the moment--cumulant identity.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Cumulants.PairingComponents

open GinibreProducts.Probability

noncomputable section

variable {ι : Type*} {S L : ι → Type*} {t : Finset ι}

/-- Labels chosen independently on the selected faces. -/
def FaceLabels (L : ι → Type*) (t : Finset ι) := ∀ i : t, L i.1

instance faceLabelsFintype [∀ i, Fintype (L i)] : Fintype (FaceLabels L t) := by
  classical
  exact inferInstanceAs (Fintype (∀ i : t, L i.1))

variable [DecidableEq ι]

/-- Restrict independent face labels to partition blocks, and assemble them back. -/
def faceLabelsEquiv (P : Finpartition t) :
    FaceLabels L t ≃ ∀ B : P.parts, FaceLabels L B.1 :=
  (Equiv.piCongrLeft' (fun i : t => L i.1) P.equivSigmaParts).trans
    (Equiv.piCurry (fun (B : P.parts) (i : B.1) => L i.1))

@[simp]
theorem faceLabelsEquiv_apply (P : Finpartition t) (l : FaceLabels L t)
    (B : P.parts) (i : B.1) :
    faceLabelsEquiv P l B i = l ⟨i.1, P.subset B.2 i.2⟩ := rfl

@[simp]
theorem faceLabelsEquiv_symm_apply_block (P : Finpartition t)
    (l : ∀ B : P.parts, FaceLabels L B.1) (B : P.parts) (i : B.1) :
    (faceLabelsEquiv P).symm l ⟨i.1, P.subset B.2 i.2⟩ = l B i := by
  exact congrFun (congrFun ((faceLabelsEquiv (L := L) P).apply_symm_apply l) B) i

/-- A perfect matching together with one independently chosen label per face. -/
def DecoratedMatching (S L : ι → Type*) (t : Finset ι) :=
  PerfectMatching (FaceSlots S t) × FaceLabels L t

/-- A decorated matching whose actual face graph is connected. -/
def ConnectedDecoratedMatching (S L : ι → Type*) (t : Finset ι) :=
  ConnectedMatching S t × FaceLabels L t

instance decoratedMatchingFintype [∀ i, Fintype (S i)] [∀ i, Fintype (L i)] :
    Fintype (DecoratedMatching S L t) :=
  inferInstanceAs (Fintype (PerfectMatching (FaceSlots S t) × FaceLabels L t))

instance connectedDecoratedMatchingFintype [∀ i, Fintype (S i)] [∀ i, Fintype (L i)] :
    Fintype (ConnectedDecoratedMatching S L t) :=
  inferInstanceAs (Fintype (ConnectedMatching S t × FaceLabels L t))

/-- Forget the proof of connectedness, keeping the matching and face labels. -/
def forgetConnectedDecoration (D : ConnectedDecoratedMatching S L t) :
    DecoratedMatching S L t := (D.1.1, D.2)

/-- Assemble the independently decorated matchings on partition blocks. -/
def assembleDecoratedMatching (P : Finpartition t)
    (A : ∀ B : P.parts, DecoratedMatching S L B.1) : DecoratedMatching S L t :=
  (glueMatching P (fun B => (A B).1),
    (faceLabelsEquiv P).symm (fun B => (A B).2))

/-- For a fixed partition, distribute labels and pair the two local families. -/
def decoratedFiberEquiv (P : Finpartition t) :
    (∀ B : P.parts, ConnectedMatching S B.1) × FaceLabels L t ≃
      ∀ B : P.parts, ConnectedDecoratedMatching S L B.1 :=
  (Equiv.prodCongr (Equiv.refl _) (faceLabelsEquiv P)).trans
    (Equiv.arrowProdEquivProdArrow P.parts
      (fun B => ConnectedMatching S B.1) (fun B => FaceLabels L B.1)).symm

/-- Actual matching components, with independent face labels restricted to each block. -/
def decoratedDecompositionEquiv (S L : ι → Type*) (t : Finset ι) :
    DecoratedMatching S L t ≃
      Σ P : Finpartition t, ∀ B : P.parts, ConnectedDecoratedMatching S L B.1 :=
  (Equiv.prodCongr (connectedDecompositionEquiv S t) (Equiv.refl (FaceLabels L t))).trans
    ((Equiv.sigmaProdDistrib (fun P : Finpartition t => ∀ B : P.parts,
      ConnectedMatching S B.1) (FaceLabels L t)).trans
      (Equiv.sigmaCongrRight (fun P => decoratedFiberEquiv (S := S) (L := L) P)))

@[simp]
theorem decoratedDecompositionEquiv_symm_apply
    (A : Σ P : Finpartition t, ∀ B : P.parts, ConnectedDecoratedMatching S L B.1) :
    (decoratedDecompositionEquiv S L t).symm A =
      assembleDecoratedMatching A.1 (fun B => forgetConnectedDecoration (A.2 B)) := rfl

/-- Both the face label and the original slot at an endpoint. -/
def labelledSlot (l : FaceLabels L t) (x : FaceSlots S t) :
    Sigma (fun i => L i × S i) := ⟨x.1.1, (l x.1, x.2)⟩

@[simp]
theorem labelledSlot_assembled_block (P : Finpartition t)
    (l : ∀ B : P.parts, FaceLabels L B.1) (B : P.parts) (x : FaceSlots S B.1) :
    labelledSlot ((faceLabelsEquiv P).symm l) (blockEmbedding P B x) =
      labelledSlot (l B) x := by
  change (⟨x.1.1,
    (((faceLabelsEquiv P).symm l) ⟨x.1.1, P.subset B.2 x.1.2⟩, x.2)⟩ :
      Sigma (fun i => L i × S i)) = _
  rw [faceLabelsEquiv_symm_apply_block]
  rfl

variable [∀ i, Fintype (S i)] [LinearOrder (Sigma S)]
    {R : Type*} [CommMonoid R]

/-- Exactly one kernel factor per edge, with the two endpoint decorations.

Representatives are selected by the fixed ambient order on the original slots,
so the representative of an edge is unchanged by restriction to its component.
-/
def decoratedMatchingWeight
    (edgeWeight : Sigma (fun i => L i × S i) → Sigma (fun i => L i × S i) → R)
    (D : DecoratedMatching S L t) : R :=
  ∏ x : FaceSlots S t,
    if totalSlot x < totalSlot (D.1.partner x) then
      edgeWeight (labelledSlot D.2 x) (labelledSlot D.2 (D.1.partner x)) else 1

/-- The explicit decorated edge product factors over assembled partition blocks. -/
theorem decoratedMatchingWeight_assemble (P : Finpartition t)
    (edgeWeight : Sigma (fun i => L i × S i) → Sigma (fun i => L i × S i) → R)
    (A : ∀ B : P.parts, DecoratedMatching S L B.1) :
    decoratedMatchingWeight edgeWeight (assembleDecoratedMatching P A) =
      ∏ B : P.parts, decoratedMatchingWeight edgeWeight (A B) := by
  classical
  unfold decoratedMatchingWeight
  change (∏ x : FaceSlots S t,
      if totalSlot x < totalSlot ((glueMatching P (fun B => (A B).1)).partner x) then
        edgeWeight
          (labelledSlot ((faceLabelsEquiv P).symm (fun B => (A B).2)) x)
          (labelledSlot ((faceLabelsEquiv P).symm (fun B => (A B).2))
            ((glueMatching P (fun B => (A B).1)).partner x)) else 1) = _
  calc
    _ = ∏ z : Σ B : P.parts, FaceSlots S B.1,
        if totalSlot ((faceSlotsEquiv P).symm z) <
            totalSlot ((glueMatching P (fun B => (A B).1)).partner
              ((faceSlotsEquiv P).symm z)) then
          edgeWeight
            (labelledSlot ((faceLabelsEquiv P).symm (fun B => (A B).2))
              ((faceSlotsEquiv P).symm z))
            (labelledSlot ((faceLabelsEquiv P).symm (fun B => (A B).2))
              ((glueMatching P (fun B => (A B).1)).partner
                ((faceSlotsEquiv P).symm z))) else 1 := by
      exact (Fintype.prod_equiv (faceSlotsEquiv (S := S) P).symm _ _
        (fun _ => rfl)).symm
    _ = ∏ B : P.parts, ∏ x : FaceSlots S B.1,
        if totalSlot x < totalSlot ((A B).1.partner x) then
          edgeWeight (labelledSlot (A B).2 x)
            (labelledSlot (A B).2 ((A B).1.partner x)) else 1 := by
      rw [Fintype.prod_sigma]
      apply Fintype.prod_congr
      intro B
      apply Fintype.prod_congr
      intro x
      rw [faceSlotsEquiv_symm_apply, glueMatching_partner_blockEmbedding]
      simp only [totalSlot_blockEmbedding, labelledSlot_assembled_block]

/-- A scalar factor determined independently by the label on each face. -/
def faceLabelWeight (faceWeight : ∀ i, L i → R) (l : FaceLabels L t) : R :=
  ∏ i : t, faceWeight i.1 (l i)

omit [∀ i, Fintype (S i)] [LinearOrder (Sigma S)] in
theorem faceLabelWeight_assemble (P : Finpartition t)
    (faceWeight : ∀ i, L i → R) (l : ∀ B : P.parts, FaceLabels L B.1) :
    faceLabelWeight faceWeight ((faceLabelsEquiv P).symm l) =
      ∏ B : P.parts, faceLabelWeight faceWeight (l B) := by
  classical
  unfold faceLabelWeight
  calc
    _ = ∏ z : Σ B : P.parts, B.1,
        faceWeight (P.equivSigmaParts.symm z).1
          (((faceLabelsEquiv P).symm l) (P.equivSigmaParts.symm z)) := by
      exact (Fintype.prod_equiv P.equivSigmaParts.symm _ _ (fun _ => rfl)).symm
    _ = ∏ B : P.parts, ∏ i : B.1, faceWeight i.1 (l B i) := by
      rw [Fintype.prod_sigma]
      apply Fintype.prod_congr
      intro B
      apply Fintype.prod_congr
      intro i
      change faceWeight i.1 (((faceLabelsEquiv P).symm l)
        ⟨i.1, P.subset B.2 i.2⟩) = _
      rw [faceLabelsEquiv_symm_apply_block]

/-- Include a face-local factor, such as trace normalization or a closing constraint. -/
def weightedDecoratedMatchingWeight
    (faceWeight : ∀ i, L i → R)
    (edgeWeight : Sigma (fun i => L i × S i) → Sigma (fun i => L i × S i) → R)
    (D : DecoratedMatching S L t) : R :=
  faceLabelWeight faceWeight D.2 * decoratedMatchingWeight edgeWeight D

theorem weightedDecoratedMatchingWeight_assemble (P : Finpartition t)
    (faceWeight : ∀ i, L i → R)
    (edgeWeight : Sigma (fun i => L i × S i) → Sigma (fun i => L i × S i) → R)
    (A : ∀ B : P.parts, DecoratedMatching S L B.1) :
    weightedDecoratedMatchingWeight faceWeight edgeWeight (assembleDecoratedMatching P A) =
      ∏ B : P.parts, weightedDecoratedMatchingWeight faceWeight edgeWeight (A B) := by
  classical
  unfold weightedDecoratedMatchingWeight
  change faceLabelWeight faceWeight ((faceLabelsEquiv P).symm (fun B => (A B).2)) *
    decoratedMatchingWeight edgeWeight (assembleDecoratedMatching P A) = _
  rw [faceLabelWeight_assemble, decoratedMatchingWeight_assemble, Finset.prod_mul_distrib]

variable [∀ i, Fintype (L i)]

omit [LinearOrder (Sigma S)] in
/-- Sum any explicitly multiplicative decorated weight using the constructed decomposition. -/
theorem sum_decoratedMatching_eq_partitionSum_of_assembly {R : Type*} [CommSemiring R]
    (weight : ∀ u : Finset ι, DecoratedMatching S L u → R)
    (hweight : ∀ (u : Finset ι) (P : Finpartition u)
      (A : ∀ B : P.parts, DecoratedMatching S L B.1),
      weight u (assembleDecoratedMatching P A) = ∏ B : P.parts, weight B.1 (A B))
    (t : Finset ι) :
    (∑ D : DecoratedMatching S L t, weight t D) =
      partitionSum (fun u => ∑ D : ConnectedDecoratedMatching S L u,
        weight u (forgetConnectedDecoration D)) t := by
  classical
  calc
    (∑ D : DecoratedMatching S L t, weight t D) =
        ∑ A : Σ P : Finpartition t, ∀ B : P.parts, ConnectedDecoratedMatching S L B.1,
          weight t ((decoratedDecompositionEquiv S L t).symm A) := by
      exact (Fintype.sum_equiv (decoratedDecompositionEquiv S L t).symm
        (fun A => weight t ((decoratedDecompositionEquiv S L t).symm A))
        (weight t) (fun _ => rfl)).symm
    _ = ∑ P : Finpartition t,
        ∑ A : ∀ B : P.parts, ConnectedDecoratedMatching S L B.1,
          ∏ B : P.parts, weight B.1 (forgetConnectedDecoration (A B)) := by
      rw [Fintype.sum_sigma]
      apply Fintype.sum_congr
      intro P
      apply Fintype.sum_congr
      intro A
      rw [decoratedDecompositionEquiv_symm_apply, hweight]
    _ = partitionSum (fun u => ∑ D : ConnectedDecoratedMatching S L u,
        weight u (forgetConnectedDecoration D)) t := by
      exact sum_component_assemblies (ConnectedDecoratedMatching S L)
        (fun u D => weight u (forgetConnectedDecoration D)) t

/-- The finite sum over actual decorated perfect matchings. -/
def decoratedMatchingMoment {R : Type*} [CommSemiring R]
    (edgeWeight : Sigma (fun i => L i × S i) → Sigma (fun i => L i × S i) → R)
    (t : Finset ι) : R :=
  ∑ D : DecoratedMatching S L t, decoratedMatchingWeight edgeWeight D

/-- The same explicit weight, summed over decorated connected matchings. -/
def connectedDecoratedMatchingSum {R : Type*} [CommSemiring R]
    (edgeWeight : Sigma (fun i => L i × S i) → Sigma (fun i => L i × S i) → R)
    (t : Finset ι) : R :=
  ∑ D : ConnectedDecoratedMatching S L t,
    decoratedMatchingWeight edgeWeight (forgetConnectedDecoration D)

/-- The moment partition identity, derived from actual decorated matchings. -/
theorem decoratedMatchingMoment_eq_partitionSum {R : Type*} [CommSemiring R]
    (edgeWeight : Sigma (fun i => L i × S i) → Sigma (fun i => L i × S i) → R)
    (t : Finset ι) :
    decoratedMatchingMoment edgeWeight t =
      partitionSum (connectedDecoratedMatchingSum edgeWeight) t := by
  classical
  unfold decoratedMatchingMoment
  calc
    (∑ D : DecoratedMatching S L t, decoratedMatchingWeight edgeWeight D) =
        ∑ A : Σ P : Finpartition t, ∀ B : P.parts, ConnectedDecoratedMatching S L B.1,
          decoratedMatchingWeight edgeWeight
            ((decoratedDecompositionEquiv S L t).symm A) := by
      exact (Fintype.sum_equiv (decoratedDecompositionEquiv S L t).symm
        (fun A => decoratedMatchingWeight edgeWeight
          ((decoratedDecompositionEquiv S L t).symm A))
        (fun D => decoratedMatchingWeight edgeWeight D) (fun _ => rfl)).symm
    _ = ∑ P : Finpartition t,
        ∑ A : ∀ B : P.parts, ConnectedDecoratedMatching S L B.1,
          ∏ B : P.parts, decoratedMatchingWeight edgeWeight
            (forgetConnectedDecoration (A B)) := by
      rw [Fintype.sum_sigma]
      apply Fintype.sum_congr
      intro P
      apply Fintype.sum_congr
      intro A
      rw [decoratedDecompositionEquiv_symm_apply, decoratedMatchingWeight_assemble]
    _ = partitionSum (connectedDecoratedMatchingSum edgeWeight) t := by
      exact sum_component_assemblies (ConnectedDecoratedMatching S L)
        (fun _ D => decoratedMatchingWeight edgeWeight (forgetConnectedDecoration D)) t

theorem decoratedMatchingMoment_satisfies_relation {R : Type*} [CommSemiring R]
    (edgeWeight : Sigma (fun i => L i × S i) → Sigma (fun i => L i × S i) → R) :
    SatisfiesMomentCumulantRelation (decoratedMatchingMoment edgeWeight)
      (connectedDecoratedMatchingSum edgeWeight) :=
  decoratedMatchingMoment_eq_partitionSum edgeWeight

/-- Actual decorated matching cumulants are exactly connected decorated sums. -/
theorem jointCumulant_decoratedMatchingMoment_eq_connectedSum
    {R : Type*} [CommRing R]
    (edgeWeight : Sigma (fun i => L i × S i) → Sigma (fun i => L i × S i) → R)
    (t : Finset ι) (ht : t.Nonempty) :
    jointCumulant (decoratedMatchingMoment edgeWeight) t =
      connectedDecoratedMatchingSum edgeWeight t := by
  exact jointCumulant_eq_connectedWeight
    (decoratedMatchingMoment_eq_partitionSum edgeWeight) t ht

/-- Decorated matching moments including arbitrary factors local to individual faces. -/
def weightedDecoratedMatchingMoment {R : Type*} [CommSemiring R]
    (faceWeight : ∀ i, L i → R)
    (edgeWeight : Sigma (fun i => L i × S i) → Sigma (fun i => L i × S i) → R)
    (t : Finset ι) : R :=
  ∑ D : DecoratedMatching S L t, weightedDecoratedMatchingWeight faceWeight edgeWeight D

/-- The corresponding connected sums, including the same face-local factors. -/
def weightedConnectedDecoratedMatchingSum {R : Type*} [CommSemiring R]
    (faceWeight : ∀ i, L i → R)
    (edgeWeight : Sigma (fun i => L i × S i) → Sigma (fun i => L i × S i) → R)
    (t : Finset ι) : R :=
  ∑ D : ConnectedDecoratedMatching S L t,
    weightedDecoratedMatchingWeight faceWeight edgeWeight (forgetConnectedDecoration D)

omit [DecidableEq ι] in
theorem weightedDecoratedMatchingMoment_eq_sum_labels_matchings
    {R : Type*} [CommSemiring R]
    (faceWeight : ∀ i, L i → R)
    (edgeWeight : Sigma (fun i => L i × S i) → Sigma (fun i => L i × S i) → R)
    (t : Finset ι) :
    weightedDecoratedMatchingMoment faceWeight edgeWeight t =
      ∑ l : FaceLabels L t, faceLabelWeight faceWeight l *
        ∑ M : PerfectMatching (FaceSlots S t), decoratedMatchingWeight edgeWeight (M, l) := by
  classical
  unfold weightedDecoratedMatchingMoment weightedDecoratedMatchingWeight
  change (∑ D : PerfectMatching (FaceSlots S t) × FaceLabels L t,
    faceLabelWeight faceWeight D.2 * decoratedMatchingWeight edgeWeight D) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Fintype.sum_congr
  intro l
  rw [Finset.mul_sum]

/-- Per-face normalization and closing constraints preserve the component expansion. -/
theorem weightedDecoratedMatchingMoment_eq_partitionSum {R : Type*} [CommSemiring R]
    (faceWeight : ∀ i, L i → R)
    (edgeWeight : Sigma (fun i => L i × S i) → Sigma (fun i => L i × S i) → R)
    (t : Finset ι) :
    weightedDecoratedMatchingMoment faceWeight edgeWeight t =
      partitionSum (weightedConnectedDecoratedMatchingSum faceWeight edgeWeight) t := by
  exact sum_decoratedMatching_eq_partitionSum_of_assembly
    (fun _ => weightedDecoratedMatchingWeight faceWeight edgeWeight)
    (fun _ P A => weightedDecoratedMatchingWeight_assemble P faceWeight edgeWeight A) t

theorem weightedDecoratedMatchingMoment_satisfies_relation {R : Type*} [CommSemiring R]
    (faceWeight : ∀ i, L i → R)
    (edgeWeight : Sigma (fun i => L i × S i) → Sigma (fun i => L i × S i) → R) :
    SatisfiesMomentCumulantRelation (weightedDecoratedMatchingMoment faceWeight edgeWeight)
      (weightedConnectedDecoratedMatchingSum faceWeight edgeWeight) :=
  weightedDecoratedMatchingMoment_eq_partitionSum faceWeight edgeWeight

/-- Cumulants, including arbitrary per-face factors, are actual connected sums. -/
theorem jointCumulant_weightedDecoratedMatchingMoment_eq_connectedSum
    {R : Type*} [CommRing R]
    (faceWeight : ∀ i, L i → R)
    (edgeWeight : Sigma (fun i => L i × S i) → Sigma (fun i => L i × S i) → R)
    (t : Finset ι) (ht : t.Nonempty) :
    jointCumulant (weightedDecoratedMatchingMoment faceWeight edgeWeight) t =
      weightedConnectedDecoratedMatchingSum faceWeight edgeWeight t := by
  exact jointCumulant_eq_connectedWeight
    (weightedDecoratedMatchingMoment_eq_partitionSum faceWeight edgeWeight) t ht

end

end GinibreProducts.Cumulants.PairingComponents
