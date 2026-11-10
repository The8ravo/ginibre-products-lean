import GinibreProducts.Cumulants.Finite
import GinibreProducts.Cumulants.FaceConnectivity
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
  rw [← Fintype.prod_sigma']
  symm
  apply Fintype.prod_equiv (faceSlotsEquiv (S := S) P).symm
  rintro ⟨B, x⟩
  simp only [assembleDecoratedMatching, faceSlotsEquiv_symm_apply,
    glueMatching_partner_blockEmbedding, totalSlot_blockEmbedding, labelledSlot_assembled_block]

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
  rw [← Fintype.prod_sigma']
  symm
  apply Fintype.prod_equiv P.equivSigmaParts.symm
  rintro ⟨B, i⟩
  exact congrArg (faceWeight i.1) (faceLabelsEquiv_symm_apply_block P l B i).symm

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
  classical
  let e := decoratedDecompositionEquiv S L t
  unfold weightedDecoratedMatchingMoment partitionSum
  rw [← Fintype.sum_equiv e.symm
    (fun A => weightedDecoratedMatchingWeight faceWeight edgeWeight (e.symm A))
    (weightedDecoratedMatchingWeight faceWeight edgeWeight) (fun _ => rfl), Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro P
  simp only [e, decoratedDecompositionEquiv_symm_apply, weightedDecoratedMatchingWeight_assemble]
  rw [partitionProduct, ← Finset.prod_attach P.parts]
  exact (Fintype.prod_sum (fun (B : P.parts) (D : ConnectedDecoratedMatching S L B.1) =>
    weightedDecoratedMatchingWeight faceWeight edgeWeight (forgetConnectedDecoration D))).symm


end

end GinibreProducts.Cumulants.PairingComponents
