import GinibreProducts.Cumulants.Finite
import GinibreProducts.Cumulants.FaceConnectivity
import GinibreProducts.Cumulants.MatchingWeights
import Mathlib.Logic.Equiv.Sum

/-!
# Perfect matchings decompose into connected face components

Unlike a generic component-assembly identity, the equivalences in this file
construct the decomposition and its inverse for actual fixed-point-free
involutions. The components are determined by paths of matching edges between
faces. Multiplicativity is proved for an explicit product with exactly one
edge factor per matched pair.

These are finite combinatorial statements. Applying them to Gaussian trace
expectations still requires the separate Wick expansion and trace indexing
identities.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Cumulants.PairingComponents

open GinibreProducts.Probability

noncomputable section

variable {ι : Type*} [DecidableEq ι] {S : ι → Type*} {t : Finset ι}

/-- Matchings whose actual matching-edge face relation is connected. -/
def ConnectedMatching (S : ι → Type*) (t : Finset ι) :=
  {M : PerfectMatching (FaceSlots S t) // Connected M}

instance connectedMatchingFintype [∀ i, Fintype (S i)] :
    Fintype (ConnectedMatching S t) :=
  Fintype.ofFinite {M : PerfectMatching (FaceSlots S t) // Connected M}

/-- The actual component partition allows restriction to any of its blocks. -/
private theorem respects_of_componentPartition_eq
    (P : Finpartition t) (M : PerfectMatching (FaceSlots S t))
    (hM : componentPartition M = P) : Respects P M := by
  rw [← hM]
  exact respects_componentPartition M

private theorem connected_restrict_of_componentPartition_eq
    (P : Finpartition t) (M : PerfectMatching (FaceSlots S t))
    (hM : componentPartition M = P) (B : P.parts) :
    Connected (restrictMatching P M (respects_of_componentPartition_eq P M hM) B) := by
  subst P
  exact connected_restrict_component M B

/-- For a fixed partition, the fiber of the component-partition map is exactly
a choice of one connected matching on every block. Both directions use the
actual partner maps; no component-decomposition assumption is supplied. -/
def componentFiberEquiv (P : Finpartition t) :
    {M : PerfectMatching (FaceSlots S t) // componentPartition M = P} ≃
      ∀ B : P.parts, ConnectedMatching S B.1 where
  toFun M B :=
    ⟨restrictMatching P M.1 (respects_of_componentPartition_eq P M.1 M.2) B,
      connected_restrict_of_componentPartition_eq P M.1 M.2 B⟩
  invFun A :=
    ⟨glueMatching P (fun B => (A B).1),
      componentPartition_glue_connected P (fun B => (A B).1) (fun B => (A B).2)⟩
  left_inv M := by
    apply Subtype.ext
    change glueMatching P
      (restrictMatching P M.1 (respects_of_componentPartition_eq P M.1 M.2)) = M.1
    exact glueMatching_restrictMatching P M.1 _
  right_inv A := by
    funext B
    apply Subtype.ext
    exact congrFun ((matchingAssemblyEquiv P).right_inv (fun B => (A B).1)) B

/-- Every matching has a unique partition of faces into components, together
with a connected matching on each block. -/
def connectedDecompositionEquiv (S : ι → Type*) (t : Finset ι) :
    PerfectMatching (FaceSlots S t) ≃
      Σ P : Finpartition t, ∀ B : P.parts, ConnectedMatching S B.1 :=
  (Equiv.sigmaFiberEquiv (componentPartition (S := S) (t := t))).symm.trans
    (Equiv.sigmaCongrRight componentFiberEquiv)

@[simp]
theorem connectedDecompositionEquiv_symm_apply
    (A : Σ P : Finpartition t, ∀ B : P.parts, ConnectedMatching S B.1) :
    (connectedDecompositionEquiv S t).symm A =
      glueMatching A.1 (fun B => (A.2 B).1) := rfl

variable {R : Type*} [CommSemiring R] [∀ i, Fintype (S i)]
    [LinearOrder (Sigma S)]

/-- The finite sum over all actual matchings on the selected faces. -/
def matchingMoment (edgeWeight : Sigma S → Sigma S → R) (t : Finset ι) : R :=
  ∑ M : PerfectMatching (FaceSlots S t), matchingWeight edgeWeight M

/-- The same one-factor-per-edge weight, summed over connected matchings. -/
def connectedMatchingSum (edgeWeight : Sigma S → Sigma S → R) (t : Finset ι) : R :=
  ∑ M : ConnectedMatching S t, matchingWeight edgeWeight M.1

/-- The moment partition identity for actual weighted perfect matchings.
It follows from a constructed bijection and proved edge-weight factorization. -/
theorem matchingMoment_eq_partitionSum
    (edgeWeight : Sigma S → Sigma S → R) (t : Finset ι) :
    matchingMoment edgeWeight t = partitionSum (connectedMatchingSum edgeWeight) t := by
  classical
  unfold matchingMoment
  calc
    (∑ M : PerfectMatching (FaceSlots S t), matchingWeight edgeWeight M) =
        ∑ A : Σ P : Finpartition t, ∀ B : P.parts, ConnectedMatching S B.1,
          matchingWeight edgeWeight ((connectedDecompositionEquiv S t).symm A) := by
      exact (Fintype.sum_equiv (connectedDecompositionEquiv S t).symm
        (fun A => matchingWeight edgeWeight ((connectedDecompositionEquiv S t).symm A))
        (fun M => matchingWeight edgeWeight M) (fun _ => rfl)).symm
    _ = ∑ P : Finpartition t,
        ∑ A : ∀ B : P.parts, ConnectedMatching S B.1,
          ∏ B : P.parts, matchingWeight edgeWeight (A B).1 := by
      rw [Fintype.sum_sigma]
      apply Fintype.sum_congr
      intro P
      apply Fintype.sum_congr
      intro A
      rw [connectedDecompositionEquiv_symm_apply, matchingWeight_glueMatching]
    _ = partitionSum (connectedMatchingSum edgeWeight) t := by
      exact sum_component_assemblies (ConnectedMatching S)
        (fun _ M => matchingWeight edgeWeight M.1) t

/-- Thus the finite matching moments satisfy the cumulant relation with the
actual connected matching sums. -/
theorem matchingMoment_satisfies_relation
    (edgeWeight : Sigma S → Sigma S → R) :
    SatisfiesMomentCumulantRelation (matchingMoment edgeWeight)
      (connectedMatchingSum edgeWeight) :=
  matchingMoment_eq_partitionSum edgeWeight

/-- The canonical cumulants of actual matching sums are exactly the connected
matching sums. There is no supplied decomposition or cancellation hypothesis. -/
theorem jointCumulant_matchingMoment_eq_connectedSum
    {R : Type*} [CommRing R]
    (edgeWeight : Sigma S → Sigma S → R) (t : Finset ι) (ht : t.Nonempty) :
    jointCumulant (matchingMoment edgeWeight) t = connectedMatchingSum edgeWeight t := by
  exact jointCumulant_eq_connectedWeight
    (matchingMoment_eq_partitionSum edgeWeight) t ht

end

end GinibreProducts.Cumulants.PairingComponents
