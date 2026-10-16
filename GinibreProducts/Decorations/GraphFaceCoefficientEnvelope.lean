import GinibreProducts.Decorations.GraphCoefficientEnvelope
import GinibreProducts.Limits.GraphConvolution

/-!
# The explicit finite coefficient array on literal face-side counts

The incidence equivalence keeps both occurrences of every edge distinct,
also on loops.  This module only reindexes the proved finite edge array.
The forest reconstruction must still identify that array with the
coefficient of the original decorated scheme.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section
attribute [local instance] Classical.propDecidable

variable {Dart Face : Type} [Fintype Dart] [Fintype Face] [DecidableEq Face]
    (P : Ribbon.VertexPresentation.Data Dart)
    [Fintype P.RotationOrbit] [Fintype P.Pair] [DecidableEq P.Pair]
    [Fintype (P.flagMap).Corner]
    (cornerOwner : P.Pair × Bool ≃ Dart)

local instance graphFaceCoefficientDartsFintype (v : P.RotationOrbit) :
    Fintype (P.DartsAt v) := Subtype.fintype _

/-- The exact reconstruction interface keeps the retained corner on the
same labelled face as its assigned side.  The numerical bound below only
needs the underlying equivalence, so it remains valid for every such owner. -/
structure FaceCompatibleCornerOwnership (d : Face → ℕ)
    (S : Estimates.SideIncidence (Edge := P.Pair) d)
    (labels : (P.flagMap).Face ≃ Face) where
  owner : P.Pair × Bool ≃ Dart
  face : ∀ p : P.Pair × Bool,
    labels ((P.flagMap).cornerFace (P.cornerEquiv.symm (owner p))) = (S.sides p).1

/-- The actual fixed regular-edge set, read as the Boolean edge mode. -/
def regularModeOfFinset (J : Finset P.Pair) : P.Pair → Bool :=
  fun e => decide (e ∈ J)

/-- The concrete coefficient array after the original side incidence
equivalence has placed all edge ends on their labelled faces. -/
def literalFaceCoefficient (K : ℕ) (d n : Face → ℕ)
    (S : Estimates.SideIncidence (Edge := P.Pair) d) (J : Finset P.Pair)
    (m : Estimates.LiteralSideCounts d n) : ℝ :=
  literalFixedRegularCoefficient P cornerOwner K (regularModeOfFinset P J)
    (fun p : P.Pair × Bool => m.val (S.sides p))
omit [Fintype Face] [DecidableEq Face] [Fintype P.flagMap.Corner] in

theorem literalFaceCoefficient_nonneg {K : ℕ} (hK : 0 < K)
    (d n : Face → ℕ) (S : Estimates.SideIncidence (Edge := P.Pair) d)
    (J : Finset P.Pair) (m : Estimates.LiteralSideCounts d n) :
    0 ≤ literalFaceCoefficient P cornerOwner K d n S J m :=
  literalFixedRegularCoefficient_nonneg P cornerOwner hK (regularModeOfFinset P J)
    (fun p : P.Pair × Bool => m.val (S.sides p))

omit [Fintype Face] [DecidableEq Face] [Fintype P.flagMap.Corner] in
/-- The empty regular-edge set gives exactly the all-singular array on
the same original face-side counts. -/
theorem literalFaceCoefficient_empty_regular (K : ℕ) (d n : Face → ℕ)
    (S : Estimates.SideIncidence (Edge := P.Pair) d)
    (m : Estimates.LiteralSideCounts d n) :
    literalFaceCoefficient P cornerOwner K d n S ∅ m =
      ∑ δ : MixedGraphDecoration P K (fun _ => false),
        ∏ e : P.Pair, bivariateWeightedTerm (rho K)
          ((graphLiteralBlock P cornerOwner δ.1 δ.2.1 e (δ.2.2 e)).multiplierSeries *
            bivariateFussPsi K)
          (m.val (S.sides (e, false)), m.val (S.sides (e, true))) := by
  have hmode : regularModeOfFinset P (∅ : Finset P.Pair) = fun _ => false := by
    funext e
    simp [regularModeOfFinset]
  unfold literalFaceCoefficient
  rw [hmode, literalFixedRegularCoefficient_zero_regular]
  apply Finset.sum_congr
  · ext δ
    simp only [Finset.mem_univ]
  · intro δ _
    apply Finset.prod_congr rfl
    intro e _
    rfl
omit [Fintype Dart] [Fintype Face] [DecidableEq Face] [Fintype P.RotationOrbit] [Fintype P.Pair] [Fintype P.flagMap.Corner] in

theorem graphLiteralEdgeKernel_eq_mixedGraphEdgeWeight {d : Face → ℕ}
    (S : Estimates.SideIncidence (Edge := P.Pair) d) (J : Finset P.Pair)
    (m : Estimates.FaceSide d → ℕ) (e : P.Pair) :
    graphLiteralEdgeKernel (regularModeOfFinset P J e)
      (m (S.sides (e, false))) (m (S.sides (e, true))) =
        Limits.mixedGraphEdgeWeight S J m e := by
  by_cases he : e ∈ J <;>
    simp [regularModeOfFinset, graphLiteralEdgeKernel, Limits.mixedGraphEdgeWeight, he]

omit [Fintype Face] [DecidableEq Face] in

/-- The full local envelope consumed by the marked face-lattice estimate,
for the concrete finite array and with no coefficient-envelope input. -/
theorem literalFaceCoefficient_bound {K : ℕ} (hK : 0 < K)
    (d n : Face → ℕ) (S : Estimates.SideIncidence (Edge := P.Pair) d)
    (J : Finset P.Pair)
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v))
    (m : Estimates.LiteralSideCounts d n) :
    literalFaceCoefficient P cornerOwner K d n S J m ≤
      (2 * literalGraphCoefficientConstant) ^ Fintype.card P.Pair *
        ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit) *
          ∏ e : P.Pair, Limits.mixedGraphEdgeWeight S J m.val e := by
  have h := literalFixedRegularCoefficient_bound P cornerOwner hK (regularModeOfFinset P J)
    hdeg (fun p : P.Pair × Bool => m.val (S.sides p))
  simp_rw [graphLiteralEdgeKernel_eq_mixedGraphEdgeWeight P S J m.val] at h
  simpa only [literalFaceCoefficient, Fintype.card_eq_nat_card] using h

omit [Fintype Face] [DecidableEq Face] in

/-- The same coefficient envelope with the face-preserving owner supplied
as part of the actual reconstruction data. -/
theorem literalFaceCoefficient_bound_of_faceOwnership {K : ℕ} (hK : 0 < K)
    (d n : Face → ℕ) (S : Estimates.SideIncidence (Edge := P.Pair) d)
    (labels : (P.flagMap).Face ≃ Face)
    (O : FaceCompatibleCornerOwnership P d S labels) (J : Finset P.Pair)
    (hdeg : ∀ v : P.RotationOrbit, 3 ≤ Fintype.card (P.DartsAt v))
    (m : Estimates.LiteralSideCounts d n) :
    literalFaceCoefficient P O.owner K d n S J m ≤
      (2 * literalGraphCoefficientConstant) ^ Fintype.card P.Pair *
        ((K : ℝ) + 1) ^ (Nat.card P.Pair - Fintype.card P.RotationOrbit) *
          ∏ e : P.Pair, Limits.mixedGraphEdgeWeight S J m.val e :=
  literalFaceCoefficient_bound P O.owner hK d n S J hdeg m

end
end GinibreProducts.Decorations
