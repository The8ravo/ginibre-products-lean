import GinibreProducts.Ribbon.PositiveTraceEndpointCorners
import GinibreProducts.Ribbon.PositiveTracePlanCoding
import GinibreProducts.Decorations.GraphCoefficientEnvelope

/-!
# Literal corner lists under the independent plan coding

The complete positive edge word determines its ordered internal corners.
The finite graph decoration also keeps the individually derived outward
signs, so its assigned retained corner agrees at every original incidence.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.PositiveTracePlanCoding
noncomputable section

open Decorations LiteralOpenChainCoding CornerFactors OpenChainCornerLists OpenChainBlocks

def edgeInteriorCorners {K : ℕ} (x y : Fin (K + 1)) (a b : Bool)
    (mode : Bool) (d : MixedEdgeData K x y a b mode) (middle : MiddleChoice x y a b mode d) :
    List Corner :=
  endpointDataCorners ((edgeModeEquiv x y a b).symm ⟨mode, d, middle⟩)

@[simp] theorem edgeInteriorCorners_direct {K : ℕ} (x y : Fin (K + 1)) (a b : Bool)
    (d : DirectChainData K x y a b) (middle : MiddleChoice x y a b true d) :
    edgeInteriorCorners x y a b true d middle = directWordCorners d.val := rfl

@[simp] theorem edgeInteriorCorners_block {K : ℕ} (x y : Fin (K + 1)) (a b : Bool)
    (d : BlockData K x y a b) (middle : MiddleChoice x y a b false d) :
    edgeInteriorCorners x y a b false d middle =
      endChainCorners d.1.val ++ middle.corners ++ (endChainCorners d.2.val).reverse := rfl

def edgeSideCorners {K : ℕ} (x y : Fin (K + 1)) (a b : Bool)
    (mode : Bool) (d : MixedEdgeData K x y a b mode) (middle : MiddleChoice x y a b mode d)
    (retained : Bool → Corner) (side : Bool) : List Corner :=
  edgeInteriorCorners x y a b mode d middle ++ [retained side]

def codedInternalCorners {Dart : Type} {P : VertexPresentation.Data Dart} {K : ℕ}
    (d : CodedData P K) (e : P.Pair) : List Corner := endpointDataCorners (codedEdge d e)

theorem codedInternalCorners_eq_edgeInterior {Dart : Type}
    {P : VertexPresentation.Data Dart} {K : ℕ} (d : CodedData P K) (e : P.Pair) :
    codedInternalCorners d e =
      edgeInteriorCorners (mixedGraphEndpointColor P d.2.1.1 e false)
        (mixedGraphEndpointColor P d.2.1.1 e true)
        (d.2.1.2.1 (P.pairEndpoint e false)) (d.2.1.2.1 (P.pairEndpoint e true))
        (d.1 e) (d.2.1.2.2 e) (d.2.2 e) := rfl

theorem actualCorners_codedEdgePath {Dart : Type}
    {P : VertexPresentation.Data Dart} {K : ℕ} (d : CodedData P K) (e : P.Pair) :
    actualCorners (codedEdgePath d e).2.val = codedInternalCorners d e :=
  actualCorners_decode_endpointData (codedEdge d e)

theorem actualCorners_edgePath_encode {Dart : Type} (P : VertexPresentation.Data Dart)
    (K : ℕ) (D : EdgeSubdivisionColors.Plan P K) (e : P.Pair) :
    actualCorners (D.word e).val = codedInternalCorners (planCodingEquiv P K D) e := by
  have h := congrArg
    (fun p : (Σ L : {L : ℕ // 0 < L}, UnitWords K L.val) => actualCorners p.2.val)
    (planCodingEquiv_codedEdgePath P K D e)
  exact h.symm.trans (actualCorners_codedEdgePath (planCodingEquiv P K D) e)

variable {Dart : Type} (P : VertexPresentation.Data Dart)
    (cornerOwner : P.Pair × Bool ≃ Dart) (K : ℕ)

def codedSideCorners (d : CodedData P K) (e : P.Pair) (side : Bool) : List Corner :=
  codedInternalCorners d e ++
    [(graphLiteralCorner P d.2.1.1 d.2.1.2.1 (cornerOwner (e, side))).corner]

theorem codedSideCorners_eq_edgeSideCorners (d : CodedData P K) (e : P.Pair) (side : Bool) :
    codedSideCorners P cornerOwner K d e side =
      edgeSideCorners (mixedGraphEndpointColor P d.2.1.1 e false)
        (mixedGraphEndpointColor P d.2.1.1 e true)
        (d.2.1.2.1 (P.pairEndpoint e false)) (d.2.1.2.1 (P.pairEndpoint e true))
        (d.1 e) (d.2.1.2.2 e) (d.2.2 e)
        (fun b => (graphLiteralCorner P d.2.1.1 d.2.1.2.1 (cornerOwner (e, b))).corner) side := rfl

/-- Both signs and the whole word are recovered at each original side. -/
theorem codedSideCorners_encode (D : EdgeSubdivisionColors.Plan P K) (p : P.Pair × Bool) :
    codedSideCorners P cornerOwner K (planCodingEquiv P K D) p.1 p.2 =
      actualCorners (D.word p.1).val ++
        [(graphLiteralCorner P D.colors D.outwardSign (cornerOwner p)).corner] := by
  unfold codedSideCorners
  rw [← actualCorners_edgePath_encode P K D p.1]
  apply congrArg (fun c : Corner => actualCorners (D.word p.1).val ++ [c])
  exact congrArg₂ (fun colors sign =>
    (graphLiteralCorner P colors sign (cornerOwner p)).corner)
    (planCodingEquiv_colors P K D) (planCodingEquiv_sign P K D)

theorem codedSideCorners_decode (d : CodedData P K) (p : P.Pair × Bool) :
    codedSideCorners P cornerOwner K d p.1 p.2 =
      actualCorners (((planCodingEquiv P K).symm d).word p.1).val ++
        [(graphLiteralCorner P ((planCodingEquiv P K).symm d).colors
          ((planCodingEquiv P K).symm d).outwardSign (cornerOwner p)).corner] := by
  have h := codedSideCorners_encode P cornerOwner K ((planCodingEquiv P K).symm d) p
  rw [(planCodingEquiv P K).apply_symm_apply] at h
  exact h

end
end GinibreProducts.Ribbon.PositiveTracePlanCoding
