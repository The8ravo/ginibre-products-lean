import GinibreProducts.Decorations.LiteralOpenChainCoding

/-! # The complete internal corner list of an actual endpoint word code -/

set_option autoImplicit false

namespace GinibreProducts.Decorations.LiteralOpenChainCoding
noncomputable section

open Ribbon.OpenChainCornerLists

variable {K : ℕ} {x y : Fin (K + 1)} {a b : Bool}

/-- Both branches retain every internal occurrence in its original order. -/
def endpointDataCorners :
    DirectChainData K x y a b ⊕ ExteriorChainData K x y a b → List Ribbon.CornerFactors.Corner
  | .inl d => directWordCorners d.val
  | .inr d => exteriorChainCorners d

/-- Decoding the endpoint code recovers precisely its whole internal list. -/
theorem actualCorners_decode_endpointData
    (d : DirectChainData K x y a b ⊕ ExteriorChainData K x y a b) :
    actualCorners (((endpointWordsDataEquiv x y a b).symm d).val.2.val) =
      endpointDataCorners d := by
  cases d with
  | inl d =>
      let D := (endpointDirectEquiv x y a b).symm d
      change actualCorners (directCodeWord D.val).val.2 = directWordCorners d.val
      calc
        _ = directWordCorners (endpointDirectEquiv x y a b D).val :=
          actualCorners_endpointDirect D
        _ = _ := congrArg (fun q : DirectChainData K x y a b => directWordCorners q.val)
          ((endpointDirectEquiv x y a b).apply_symm_apply d)
  | inr d =>
      let D := (endpointExteriorEquiv x y a b).symm d
      change actualCorners (exteriorCodeWord D.val).val = exteriorChainCorners d
      calc
        _ = exteriorChainCorners (endpointExteriorEquiv x y a b D) :=
          actualCorners_endpointExterior D
        _ = _ := congrArg exteriorChainCorners
          ((endpointExteriorEquiv x y a b).apply_symm_apply d)

/-- Re-encoding an original word preserves its literal internal list. -/
theorem actualCorners_encode_endpointData (w : PositiveEndpointUnitWords K x y a b) :
    actualCorners w.val.2.val =
      endpointDataCorners (endpointWordsDataEquiv x y a b w) := by
  have h := actualCorners_decode_endpointData (endpointWordsDataEquiv x y a b w)
  rw [(endpointWordsDataEquiv x y a b).symm_apply_apply] at h
  exact h

end
end GinibreProducts.Decorations.LiteralOpenChainCoding
