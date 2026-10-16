import GinibreProducts.Ribbon.PositiveTraceCodedCorners
import GinibreProducts.Decorations.LiteralOpenChainCounting

/-!
# Actual forests of one independently coded positive edge

The code supplies its literal ordered interior corners and one retained
corner on each side. Both phases are zero. The block comparison changes
only append parentheses, so every contour and allocation is retained.
The direct branch has its unique unit middle choice.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.PositiveTraceCodedEdgeForests
noncomputable section
attribute [local instance] Classical.propDecidable

open Decorations Decorations.LiteralOpenChainCounting
open PositiveTracePlanCoding CornerFactors

variable {K : ℕ}

def directEdgeData (x y : Fin (K + 1)) (a b : Bool)
    (data : DirectChainData K x y a b) (c : Bool → LiteralRetainedCorner K) :
    LiteralDirectEdgeData K where
  word := data.val
  corner0 := c false
  corner1 := c true

def blockEdgeData (x y : Fin (K + 1)) (a b : Bool)
    (data : BlockData K x y a b) (c : Bool → LiteralRetainedCorner K) :
    LiteralBlockEdgeData K where
  leftColor := x
  rightColor := y
  leftEnd := data.1.val
  rightEnd := data.2.val
  corner0 := c false
  corner1 := c true

/-- The literal direct series or the full unsplit block series. -/
def edgeDataSeries (x y : Fin (K + 1)) (a b : Bool) :
    (mode : Bool) → MixedEdgeData K x y a b mode →
      (Bool → LiteralRetainedCorner K) → BivariateSeries ℝ
  | true, data, c => (directEdgeData x y a b data c).series
  | false, data, c => (blockEdgeData x y a b data c).fullSeries

variable [NeZero K]

/-- Separate actual contour matchings and allocations on both ordered sides. -/
abbrev fixedEdgeForests (x y : Fin (K + 1)) (a b : Bool) (mode : Bool)
    (data : MixedEdgeData K x y a b mode)
    (middle : MiddleChoice x y a b mode data) (c : Bool → LiteralRetainedCorner K)
    (N M : ℕ) :=
  ActualTwoSideForests K
    (edgeSideCorners x y a b mode data middle (fun side => (c side).corner) false)
    (edgeSideCorners x y a b mode data middle (fun side => (c side).corner) true)
    (fun _ => 0) (fun _ => 0) N M

/-- Every genuine middle chain remains in the carrier. -/
abbrev fullEdgeForests (x y : Fin (K + 1)) (a b : Bool) (mode : Bool)
    (data : MixedEdgeData K x y a b mode) (c : Bool → LiteralRetainedCorner K)
    (N M : ℕ) :=
  Sigma fun middle : MiddleChoice x y a b mode data =>
    fixedEdgeForests x y a b mode data middle c N M

instance finiteFixedEdgeForests (x y : Fin (K + 1)) (a b : Bool) (mode : Bool)
    (data : MixedEdgeData K x y a b mode)
    (middle : MiddleChoice x y a b mode data) (c : Bool → LiteralRetainedCorner K)
    (N M : ℕ) : Finite (fixedEdgeForests x y a b mode data middle c N M) := by
  unfold fixedEdgeForests
  infer_instance

/-- Parentheses are the only difference in the block forest lists. -/
theorem fixedBlockForests_eq (x y : Fin (K + 1)) (a b : Bool)
    (data : BlockData K x y a b) (middle : MiddleChoice x y a b false data)
    (c : Bool → LiteralRetainedCorner K) (N M : ℕ) :
    fixedEdgeForests x y a b false data middle c N M =
      literalBlockFixedForests K (blockEdgeData x y a b data c)
        (fun _ _ _ => 0) middle N M := by
  apply congrArg₂ (fun cs ds : List Corner =>
    ActualTwoSideForests K cs ds (fun _ => 0) (fun _ => 0) N M)
  all_goals
    simp [edgeSideCorners, edgeInteriorCorners_block, openChainForestList,
      literalBlockBefore, literalBlockAfter, blockEdgeData, LiteralBlockEdgeData.sideCorner,
      List.append_assoc]

def fixedBlockForestsEquiv (x y : Fin (K + 1)) (a b : Bool)
    (data : BlockData K x y a b) (middle : MiddleChoice x y a b false data)
    (c : Bool → LiteralRetainedCorner K) (N M : ℕ) :
    fixedEdgeForests x y a b false data middle c N M ≃
      literalBlockFixedForests K (blockEdgeData x y a b data c)
        (fun _ _ _ => 0) middle N M :=
  Equiv.cast (fixedBlockForests_eq x y a b data middle c N M)

/-- The direct code retains exactly the same original corner list. -/
theorem fixedDirectForests_eq (x y : Fin (K + 1)) (a b : Bool)
    (data : DirectChainData K x y a b) (middle : MiddleChoice x y a b true data)
    (c : Bool → LiteralRetainedCorner K) (N M : ℕ) :
    fixedEdgeForests x y a b true data middle c N M =
      literalDirectForests K (directEdgeData x y a b data c) (fun _ _ => 0) N M := by
  rfl

def fixedDirectForestsEquiv (x y : Fin (K + 1)) (a b : Bool)
    (data : DirectChainData K x y a b) (middle : MiddleChoice x y a b true data)
    (c : Bool → LiteralRetainedCorner K) (N M : ℕ) :
    fixedEdgeForests x y a b true data middle c N M ≃
      literalDirectForests K (directEdgeData x y a b data c) (fun _ _ => 0) N M :=
  Equiv.cast (fixedDirectForests_eq x y a b data middle c N M)

def fullBlockForestsEquiv (x y : Fin (K + 1)) (a b : Bool)
    (data : BlockData K x y a b) (c : Bool → LiteralRetainedCorner K) (N M : ℕ) :
    fullEdgeForests x y a b false data c N M ≃
      literalBlockFullForests K (blockEdgeData x y a b data c) (fun _ _ _ => 0) N M :=
  Equiv.sigmaCongrRight (fun middle => fixedBlockForestsEquiv x y a b data middle c N M)

def fullDirectForestsEquiv (x y : Fin (K + 1)) (a b : Bool)
    (data : DirectChainData K x y a b) (c : Bool → LiteralRetainedCorner K) (N M : ℕ) :
    fullEdgeForests x y a b true data c N M ≃
      literalDirectForests K (directEdgeData x y a b data c) (fun _ _ => 0) N M where
  toFun F := fixedDirectForestsEquiv x y a b data F.1 c N M F.2
  invFun F := ⟨PUnit.unit, (fixedDirectForestsEquiv x y a b data PUnit.unit c N M).symm F⟩
  left_inv F := by
    rcases F with ⟨middle, T⟩
    cases middle
    apply Sigma.ext rfl
    exact heq_of_eq ((fixedDirectForestsEquiv x y a b data PUnit.unit c N M).symm_apply_apply T)
  right_inv F := (fixedDirectForestsEquiv x y a b data PUnit.unit c N M).apply_symm_apply F

instance finiteFullEdgeForests (x y : Fin (K + 1)) (a b : Bool) (mode : Bool)
    (data : MixedEdgeData K x y a b mode) (c : Bool → LiteralRetainedCorner K)
    (N M : ℕ) : Finite (fullEdgeForests x y a b mode data c N M) := by
  cases mode with
  | false =>
      exact Finite.of_injective (fullBlockForestsEquiv x y a b data c N M)
        (fullBlockForestsEquiv x y a b data c N M).injective
  | true =>
      exact Finite.of_injective (fullDirectForestsEquiv x y a b data c N M)
        (fullDirectForestsEquiv x y a b data c N M).injective

noncomputable instance fintypeFullEdgeForests (x y : Fin (K + 1)) (a b : Bool) (mode : Bool)
    (data : MixedEdgeData K x y a b mode) (c : Bool → LiteralRetainedCorner K)
    (N M : ℕ) : Fintype (fullEdgeForests x y a b mode data c N M) := Fintype.ofFinite _

/-- The finite full forest carrier has exactly the unsplit edge coefficient. -/
theorem cast_natCard_fullEdgeForests (x y : Fin (K + 1)) (a b : Bool) (mode : Bool)
    (data : MixedEdgeData K x y a b mode) (c : Bool → LiteralRetainedCorner K)
    (hc0 : Admissible K (c false).corner) (hc1 : Admissible K (c true).corner)
    (N M : ℕ) :
    (Nat.card (fullEdgeForests x y a b mode data c N M) : ℝ) =
      bivariateCoeff N M (edgeDataSeries x y a b mode data c) := by
  cases mode with
  | false =>
      rw [Nat.card_congr (fullBlockForestsEquiv x y a b data c N M)]
      exact cast_natCard_literalBlockFullForests K (blockEdgeData x y a b data c)
        (fun _ _ _ => 0) hc0 hc1 N M
  | true =>
      rw [Nat.card_congr (fullDirectForestsEquiv x y a b data c N M)]
      exact cast_natCard_literalDirectForests K (directEdgeData x y a b data c)
        (fun _ _ => 0) hc0 hc1 N M

end
end GinibreProducts.Ribbon.PositiveTraceCodedEdgeForests
