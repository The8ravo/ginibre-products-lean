import GinibreProducts.Ribbon.TraceCorePruning
import GinibreProducts.Ribbon.CycleRibbonColors
import GinibreProducts.Ribbon.CycleReduction

/-!
# Actual zero-defect trace cores and their literal color blocks

The word is read along the original incidence walk, and its lower
occurrences are the actual lower vertices used by the corner-cut count.
The block decomposition is applied to this word through the proved
cut/glue equivalence. Its inverse recovers every original vertex color.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceCorePruning
noncomputable section
attribute [local instance] Classical.propDecidable

open TraceExpansion

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceCorePruning K n M)

def cycleLevel : D.core.map.Vertex → Fin (K + 1) :=
  D.transport.traceVertexLevel D.compatible

def cycleLevelNat (v : D.core.map.Vertex) : ℕ := (D.cycleLevel v).val

theorem cycle_degree_two (hdef : (traceGraph K n M).defect = 0) :
    ∀ v, D.core.graph.degree v = 2 :=
  D.core.graph.degree_eq_two_of_minDegree_two_of_defect_eq_zero
    D.min_degree (D.defect_eq.trans hdef)

def cycleVertexCount : ℕ := Fintype.card D.core.graph.Vertex

def cycleLowerCount : ℕ := Nat.card (D.core.map.LowerVertices D.cycleLevelNat)

theorem cycleVertexCount_pos (root : D.core.Flag) : 0 < D.cycleVertexCount :=
  D.core.map.degreeTwoCycle_vertexCard_pos root

theorem cycleLevel_unit (f : D.core.Flag) :
    (D.cycleLevel (Quotient.mk D.core.map.vertexSetoid f)).val + 1 =
        (D.cycleLevel (Quotient.mk D.core.map.vertexSetoid (D.core.map.r0 f))).val ∨
      (D.cycleLevel (Quotient.mk D.core.map.vertexSetoid (D.core.map.r0 f))).val + 1 =
        (D.cycleLevel (Quotient.mk D.core.map.vertexSetoid f)).val :=
  D.transport.traceVertexLevel_side_unit_step D.compatible f

theorem cycleLowerCount_pos (hdef : (traceGraph K n M).defect = 0)
    (root : D.core.Flag) : 0 < D.cycleLowerCount :=
  D.core.map.degreeTwoCycleLower_card_pos (D.cycle_degree_two hdef) D.connected
    root D.cycleLevel D.cycleLevel_unit

def rootedCycleWord (hdef : (traceGraph K n M).defect = 0)
    (root : D.core.orientation.StartFlag)
    (hroot : D.core.map.IsLowerVertex D.cycleLevelNat
      (Quotient.mk D.core.map.vertexSetoid root.val)) :
    CycleBlockWords.ActualRootedWords K D.cycleLowerCount D.cycleVertexCount :=
  D.core.map.degreeTwoCycleActualRootedWord (D.cycle_degree_two hdef) D.connected
    root.val D.cycleLevel D.cycleLevel_unit hroot

def cycleBlockEquiv (hdef : (traceGraph K n M).defect = 0)
    (root : D.core.orientation.StartFlag) :
    CycleBlockWords.ActualRootedWords K D.cycleLowerCount D.cycleVertexCount ≃
      CycleBlockWords.BlockList K D.cycleLowerCount D.cycleVertexCount := by
  letI : NeZero D.cycleVertexCount := ⟨Nat.ne_of_gt (D.cycleVertexCount_pos root.val)⟩
  letI : NeZero D.cycleLowerCount := ⟨Nat.ne_of_gt (D.cycleLowerCount_pos hdef root.val)⟩
  exact CycleBlockWords.actualRootedWordsEquivBlockList K D.cycleLowerCount D.cycleVertexCount

def cycleBlocks (hdef : (traceGraph K n M).defect = 0)
    (root : D.core.orientation.StartFlag)
    (hroot : D.core.map.IsLowerVertex D.cycleLevelNat
      (Quotient.mk D.core.map.vertexSetoid root.val)) :
    CycleBlockWords.BlockList K D.cycleLowerCount D.cycleVertexCount :=
  D.cycleBlockEquiv hdef root (D.rootedCycleWord hdef root hroot)

theorem cycleBlocks_word_recovery (hdef : (traceGraph K n M).defect = 0)
    (root : D.core.orientation.StartFlag)
    (hroot : D.core.map.IsLowerVertex D.cycleLevelNat
      (Quotient.mk D.core.map.vertexSetoid root.val)) :
    (D.cycleBlockEquiv hdef root).symm (D.cycleBlocks hdef root hroot) =
      D.rootedCycleWord hdef root hroot :=
  (D.cycleBlockEquiv hdef root).symm_apply_apply _

theorem cycleBlocks_colors_recovery (hdef : (traceGraph K n M).defect = 0)
    (root : D.core.orientation.StartFlag)
    (hroot : D.core.map.IsLowerVertex D.cycleLevelNat
      (Quotient.mk D.core.map.vertexSetoid root.val)) :
    ((D.cycleBlockEquiv hdef root).symm (D.cycleBlocks hdef root hroot)).val =
      D.core.map.degreeTwoCycleColors (D.cycle_degree_two hdef) D.connected
        root.val D.cycleLevel :=
  congrArg Subtype.val (D.cycleBlocks_word_recovery hdef root hroot)

theorem cycleLowerCuts_card (hdef : (traceGraph K n M).defect = 0) :
    Nat.card (D.core.map.LowerCornerCuts D.cycleLevelNat) = 2 * D.cycleLowerCount := by
  have h := D.core.map.card_lowerCornerCuts (D.cycle_degree_two hdef) D.cycleLevelNat
  simpa only [Fintype.card_eq_nat_card, cycleLowerCount] using h

theorem oneFaceCycleCuts_card (hdef : (traceGraph K n M).defect = 0)
    (e : D.core.map.Face ≃ PUnit.{1}) (face : D.core.map.Face) :
    Nat.card (D.core.map.LowerCornerCutsOnFace D.cycleLevelNat face) =
      2 * D.cycleLowerCount := by
  have h := D.core.map.card_oneFaceLowerCuts (D.cycle_degree_two hdef) e D.cycleLevelNat face
  simpa only [Fintype.card_eq_nat_card, cycleLowerCount] using h

theorem twoFaceCycleCuts_card (hdef : (traceGraph K n M).defect = 0)
    (e : D.core.map.Face ≃ Bool) (face : D.core.map.Face) :
    Nat.card (D.core.map.LowerCornerCutsOnFace D.cycleLevelNat face) =
      D.cycleLowerCount := by
  have h := D.core.map.card_twoFaceLowerCuts D.connected (D.cycle_degree_two hdef)
    e D.cycleLevelNat face
  simpa only [Fintype.card_eq_nat_card, cycleLowerCount] using h

end
end GinibreProducts.Ribbon.TraceCorePruning
