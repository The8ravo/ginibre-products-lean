import GinibreProducts.Ribbon.TraceRetainedMarkedCore
import GinibreProducts.Ribbon.SuppressionSideIntervals
import GinibreProducts.Ribbon.ValleyFree
import GinibreProducts.Ribbon.FaceCircuits
import Mathlib.Data.Fin.Rev

/-!
# Literal colour words on the actual suppressed chains

The word follows the original pruned boundary from one retained start to
the next, including both exterior vertices.  Its raw-flag version reverses
these same positions when the prescribed face direction points toward the
chosen graph endpoint.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceRetainedMarkedCore
noncomputable section

open TraceExpansion ColorChain

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)}
    {hK : 0 < K} {hn : ∀ j, 0 < n j} (D : TraceRetainedMarkedCore K n M hK hn)

/-- The original trace level at an actual surviving flag. -/
def coreFlagLevel (f : D.pruning.core.Flag) : Fin (K + 1) :=
  D.pruning.transport.traceVertexLevel D.pruning.compatible
    (Quotient.mk D.pruning.core.map.vertexSetoid f)

@[simp] theorem coreFlagLevel_r1 (f : D.pruning.core.Flag) :
    D.coreFlagLevel (D.pruning.core.map.r1 f) = D.coreFlagLevel f := by
  exact (congrArg (D.pruning.transport.traceVertexLevel D.pruning.compatible)
    (Quotient.sound (D.pruning.core.map.vertex_r1 f))).symm

theorem coreFlagLevel_boundaryStep (f : D.pruning.core.orientation.StartFlag) :
    D.coreFlagLevel (D.pruning.core.orientation.boundaryStep f).val =
      D.coreFlagLevel (D.pruning.core.map.r0 f.val) :=
  D.coreFlagLevel_r1 _

/-- Levels on the retained vertices come from their actual original vertices. -/
def retainedVertexLevel (v : D.retained.map.Vertex) : Fin (K + 1) :=
  D.pruning.transport.traceVertexLevel D.pruning.compatible (D.partialTransport.vertexMap v)

@[simp] theorem retainedVertexLevel_mk (f : D.retained.Flag) :
    D.retainedVertexLevel (Quotient.mk D.retained.map.vertexSetoid f) =
      D.coreFlagLevel (D.partialTransport.inclusion f) := rfl

abbrev openLength (a : D.retained.orientation.StartFlag) : ℕ :=
  D.partialTransport.returnWidth a

theorem openLength_pos (a : D.retained.orientation.StartFlag) : 0 < D.openLength a :=
  D.partialTransport.returnWidth_pos a

/-- Positions are original boundary iterates, before taking vertex levels. -/
def openStart (a : D.retained.orientation.StartFlag) (i : ℕ) :
    D.pruning.core.orientation.StartFlag :=
  (D.pruning.core.orientation.boundaryStep^[i]) (D.partialTransport.startFlagEmbedding a)

@[simp] theorem openStart_zero (a : D.retained.orientation.StartFlag) :
    D.openStart a 0 = D.partialTransport.startFlagEmbedding a := rfl

theorem openStart_succ (a : D.retained.orientation.StartFlag) (i : ℕ) :
    D.openStart a (i + 1) = D.pruning.core.orientation.boundaryStep (D.openStart a i) := by
  simp only [openStart, Function.iterate_succ_apply']

theorem openStart_last (a : D.retained.orientation.StartFlag) :
    D.openStart a (D.openLength a) =
      D.partialTransport.startFlagEmbedding (D.retained.orientation.boundaryStep a) :=
  D.partialTransport.returnWidth_end D.partialHistory.isSuppression.firstReturnCompatible a

/-- Both retained exterior vertices are included. -/
def openLevelWord (a : D.retained.orientation.StartFlag) : Word K (D.openLength a) :=
  fun i => D.coreFlagLevel (D.openStart a i.val).val

@[simp] theorem openLevelWord_apply (a : D.retained.orientation.StartFlag)
    (i : Fin (D.openLength a + 1)) :
    D.openLevelWord a i = D.coreFlagLevel (D.openStart a i.val).val := rfl

theorem openLevelWord_extend (a : D.retained.orientation.StartFlag) (i : ℕ)
    (hi : i ≤ D.openLength a) :
    (D.openLevelWord a).extend i = (D.coreFlagLevel (D.openStart a i).val).val := by
  simp only [Word.extend, openLevelWord, Nat.min_eq_left hi]

theorem openLevelWord_extend_endpoint (a : D.retained.orientation.StartFlag) (i : ℕ)
    (hi : i < D.openLength a) (b : Bool) :
    (D.openLevelWord a).extend (i + b.toNat) =
      (D.coreFlagLevel (if b then D.pruning.core.map.r0 (D.openStart a i).val
        else (D.openStart a i).val)).val := by
  cases b
  · exact D.openLevelWord_extend a i hi.le
  · rw [Bool.toNat_true, D.openLevelWord_extend a (i + 1) hi,
      D.openStart_succ, D.coreFlagLevel_boundaryStep]
    rfl

theorem openLevelWord_unitSteps (a : D.retained.orientation.StartFlag) :
    UnitSteps (D.openLevelWord a).extend (D.openLength a) := by
  intro i hi
  rw [D.openLevelWord_extend a (i + 1) (by omega),
    D.openLevelWord_extend a i (by omega), D.openStart_succ,
    D.coreFlagLevel_boundaryStep]
  have hu := D.pruning.transport.traceVertexLevel_side_unit_step
    D.pruning.compatible (D.openStart a i).val
  change (D.coreFlagLevel (D.openStart a i).val).val + 1 =
      (D.coreFlagLevel (D.pruning.core.map.r0 (D.openStart a i).val)).val ∨
    (D.coreFlagLevel (D.pruning.core.map.r0 (D.openStart a i).val)).val + 1 =
      (D.coreFlagLevel (D.openStart a i).val).val at hu
  rcases hu with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

@[simp] theorem openLevelWord_zero (a : D.retained.orientation.StartFlag) :
    D.openLevelWord a 0 =
      D.retainedVertexLevel (Quotient.mk D.retained.map.vertexSetoid a.val) := rfl

@[simp] theorem openLevelWord_last (a : D.retained.orientation.StartFlag) :
    D.openLevelWord a (Fin.last (D.openLength a)) =
      D.retainedVertexLevel
        (Quotient.mk D.retained.map.vertexSetoid (D.retained.map.r0 a.val)) := by
  change D.coreFlagLevel (D.openStart a (D.openLength a)).val = _
  rw [D.openStart_last]
  change D.coreFlagLevel (D.partialTransport.inclusion (D.retained.map.r1
    (D.retained.map.r0 a.val))) = _
  rw [D.partialTransport.corner]
  exact D.coreFlagLevel_r1 _

/-- Reversal acts on the full finite colour function, including the endpoints. -/
def reverseLevelWord {K L : ℕ} (w : Word K L) : Word K L := fun i => w i.rev

@[simp] theorem reverseLevelWord_zero {K L : ℕ} (w : Word K L) :
    reverseLevelWord w 0 = w (Fin.last L) := by
  simp only [reverseLevelWord, Fin.rev_zero]

@[simp] theorem reverseLevelWord_last {K L : ℕ} (w : Word K L) :
    reverseLevelWord w (Fin.last L) = w 0 := by
  simp only [reverseLevelWord, Fin.rev_last]

theorem reverseLevelWord_extend {K L : ℕ} (w : Word K L) (i : ℕ) (hi : i ≤ L) :
    (reverseLevelWord w).extend i = w.extend (L - i) := by
  simp only [Word.extend, reverseLevelWord, Nat.min_eq_left hi,
    Nat.min_eq_left (Nat.sub_le L i)]
  apply congrArg (fun j => (w j).val)
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

theorem reverseLevelWord_unitSteps {K L : ℕ} (w : Word K L)
    (hw : UnitSteps w.extend L) : UnitSteps (reverseLevelWord w).extend L := by
  intro i hi
  rw [reverseLevelWord_extend w (i + 1) (by omega),
    reverseLevelWord_extend w i (by omega)]
  have hj : L - (i + 1) < L := by omega
  have he : L - (i + 1) + 1 = L - i := by omega
  simpa only [he] using (hw (L - (i + 1)) hj).symm

/-- A raw graph flag fixes the outward direction of its actual chain. -/
abbrev outwardChainLength (f : D.retained.Flag) : ℕ :=
  D.openLength (D.retained.orientation.normalizedStart f)

theorem outwardChainLength_pos (f : D.retained.Flag) : 0 < D.outwardChainLength f :=
  D.openLength_pos _

def outwardChainWord (f : D.retained.Flag) : Word K (D.outwardChainLength f) :=
  if D.retained.orientation.endpoint f then
    reverseLevelWord (D.openLevelWord (D.retained.orientation.normalizedStart f))
  else D.openLevelWord (D.retained.orientation.normalizedStart f)

private theorem normalizedStart_val_false (f : D.retained.Flag)
    (hf : D.retained.orientation.endpoint f = false) :
    (D.retained.orientation.normalizedStart f).val = f :=
  InvolutionPairColoring.start_of_false D.retained.map.r0 D.retained.orientation.endpoint hf

private theorem normalizedStart_val_true (f : D.retained.Flag)
    (hf : D.retained.orientation.endpoint f = true) :
    (D.retained.orientation.normalizedStart f).val = D.retained.map.r0 f :=
  InvolutionPairColoring.start_of_true D.retained.map.r0 D.retained.orientation.endpoint hf

theorem outwardChainWord_unitSteps (f : D.retained.Flag) :
    UnitSteps (D.outwardChainWord f).extend (D.outwardChainLength f) := by
  unfold outwardChainWord
  split
  · exact reverseLevelWord_unitSteps _ (D.openLevelWord_unitSteps _)
  · exact D.openLevelWord_unitSteps _

@[simp] theorem outwardChainWord_zero (f : D.retained.Flag) :
    D.outwardChainWord f 0 =
      D.retainedVertexLevel (Quotient.mk D.retained.map.vertexSetoid f) := by
  cases hf : D.retained.orientation.endpoint f
  · simp only [outwardChainWord, hf, Bool.false_eq_true, ↓reduceIte,
      D.openLevelWord_zero, D.normalizedStart_val_false f hf]
  · simp only [outwardChainWord, hf, ↓reduceIte, reverseLevelWord_zero,
      D.openLevelWord_last, D.normalizedStart_val_true f hf]
    exact congrArg (fun g => D.retainedVertexLevel
      (Quotient.mk D.retained.map.vertexSetoid g)) (D.retained.map.involutive0 f)

@[simp] theorem outwardChainWord_last (f : D.retained.Flag) :
    D.outwardChainWord f (Fin.last (D.outwardChainLength f)) =
      D.retainedVertexLevel (Quotient.mk D.retained.map.vertexSetoid (D.retained.map.r0 f)) := by
  cases hf : D.retained.orientation.endpoint f
  · simp only [outwardChainWord, hf, Bool.false_eq_true, ↓reduceIte,
      D.openLevelWord_last, D.normalizedStart_val_false f hf]
  · simp only [outwardChainWord, hf, ↓reduceIte, reverseLevelWord_last,
      D.openLevelWord_zero, D.normalizedStart_val_true f hf]

def outwardUnitWord (f : D.retained.Flag) :
    OpenChainBlocks.UnitWords K (D.outwardChainLength f) :=
  ⟨D.outwardChainWord f, D.outwardChainWord_unitSteps f⟩

end
end GinibreProducts.Ribbon.TraceRetainedMarkedCore
