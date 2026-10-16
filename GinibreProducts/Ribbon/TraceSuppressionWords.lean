import GinibreProducts.Ribbon.TraceReducedCore
import GinibreProducts.Ribbon.SuppressionSideIntervals
import GinibreProducts.Ribbon.OpenChainBlocks
import GinibreProducts.Ribbon.FaceCircuits
import Mathlib.Data.Fin.Rev

/-!
# Literal colour words on the actual suppressed chains

The word follows the original pruned boundary from one retained start to
the next, including both exterior vertices.  Its raw-flag version reverses
these same positions when the prescribed face direction points toward the
chosen graph endpoint.  All codes are extracted from these actual words.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TraceReducedCore
noncomputable section

open TraceExpansion ColorChain

variable {s K : ℕ} {n : Fin s → ℕ}
    {M : Probability.PerfectMatching (MixedTraceSlots K n)} (D : TraceReducedCore K n M)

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

/-- Levels on the reduced vertices come from their actual original vertices. -/
def reducedVertexLevel (v : D.reduced.map.Vertex) : Fin (K + 1) :=
  D.pruning.transport.traceVertexLevel D.pruning.compatible (D.suppression.vertexMap v)

@[simp] theorem reducedVertexLevel_mk (f : D.reduced.Flag) :
    D.reducedVertexLevel (Quotient.mk D.reduced.map.vertexSetoid f) =
      D.coreFlagLevel (D.suppression.inclusion f) := rfl

abbrev openLength (a : D.reduced.orientation.StartFlag) : ℕ :=
  D.suppression.returnWidth a

theorem openLength_pos (a : D.reduced.orientation.StartFlag) : 0 < D.openLength a :=
  D.suppression.returnWidth_pos a

/-- Positions are original boundary iterates, before taking vertex levels. -/
def openStart (a : D.reduced.orientation.StartFlag) (i : ℕ) :
    D.pruning.core.orientation.StartFlag :=
  (D.pruning.core.orientation.boundaryStep^[i]) (D.suppression.startFlagEmbedding a)

@[simp] theorem openStart_zero (a : D.reduced.orientation.StartFlag) :
    D.openStart a 0 = D.suppression.startFlagEmbedding a := rfl

theorem openStart_succ (a : D.reduced.orientation.StartFlag) (i : ℕ) :
    D.openStart a (i + 1) = D.pruning.core.orientation.boundaryStep (D.openStart a i) := by
  simp only [openStart, Function.iterate_succ_apply']

theorem openStart_last (a : D.reduced.orientation.StartFlag) :
    D.openStart a (D.openLength a) =
      D.suppression.startFlagEmbedding (D.reduced.orientation.boundaryStep a) :=
  D.suppression.returnWidth_end D.history.isSuppression.firstReturnCompatible a

/-- Both retained exterior vertices are included. -/
def openLevelWord (a : D.reduced.orientation.StartFlag) : Word K (D.openLength a) :=
  fun i => D.coreFlagLevel (D.openStart a i.val).val

@[simp] theorem openLevelWord_apply (a : D.reduced.orientation.StartFlag)
    (i : Fin (D.openLength a + 1)) :
    D.openLevelWord a i = D.coreFlagLevel (D.openStart a i.val).val := rfl

theorem openLevelWord_extend (a : D.reduced.orientation.StartFlag) (i : ℕ)
    (hi : i ≤ D.openLength a) :
    (D.openLevelWord a).extend i = (D.coreFlagLevel (D.openStart a i).val).val := by
  simp only [Word.extend, openLevelWord, Nat.min_eq_left hi]

theorem openLevelWord_unitSteps (a : D.reduced.orientation.StartFlag) :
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

@[simp] theorem openLevelWord_zero (a : D.reduced.orientation.StartFlag) :
    D.openLevelWord a 0 =
      D.reducedVertexLevel (Quotient.mk D.reduced.map.vertexSetoid a.val) := rfl

@[simp] theorem openLevelWord_last (a : D.reduced.orientation.StartFlag) :
    D.openLevelWord a (Fin.last (D.openLength a)) =
      D.reducedVertexLevel
        (Quotient.mk D.reduced.map.vertexSetoid (D.reduced.map.r0 a.val)) := by
  change D.coreFlagLevel (D.openStart a (D.openLength a)).val = _
  rw [D.openStart_last]
  change D.coreFlagLevel (D.suppression.inclusion (D.reduced.map.r1
    (D.reduced.map.r0 a.val))) = _
  rw [D.suppression.corner]
  exact D.coreFlagLevel_r1 _

/-- The first interior colour is the original first side's other endpoint. -/
theorem openLevelWord_one (a : D.reduced.orientation.StartFlag) :
    (D.openLevelWord a).extend 1 =
      (D.coreFlagLevel (D.pruning.core.map.r0 (D.suppression.inclusion a.val))).val := by
  rw [D.openLevelWord_extend a 1 (D.openLength_pos a)]
  change (D.coreFlagLevel (D.pruning.core.orientation.boundaryStep
    (D.suppression.startFlagEmbedding a)).val).val = _
  exact congrArg Fin.val (D.coreFlagLevel_boundaryStep (D.suppression.startFlagEmbedding a))

/-- The last original side meets the actual retained terminal raw flag. -/
theorem openStart_penultimate_val (a : D.reduced.orientation.StartFlag) :
    (D.openStart a (D.openLength a - 1)).val =
      D.pruning.core.map.r0 (D.suppression.inclusion (D.reduced.map.r0 a.val)) := by
  have hlen : D.openLength a - 1 + 1 = D.openLength a := by
    have hp := D.openLength_pos a
    omega
  have hs : D.pruning.core.orientation.boundaryStep
      (D.openStart a (D.openLength a - 1)) =
        D.suppression.startFlagEmbedding (D.reduced.orientation.boundaryStep a) := by
    rw [← D.openStart_succ, hlen]
    exact D.openStart_last a
  have hv := congrArg Subtype.val hs
  change D.pruning.core.map.r1 (D.pruning.core.map.r0
      (D.openStart a (D.openLength a - 1)).val) =
    D.suppression.inclusion (D.reduced.map.r1 (D.reduced.map.r0 a.val)) at hv
  rw [D.suppression.corner] at hv
  have h := congrArg D.pruning.core.map.r0 (D.pruning.core.map.r1.injective hv)
  exact (D.pruning.core.map.involutive0
    (D.openStart a (D.openLength a - 1)).val).symm.trans h

theorem openLevelWord_penultimate (a : D.reduced.orientation.StartFlag) :
    (D.openLevelWord a).extend (D.openLength a - 1) =
      (D.coreFlagLevel (D.pruning.core.map.r0
        (D.suppression.inclusion (D.reduced.map.r0 a.val)))).val := by
  rw [D.openLevelWord_extend a (D.openLength a - 1) (Nat.sub_le _ _),
    D.openStart_penultimate_val]

/-- The two original outward comparisons, without selecting a branch. -/
theorem openLevelWord_initial_down_iff (a : D.reduced.orientation.StartFlag) :
    (D.openLevelWord a).extend 0 = (D.openLevelWord a).extend 1 + 1 ↔
      (D.coreFlagLevel (D.suppression.inclusion a.val)).val =
        (D.coreFlagLevel (D.pruning.core.map.r0 (D.suppression.inclusion a.val))).val + 1 := by
  simp only [Word.extend_zero, D.openLevelWord_zero, D.reducedVertexLevel_mk,
    D.openLevelWord_one]

theorem openLevelWord_final_up_iff (a : D.reduced.orientation.StartFlag) :
    (D.openLevelWord a).extend (D.openLength a) =
        (D.openLevelWord a).extend (D.openLength a - 1) + 1 ↔
      (D.coreFlagLevel (D.suppression.inclusion (D.reduced.map.r0 a.val))).val =
        (D.coreFlagLevel (D.pruning.core.map.r0
          (D.suppression.inclusion (D.reduced.map.r0 a.val)))).val + 1 := by
  simp only [Word.extend_last, D.openLevelWord_last, D.reducedVertexLevel_mk,
    D.openLevelWord_penultimate]

/-- Distinct original side occurrences are kept even when their colours agree. -/
def openSidePosition (a : D.reduced.orientation.StartFlag) :
    Fin (D.openLength a) ↪ D.pruning.core.orientation.StartFlag where
  toFun i := (D.suppression.sideIntervalEquiv
    D.history.isSuppression.firstReturnCompatible D.history.isSuppression.everyStartArrives a i).val
  inj' _ _ h := (D.suppression.sideIntervalEquiv
    D.history.isSuppression.firstReturnCompatible
      D.history.isSuppression.everyStartArrives a).injective (Subtype.ext h)

@[simp] theorem openSidePosition_val (a : D.reduced.orientation.StartFlag)
    (i : Fin (D.openLength a)) :
    D.openSidePosition a i = D.openStart a i.val :=
  D.suppression.sideIntervalEquiv_val
    D.history.isSuppression.firstReturnCompatible D.history.isSuppression.everyStartArrives a i

theorem openSidePosition_distinct (a : D.reduced.orientation.StartFlag)
    {i j : Fin (D.openLength a)} (hij : i ≠ j) :
    D.openSidePosition a i ≠ D.openSidePosition a j :=
  fun he => hij ((D.openSidePosition a).injective he)

@[simp] theorem openLevelWord_castSucc (a : D.reduced.orientation.StartFlag)
    (i : Fin (D.openLength a)) :
    D.openLevelWord a i.castSucc = D.coreFlagLevel (D.openSidePosition a i).val := by
  rw [D.openSidePosition_val]
  rfl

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
abbrev outwardChainLength (f : D.reduced.Flag) : ℕ :=
  D.openLength (D.reduced.orientation.normalizedStart f)

theorem outwardChainLength_pos (f : D.reduced.Flag) : 0 < D.outwardChainLength f :=
  D.openLength_pos _

def outwardChainWord (f : D.reduced.Flag) : Word K (D.outwardChainLength f) :=
  if D.reduced.orientation.endpoint f then
    reverseLevelWord (D.openLevelWord (D.reduced.orientation.normalizedStart f))
  else D.openLevelWord (D.reduced.orientation.normalizedStart f)

private theorem normalizedStart_val_false (f : D.reduced.Flag)
    (hf : D.reduced.orientation.endpoint f = false) :
    (D.reduced.orientation.normalizedStart f).val = f :=
  InvolutionPairColoring.start_of_false D.reduced.map.r0 D.reduced.orientation.endpoint hf

private theorem normalizedStart_val_true (f : D.reduced.Flag)
    (hf : D.reduced.orientation.endpoint f = true) :
    (D.reduced.orientation.normalizedStart f).val = D.reduced.map.r0 f :=
  InvolutionPairColoring.start_of_true D.reduced.map.r0 D.reduced.orientation.endpoint hf

theorem outwardChainWord_unitSteps (f : D.reduced.Flag) :
    UnitSteps (D.outwardChainWord f).extend (D.outwardChainLength f) := by
  unfold outwardChainWord
  split
  · exact reverseLevelWord_unitSteps _ (D.openLevelWord_unitSteps _)
  · exact D.openLevelWord_unitSteps _

@[simp] theorem outwardChainWord_zero (f : D.reduced.Flag) :
    D.outwardChainWord f 0 =
      D.reducedVertexLevel (Quotient.mk D.reduced.map.vertexSetoid f) := by
  cases hf : D.reduced.orientation.endpoint f
  · simp only [outwardChainWord, hf, Bool.false_eq_true, ↓reduceIte,
      D.openLevelWord_zero, D.normalizedStart_val_false f hf]
  · simp only [outwardChainWord, hf, ↓reduceIte, reverseLevelWord_zero,
      D.openLevelWord_last, D.normalizedStart_val_true f hf]
    exact congrArg (fun g => D.reducedVertexLevel
      (Quotient.mk D.reduced.map.vertexSetoid g)) (D.reduced.map.involutive0 f)

@[simp] theorem outwardChainWord_last (f : D.reduced.Flag) :
    D.outwardChainWord f (Fin.last (D.outwardChainLength f)) =
      D.reducedVertexLevel (Quotient.mk D.reduced.map.vertexSetoid (D.reduced.map.r0 f)) := by
  cases hf : D.reduced.orientation.endpoint f
  · simp only [outwardChainWord, hf, Bool.false_eq_true, ↓reduceIte,
      D.openLevelWord_last, D.normalizedStart_val_false f hf]
  · simp only [outwardChainWord, hf, ↓reduceIte, reverseLevelWord_last,
      D.openLevelWord_zero, D.normalizedStart_val_true f hf]

theorem outwardChainWord_one (f : D.reduced.Flag) :
    (D.outwardChainWord f).extend 1 =
      (D.coreFlagLevel (D.pruning.core.map.r0 (D.suppression.inclusion f))).val := by
  cases hf : D.reduced.orientation.endpoint f
  · simp only [outwardChainWord, hf, Bool.false_eq_true, ↓reduceIte,
      D.openLevelWord_one, D.normalizedStart_val_false f hf]
  · simp only [outwardChainWord, hf, ↓reduceIte]
    rw [reverseLevelWord_extend _ 1 (D.outwardChainLength_pos f),
      D.openLevelWord_penultimate, D.normalizedStart_val_true f hf, D.reduced.map.involutive0]

theorem outwardChainWord_penultimate (f : D.reduced.Flag) :
    (D.outwardChainWord f).extend (D.outwardChainLength f - 1) =
      (D.coreFlagLevel (D.pruning.core.map.r0
        (D.suppression.inclusion (D.reduced.map.r0 f)))).val := by
  cases hf : D.reduced.orientation.endpoint f
  · simp only [outwardChainWord, hf, Bool.false_eq_true, ↓reduceIte,
      D.openLevelWord_penultimate, D.normalizedStart_val_false f hf]
  · simp only [outwardChainWord, hf, ↓reduceIte]
    rw [reverseLevelWord_extend _ (D.outwardChainLength f - 1) (Nat.sub_le _ _)]
    have he : D.outwardChainLength f - (D.outwardChainLength f - 1) = 1 := by
      have hp := D.outwardChainLength_pos f
      omega
    rw [he, D.openLevelWord_one, D.normalizedStart_val_true f hf]

theorem outwardChainWord_initial_down_iff (f : D.reduced.Flag) :
    (D.outwardChainWord f).extend 0 = (D.outwardChainWord f).extend 1 + 1 ↔
      (D.coreFlagLevel (D.suppression.inclusion f)).val =
        (D.coreFlagLevel (D.pruning.core.map.r0 (D.suppression.inclusion f))).val + 1 := by
  simp only [Word.extend_zero, D.outwardChainWord_zero, D.reducedVertexLevel_mk,
    D.outwardChainWord_one]

theorem outwardChainWord_final_up_iff (f : D.reduced.Flag) :
    (D.outwardChainWord f).extend (D.outwardChainLength f) =
        (D.outwardChainWord f).extend (D.outwardChainLength f - 1) + 1 ↔
      (D.coreFlagLevel (D.suppression.inclusion (D.reduced.map.r0 f))).val =
        (D.coreFlagLevel (D.pruning.core.map.r0
          (D.suppression.inclusion (D.reduced.map.r0 f)))).val + 1 := by
  simp only [Word.extend_last, D.outwardChainWord_last, D.reducedVertexLevel_mk,
    D.outwardChainWord_penultimate]

/-- Reversal is at literal original positions; it does not identify equal colours. -/
theorem outwardChainWord_apply_false (f : D.reduced.Flag)
    (hf : D.reduced.orientation.endpoint f = false)
    (i : Fin (D.outwardChainLength f + 1)) :
    D.outwardChainWord f i = D.coreFlagLevel
      (D.openStart (D.reduced.orientation.normalizedStart f) i.val).val := by
  simp only [outwardChainWord, hf, Bool.false_eq_true, ↓reduceIte, openLevelWord]

theorem outwardChainWord_apply_true (f : D.reduced.Flag)
    (hf : D.reduced.orientation.endpoint f = true)
    (i : Fin (D.outwardChainLength f + 1)) :
    D.outwardChainWord f i = D.coreFlagLevel
      (D.openStart (D.reduced.orientation.normalizedStart f)
        (D.outwardChainLength f - i.val)).val := by
  have hi : i.rev.val = D.outwardChainLength f - i.val := by
    simp only [Fin.val_rev]
    omega
  simp only [outwardChainWord, hf, ↓reduceIte, reverseLevelWord, openLevelWord, hi]

/-- The actual positive word is the sole input of the certified cut/glue map. -/
def openUnitWord (a : D.reduced.orientation.StartFlag) :
    OpenChainBlocks.UnitWords K (D.openLength a) :=
  ⟨D.openLevelWord a, D.openLevelWord_unitSteps a⟩

def openBlockEquiv (a : D.reduced.orientation.StartFlag) :
    OpenChainBlocks.UnitWords K (D.openLength a) ≃
      OpenChainBlocks.DirectCode K (D.openLength a) ⊕
        OpenChainBlocks.ExteriorCode K (D.openLength a) := by
  letI : NeZero (D.openLength a) := ⟨Nat.ne_of_gt (D.openLength_pos a)⟩
  exact OpenChainBlocks.unitWordsEquivDirectOrExterior K (D.openLength a)

def openCode (a : D.reduced.orientation.StartFlag) :
    OpenChainBlocks.DirectCode K (D.openLength a) ⊕
      OpenChainBlocks.ExteriorCode K (D.openLength a) :=
  D.openBlockEquiv a (D.openUnitWord a)

def openDecode (a : D.reduced.orientation.StartFlag)
    (q : OpenChainBlocks.DirectCode K (D.openLength a) ⊕
      OpenChainBlocks.ExteriorCode K (D.openLength a)) :
    OpenChainBlocks.UnitWords K (D.openLength a) :=
  (D.openBlockEquiv a).symm q

@[simp] theorem openDecode_openCode (a : D.reduced.orientation.StartFlag) :
    D.openDecode a (D.openCode a) = D.openUnitWord a :=
  (D.openBlockEquiv a).symm_apply_apply _

@[simp] theorem openBlockEquiv_openDecode (a : D.reduced.orientation.StartFlag)
    (q : OpenChainBlocks.DirectCode K (D.openLength a) ⊕
      OpenChainBlocks.ExteriorCode K (D.openLength a)) :
    D.openBlockEquiv a (D.openDecode a q) = q :=
  (D.openBlockEquiv a).apply_symm_apply _

theorem openDecode_openCode_color (a : D.reduced.orientation.StartFlag)
    (i : Fin (D.openLength a + 1)) :
    (D.openDecode a (D.openCode a)).val i = D.openLevelWord a i :=
  congrArg (fun w : OpenChainBlocks.UnitWords K (D.openLength a) => w.val i)
    (D.openDecode_openCode a)

@[simp] theorem openDecode_inl_colors (a : D.reduced.orientation.StartFlag)
    (q : OpenChainBlocks.DirectCode K (D.openLength a)) :
    (D.openDecode a (Sum.inl q)).val = q.2.colors := rfl

@[simp] theorem openDecode_inr_colors (a : D.reduced.orientation.StartFlag)
    (q : OpenChainBlocks.ExteriorCode K (D.openLength a)) :
    (D.openDecode a (Sum.inr q)).val = q.2.colors := rfl

/-- Both direct and exterior gluing recover every original colour occurrence. -/
theorem openCode_inl_colors (a : D.reduced.orientation.StartFlag)
    (q : OpenChainBlocks.DirectCode K (D.openLength a))
    (hq : D.openCode a = Sum.inl q) : q.2.colors = D.openLevelWord a := by
  have h := congrArg (fun w : OpenChainBlocks.UnitWords K (D.openLength a) => w.val)
    (D.openDecode_openCode a)
  rw [hq, D.openDecode_inl_colors] at h
  exact h

theorem openCode_inr_colors (a : D.reduced.orientation.StartFlag)
    (q : OpenChainBlocks.ExteriorCode K (D.openLength a))
    (hq : D.openCode a = Sum.inr q) : q.2.colors = D.openLevelWord a := by
  have h := congrArg (fun w : OpenChainBlocks.UnitWords K (D.openLength a) => w.val)
    (D.openDecode_openCode a)
  rw [hq, D.openDecode_inr_colors] at h
  exact h

def outwardUnitWord (f : D.reduced.Flag) :
    OpenChainBlocks.UnitWords K (D.outwardChainLength f) :=
  ⟨D.outwardChainWord f, D.outwardChainWord_unitSteps f⟩

def outwardBlockEquiv (f : D.reduced.Flag) :
    OpenChainBlocks.UnitWords K (D.outwardChainLength f) ≃
      OpenChainBlocks.DirectCode K (D.outwardChainLength f) ⊕
        OpenChainBlocks.ExteriorCode K (D.outwardChainLength f) :=
  D.openBlockEquiv (D.reduced.orientation.normalizedStart f)

def outwardCode (f : D.reduced.Flag) :
    OpenChainBlocks.DirectCode K (D.outwardChainLength f) ⊕
      OpenChainBlocks.ExteriorCode K (D.outwardChainLength f) :=
  D.outwardBlockEquiv f (D.outwardUnitWord f)

@[simp] theorem outwardCode_decode (f : D.reduced.Flag) :
    (D.outwardBlockEquiv f).symm (D.outwardCode f) = D.outwardUnitWord f :=
  (D.outwardBlockEquiv f).symm_apply_apply _

@[simp] theorem outwardBlockEquiv_decode (f : D.reduced.Flag)
    (q : OpenChainBlocks.DirectCode K (D.outwardChainLength f) ⊕
      OpenChainBlocks.ExteriorCode K (D.outwardChainLength f)) :
    D.outwardBlockEquiv f ((D.outwardBlockEquiv f).symm q) = q :=
  (D.outwardBlockEquiv f).apply_symm_apply _

theorem outwardCode_decode_color (f : D.reduced.Flag)
    (i : Fin (D.outwardChainLength f + 1)) :
    ((D.outwardBlockEquiv f).symm (D.outwardCode f)).val i = D.outwardChainWord f i :=
  congrArg (fun w : OpenChainBlocks.UnitWords K (D.outwardChainLength f) => w.val i)
    (D.outwardCode_decode f)

theorem outwardCode_inl_colors (f : D.reduced.Flag)
    (q : OpenChainBlocks.DirectCode K (D.outwardChainLength f))
    (hq : D.outwardCode f = Sum.inl q) : q.2.colors = D.outwardChainWord f := by
  have h := congrArg (fun w : OpenChainBlocks.UnitWords K (D.outwardChainLength f) => w.val)
    (D.outwardCode_decode f)
  change (D.openDecode (D.reduced.orientation.normalizedStart f) (D.outwardCode f)).val =
    D.outwardChainWord f at h
  rw [hq, D.openDecode_inl_colors] at h
  exact h

theorem outwardCode_inr_colors (f : D.reduced.Flag)
    (q : OpenChainBlocks.ExteriorCode K (D.outwardChainLength f))
    (hq : D.outwardCode f = Sum.inr q) : q.2.colors = D.outwardChainWord f := by
  have h := congrArg (fun w : OpenChainBlocks.UnitWords K (D.outwardChainLength f) => w.val)
    (D.outwardCode_decode f)
  change (D.openDecode (D.reduced.orientation.normalizedStart f) (D.outwardCode f)).val =
    D.outwardChainWord f at h
  rw [hq, D.openDecode_inr_colors] at h
  exact h

end
end GinibreProducts.Ribbon.TraceReducedCore
