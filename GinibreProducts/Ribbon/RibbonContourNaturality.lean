import GinibreProducts.Ribbon.RibbonColoredContours
import GinibreProducts.Ribbon.SuppressionSideNaturality

/-!
# Literal contour transport under an oriented flag isomorphism

The target's actual vertex levels and raw endpoint roles pull back through
the same full flag isomorphism. Its start chart consequently preserves
each corner row and its phase. Every contour and expanded occurrence keeps
its finite position; only the side label and finite bound are transported.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonColoredContours
noncomputable section

open Series.TreeContour

private theorem contourNaturality_pairing_ext {α : Type*} {P Q : SignedPairing α}
    (hp : P.partner = Q.partner) (ht : P.transpose = Q.transpose) : P = Q := by
  cases P
  cases Q
  cases hp
  cases ht
  rfl

/-- Transport a literal partial matching through phase and finite-bound
equalities. Its position is unchanged. -/
def partialContourEquiv {K : ℕ} [NeZero K]
    {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L') :
    PartialGinibreContour K phase L ≃ PartialGinibreContour K phase' L' := by
  subst phase'
  subst L'
  exact Equiv.refl _

theorem partialContourEquiv_partner {K : ℕ} [NeZero K]
    {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L')
    (T : PartialGinibreContour K phase L) (i : Fin L) :
    ((partialContourEquiv hp hL T).val.partner (Fin.cast hL i)) =
      Fin.cast hL (T.val.partner i) := by
  subst phase'
  subst L'
  rfl

theorem partialContourEquiv_partner_val {K : ℕ} [NeZero K]
    {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L')
    (T : PartialGinibreContour K phase L) (i : Fin L) :
    ((partialContourEquiv hp hL T).val.partner (Fin.cast hL i)).val =
      (T.val.partner i).val := by
  subst phase'
  subst L'
  rfl

theorem partialContourEquiv_transpose {K : ℕ} [NeZero K]
    {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L')
    (T : PartialGinibreContour K phase L) (i : Fin L) :
    (SignedPairing.partialContourPairing (partialContourEquiv hp hL T)).transpose
        (Fin.cast hL i) = (SignedPairing.partialContourPairing T).transpose i := by
  subst phase'
  subst L'
  rfl

theorem partialContourEquiv_pairing {K : ℕ} [NeZero K]
    {phase phase' : ZMod (2 * K)} {L L' : ℕ}
    (hp : phase = phase') (hL : L = L')
    (T : PartialGinibreContour K phase L) :
    (SignedPairing.partialContourPairing T).relabel (finCongr hL) =
      SignedPairing.partialContourPairing (partialContourEquiv hp hL T) := by
  subst phase'
  subst L'
  rfl

namespace LevelData

variable {F H : FiniteOrientedRibbon} {K : ℕ} (D : LevelData H K)

/-- Pull back the actual levels and raw roles. Unit steps and the raw
direction identity follow from the three literal flag moves. -/
def pullback (e : FlagIso F.map H.map) : LevelData F K where
  rawColoring :=
    { raw f := D.rawColoring.raw (e.equiv f)
      along f := by rw [e.map0, D.rawColoring.along]
      strip f := by rw [e.map2, D.rawColoring.strip] }
  level v := D.level (e.vertexEquiv v)
  unitSteps f := by
    change (D.level (e.vertexEquiv (Quotient.mk _ f))).val + 1 =
        (D.level (e.vertexEquiv (Quotient.mk _ (F.map.r0 f)))).val ∨
      (D.level (e.vertexEquiv (Quotient.mk _ (F.map.r0 f)))).val + 1 =
        (D.level (e.vertexEquiv (Quotient.mk _ f))).val
    rw [e.vertexEquiv_mk, e.vertexEquiv_mk, e.map0]
    exact D.unitSteps (e.equiv f)
  raw_eq_level f := by
    change D.rawColoring.raw (e.equiv f) =
      decide ((D.level (e.vertexEquiv (Quotient.mk _ (F.map.r0 f)))).val <
        (D.level (e.vertexEquiv (Quotient.mk _ f))).val)
    rw [e.vertexEquiv_mk, e.vertexEquiv_mk, e.map0]
    exact D.raw_eq_level (e.equiv f)

theorem pullback_level (e : FlagIso F.map H.map) (v : F.map.Vertex) :
    (D.pullback e).level v = D.level (e.vertexEquiv v) := rfl

theorem pullback_raw (e : FlagIso F.map H.map) (f : F.Flag) :
    (D.pullback e).rawColoring.raw f = D.rawColoring.raw (e.equiv f) := rfl

theorem pullback_flagLevel (e : FlagIso F.map H.map) (f : F.Flag) :
    (D.pullback e).flagLevel f = D.flagLevel (e.equiv f) := rfl

theorem pullback_otherLevel (e : FlagIso F.map H.map) (f : F.Flag) :
    (D.pullback e).otherLevel f = D.otherLevel (e.equiv f) := by
  change D.flagLevel (e.equiv (F.map.r0 f)) = D.flagLevel (H.map.r0 (e.equiv f))
  rw [e.map0]

theorem pullback_flagColor (e : FlagIso F.map H.map) (f : F.Flag) :
    (D.pullback e).flagColor f = D.flagColor (e.equiv f) := by
  apply Fin.ext
  change min ((D.pullback e).flagLevel f).val ((D.pullback e).otherLevel f).val = _
  rw [D.pullback_flagLevel, D.pullback_otherLevel]
  rfl

/-- This is the actual role-preserving start chart, not a chosen side map. -/
def startEquiv (_D : LevelData H K) (e : FlagIso F.map H.map)
    (hO : ∀ f, H.orientation.endpoint (e.equiv f) = F.orientation.endpoint f) :
    F.orientation.StartFlag ≃ H.orientation.StartFlag :=
  e.orientedStartEquiv F.orientation H.orientation hO

variable (e : FlagIso F.map H.map)
    (hO : ∀ f, H.orientation.endpoint (e.equiv f) = F.orientation.endpoint f)

@[simp] theorem startEquiv_val (a : F.orientation.StartFlag) :
    (D.startEquiv e hO a).val = e.equiv a.val := rfl

theorem pullback_boundaryStep (a : F.orientation.StartFlag) :
    D.startEquiv e hO (F.orientation.boundaryStep a) =
      H.orientation.boundaryStep (D.startEquiv e hO a) :=
  e.orientedStartEquiv_boundaryStep F.orientation H.orientation hO a

theorem pullback_previous (a : F.orientation.StartFlag) :
    D.startEquiv e hO ((D.pullback e).previous a) =
      D.previous (D.startEquiv e hO a) := by
  have hp := congrArg H.orientation.boundaryStep.symm
    (D.pullback_boundaryStep e hO (F.orientation.boundaryStep.symm a))
  simpa only [previous, F.orientation.boundaryStep.apply_symm_apply,
    H.orientation.boundaryStep.symm_apply_apply] using hp.symm

theorem pullback_startLevel (a : F.orientation.StartFlag) :
    (D.pullback e).startLevel a = D.startLevel (D.startEquiv e hO a) := rfl

theorem pullback_endLevel (a : F.orientation.StartFlag) :
    (D.pullback e).endLevel a = D.endLevel (D.startEquiv e hO a) :=
  D.pullback_otherLevel e a.val

theorem pullback_down (a : F.orientation.StartFlag) :
    (D.pullback e).down a = D.down (D.startEquiv e hO a) := rfl

theorem pullback_passage (a : F.orientation.StartFlag) :
    (D.pullback e).passage a = D.passage (D.startEquiv e hO a) := by
  simp only [passage, D.pullback_down e hO, D.pullback_previous e hO] <;> rfl

theorem pullback_corner (a : F.orientation.StartFlag) :
    (D.pullback e).corner a = D.corner (D.startEquiv e hO a) := by
  unfold corner
  rw [D.pullback_startLevel e hO, D.pullback_passage e hO]

theorem pullback_outgoingPhase (a : F.orientation.StartFlag) :
    (D.pullback e).outgoingPhase a = D.outgoingPhase (D.startEquiv e hO a) := by
  simp only [outgoingPhase, D.pullback_down e hO, D.pullback_startLevel e hO]

theorem pullback_incomingPhase (a : F.orientation.StartFlag) :
    (D.pullback e).incomingPhase a = D.incomingPhase (D.startEquiv e hO a) := by
  simp only [incomingPhase, D.pullback_outgoingPhase e hO, D.pullback_previous e hO]

theorem pullback_residualLength (a : F.orientation.StartFlag) (m : ℕ) :
    (D.pullback e).residualLength a m = D.residualLength (D.startEquiv e hO a) m := by
  unfold residualLength
  rw [D.pullback_passage e hO, D.pullback_startLevel e hO]

theorem pullback_peaks (a : F.orientation.StartFlag) (m : ℕ) :
    (D.pullback e).peaks a m = D.peaks (D.startEquiv e hO a) m := by
  unfold peaks
  rw [D.pullback_passage e hO]

theorem pullback_coreColor (a : F.orientation.StartFlag) :
    (D.pullback e).coreColor a = D.coreColor (D.startEquiv e hO a) :=
  D.pullback_flagColor e a.val

theorem pullback_corePairing_partner (a : F.orientation.StartFlag) :
    D.startEquiv e hO ((D.pullback e).corePairing.partner a) =
      D.corePairing.partner (D.startEquiv e hO a) := by
  apply Subtype.ext
  change e.equiv (InvolutionPairColoring.start F.map.r0 F.orientation.endpoint (F.map.r2 a.val)) =
    InvolutionPairColoring.start H.map.r0 H.orientation.endpoint (H.map.r2 (e.equiv a.val))
  unfold InvolutionPairColoring.start
  rw [← e.map2 a.val, hO]
  by_cases hb : F.orientation.endpoint (F.map.r2 a.val) = true
  · simp only [if_pos hb]
    exact e.map0 _
  · simp only [if_neg hb]

theorem pullback_corePairing_transpose (a : F.orientation.StartFlag) :
    (D.pullback e).corePairing.transpose a = D.corePairing.transpose (D.startEquiv e hO a) := by
  simpa only [corePairing_transpose] using D.pullback_down e hO a

/-- Both individual signs and the actual strip partner are transported. -/
theorem pullback_corePairing_relabel :
    ((D.pullback e).corePairing).relabel (D.startEquiv e hO) = D.corePairing := by
  apply contourNaturality_pairing_ext
  · apply Equiv.ext
    intro b
    obtain ⟨a, rfl⟩ := (D.startEquiv e hO).surjective b
    rw [SignedPairing.relabel_partner]
    exact D.pullback_corePairing_partner e hO a
  · funext b
    obtain ⟨a, rfl⟩ := (D.startEquiv e hO).surjective b
    rw [SignedPairing.relabel_transpose]
    exact D.pullback_corePairing_transpose e hO a

section Contours

variable [NeZero K]

/-- Independent actual rows are transported by their same finite positions. -/
def independentContoursEquiv (m : H.orientation.StartFlag → ℕ) :
    (D.pullback e).IndependentContours (fun a => m (D.startEquiv e hO a)) ≃
      D.IndependentContours m :=
  Equiv.piCongr (D.startEquiv e hO) (fun a => partialContourEquiv
    (D.pullback_incomingPhase e hO a)
    (D.pullback_residualLength e hO a (m (D.startEquiv e hO a))))

theorem independentContoursEquiv_apply (m : H.orientation.StartFlag → ℕ)
    (T : (D.pullback e).IndependentContours (fun a => m (D.startEquiv e hO a)))
    (a : F.orientation.StartFlag) :
    D.independentContoursEquiv e hO m T (D.startEquiv e hO a) =
      partialContourEquiv (D.pullback_incomingPhase e hO a)
        (D.pullback_residualLength e hO a (m (D.startEquiv e hO a))) (T a) :=
  Equiv.piCongr_apply_apply _ _ T a

theorem independentContoursEquiv_partner (m : H.orientation.StartFlag → ℕ)
    (T : (D.pullback e).IndependentContours (fun a => m (D.startEquiv e hO a)))
    (a : F.orientation.StartFlag)
    (i : Fin ((D.pullback e).residualLength a (m (D.startEquiv e hO a)))) :
    ((D.independentContoursEquiv e hO m T (D.startEquiv e hO a)).val.partner
        (Fin.cast (D.pullback_residualLength e hO a (m (D.startEquiv e hO a))) i)) =
      Fin.cast (D.pullback_residualLength e hO a (m (D.startEquiv e hO a)))
        ((T a).val.partner i) := by
  rw [D.independentContoursEquiv_apply]
  exact partialContourEquiv_partner _ _ _ i

theorem independentContoursEquiv_transpose (m : H.orientation.StartFlag → ℕ)
    (T : (D.pullback e).IndependentContours (fun a => m (D.startEquiv e hO a)))
    (a : F.orientation.StartFlag)
    (i : Fin ((D.pullback e).residualLength a (m (D.startEquiv e hO a)))) :
    (SignedPairing.partialContourPairing
      (D.independentContoursEquiv e hO m T (D.startEquiv e hO a))).transpose
        (Fin.cast (D.pullback_residualLength e hO a (m (D.startEquiv e hO a))) i) =
      (SignedPairing.partialContourPairing (T a)).transpose i := by
  rw [D.independentContoursEquiv_apply]
  exact partialContourEquiv_transpose _ _ _ i

/-- The retained last slot is included, so an empty contour still has its
one genuine retained occurrence. -/
def expandedSlotEquiv (m : H.orientation.StartFlag → ℕ) :
    SignedPairing.BoundarySlots
        (fun a => (D.pullback e).residualLength a (m (D.startEquiv e hO a))) ≃
      SignedPairing.BoundarySlots (fun b => D.residualLength b (m b)) :=
  Equiv.sigmaCongr (D.startEquiv e hO) (fun a => finCongr
    (congrArg (fun L => L + 1)
      (D.pullback_residualLength e hO a (m (D.startEquiv e hO a)))))

@[simp] theorem expandedSlotEquiv_apply (m : H.orientation.StartFlag → ℕ)
    (a : F.orientation.StartFlag)
    (i : Fin ((D.pullback e).residualLength a (m (D.startEquiv e hO a)) + 1)) :
    D.expandedSlotEquiv e hO m ⟨a, i⟩ =
      ⟨D.startEquiv e hO a, Fin.cast
        (congrArg (fun L => L + 1)
          (D.pullback_residualLength e hO a (m (D.startEquiv e hO a)))) i⟩ := rfl

@[simp] theorem expandedSlotEquiv_val (m : H.orientation.StartFlag → ℕ)
    (x : SignedPairing.BoundarySlots
      (fun a => (D.pullback e).residualLength a (m (D.startEquiv e hO a)))) :
    (D.expandedSlotEquiv e hO m x).2.val = x.2.val := rfl

theorem expandedSlotEquiv_interior (m : H.orientation.StartFlag → ℕ)
    (a : F.orientation.StartFlag)
    (i : Fin ((D.pullback e).residualLength a (m (D.startEquiv e hO a)))) :
    D.expandedSlotEquiv e hO m ⟨a, i.castSucc⟩ =
      ⟨D.startEquiv e hO a,
        (Fin.cast (D.pullback_residualLength e hO a (m (D.startEquiv e hO a))) i).castSucc⟩ := by
  apply Sigma.ext rfl
  exact heq_of_eq (Fin.ext rfl)

theorem expandedSlotEquiv_succ (m : H.orientation.StartFlag → ℕ)
    (a : F.orientation.StartFlag)
    (i : Fin ((D.pullback e).residualLength a (m (D.startEquiv e hO a)))) :
    D.expandedSlotEquiv e hO m ⟨a, i.succ⟩ =
      ⟨D.startEquiv e hO a,
        (Fin.cast (D.pullback_residualLength e hO a (m (D.startEquiv e hO a))) i).succ⟩ := by
  apply Sigma.ext rfl
  exact heq_of_eq (Fin.ext rfl)

theorem expandedSlotEquiv_last (m : H.orientation.StartFlag → ℕ)
    (a : F.orientation.StartFlag) :
    D.expandedSlotEquiv e hO m
        ⟨a, Fin.last ((D.pullback e).residualLength a (m (D.startEquiv e hO a)))⟩ =
      ⟨D.startEquiv e hO a, Fin.last (D.residualLength (D.startEquiv e hO a)
        (m (D.startEquiv e hO a)))⟩ := by
  refine Sigma.ext ?_ ?_
  · rfl
  · apply heq_of_eq
    apply Fin.ext
    exact D.pullback_residualLength e hO a (m (D.startEquiv e hO a))

theorem expandedSlotEquiv_zero (m : H.orientation.StartFlag → ℕ)
    (a : F.orientation.StartFlag) :
    D.expandedSlotEquiv e hO m ⟨a, 0⟩ = ⟨D.startEquiv e hO a, 0⟩ := by
  apply Sigma.ext rfl
  exact heq_of_eq (Fin.ext rfl)

/-- The independent local rows inserted into their actual signed core. -/
def expandedPairing (m : H.orientation.StartFlag → ℕ) (T : D.IndependentContours m) :
    SignedPairing (SignedPairing.BoundarySlots (fun a => D.residualLength a (m a))) :=
  SignedPairing.boundaryExpandPartialPairing D.corePairing
    (fun a => D.residualLength a (m a)) D.incomingPhase T

theorem expandedPairing_partner (m : H.orientation.StartFlag → ℕ)
    (T : (D.pullback e).IndependentContours (fun a => m (D.startEquiv e hO a)))
    (x : SignedPairing.BoundarySlots
      (fun a => (D.pullback e).residualLength a (m (D.startEquiv e hO a)))) :
    D.expandedSlotEquiv e hO m
        (((D.pullback e).expandedPairing (fun a => m (D.startEquiv e hO a)) T).partner x) =
      (D.expandedPairing m (D.independentContoursEquiv e hO m T)).partner
        (D.expandedSlotEquiv e hO m x) := by
  rcases x with ⟨a, j⟩
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [expandedPairing, SignedPairing.boundaryExpandPartialPairing,
      SignedPairing.boundaryExpand_partner_last, D.expandedSlotEquiv_last e hO m] using
      congrArg (fun b : H.orientation.StartFlag =>
        (⟨b, Fin.last (D.residualLength b (m b))⟩ :
          SignedPairing.BoundarySlots (fun b => D.residualLength b (m b))))
        (D.pullback_corePairing_partner e hO a)
  · simp only [expandedPairing, SignedPairing.boundaryExpandPartialPairing,
      SignedPairing.boundaryExpand_partner_interior, D.expandedSlotEquiv_interior e hO m,
      SignedPairing.partialContourPairing_partner]
    exact congrArg (fun k : Fin (D.residualLength (D.startEquiv e hO a)
        (m (D.startEquiv e hO a))) =>
      (⟨D.startEquiv e hO a, k.castSucc⟩ :
        SignedPairing.BoundarySlots (fun b => D.residualLength b (m b))))
      (D.independentContoursEquiv_partner e hO m T a i).symm

theorem expandedPairing_transpose (m : H.orientation.StartFlag → ℕ)
    (T : (D.pullback e).IndependentContours (fun a => m (D.startEquiv e hO a)))
    (x : SignedPairing.BoundarySlots
      (fun a => (D.pullback e).residualLength a (m (D.startEquiv e hO a)))) :
    ((D.pullback e).expandedPairing (fun a => m (D.startEquiv e hO a)) T).transpose x =
      (D.expandedPairing m (D.independentContoursEquiv e hO m T)).transpose
        (D.expandedSlotEquiv e hO m x) := by
  rcases x with ⟨a, j⟩
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [expandedPairing, SignedPairing.boundaryExpandPartialPairing,
      SignedPairing.boundaryExpand_transpose_last, D.expandedSlotEquiv_last e hO m] using
      D.pullback_corePairing_transpose e hO a
  · simpa only [expandedPairing, SignedPairing.boundaryExpandPartialPairing,
      SignedPairing.boundaryExpand_transpose_interior, D.expandedSlotEquiv_interior e hO m] using
      (D.independentContoursEquiv_transpose e hO m T a i).symm

/-- No local matching or retained terminal is replaced: the entire expanded
signed pairing is relabelled by the literal block-coordinate chart. -/
theorem expandedPairing_relabel (m : H.orientation.StartFlag → ℕ)
    (T : (D.pullback e).IndependentContours (fun a => m (D.startEquiv e hO a))) :
    ((D.pullback e).expandedPairing (fun a => m (D.startEquiv e hO a)) T).relabel
        (D.expandedSlotEquiv e hO m) =
      D.expandedPairing m (D.independentContoursEquiv e hO m T) := by
  apply contourNaturality_pairing_ext
  · apply Equiv.ext
    intro b
    obtain ⟨x, rfl⟩ := (D.expandedSlotEquiv e hO m).surjective b
    rw [SignedPairing.relabel_partner]
    exact D.expandedPairing_partner e hO m T x
  · funext b
    obtain ⟨x, rfl⟩ := (D.expandedSlotEquiv e hO m).surjective b
    rw [SignedPairing.relabel_transpose]
    exact D.expandedPairing_transpose e hO m T x

theorem expandedNext_naturality (m : H.orientation.StartFlag → ℕ)
    (x : SignedPairing.BoundarySlots
      (fun a => (D.pullback e).residualLength a (m (D.startEquiv e hO a)))) :
    D.expandedSlotEquiv e hO m
        (SignedPairing.boundaryExpandNext
          (fun a => (D.pullback e).residualLength a (m (D.startEquiv e hO a)))
          F.orientation.boundaryStep x) =
      SignedPairing.boundaryExpandNext (fun b => D.residualLength b (m b))
        H.orientation.boundaryStep (D.expandedSlotEquiv e hO m x) := by
  rcases x with ⟨a, j⟩
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [SignedPairing.boundaryExpandNext_apply_last,
      D.expandedSlotEquiv_last e hO m, D.expandedSlotEquiv_zero e hO m] using
      congrArg (fun b : H.orientation.StartFlag =>
        (⟨b, 0⟩ : SignedPairing.BoundarySlots (fun b => D.residualLength b (m b))))
        (D.pullback_boundaryStep e hO a)
  · rw [SignedPairing.boundaryExpandNext_apply_interior,
      D.expandedSlotEquiv_succ, D.expandedSlotEquiv_interior,
      SignedPairing.boundaryExpandNext_apply_interior]

theorem expandedNext_relabel (m : H.orientation.StartFlag → ℕ) :
    (D.expandedSlotEquiv e hO m).permCongr
        (SignedPairing.boundaryExpandNext
          (fun a => (D.pullback e).residualLength a (m (D.startEquiv e hO a)))
          F.orientation.boundaryStep) =
      SignedPairing.boundaryExpandNext (fun b => D.residualLength b (m b))
        H.orientation.boundaryStep := by
  apply Equiv.ext
  intro b
  obtain ⟨x, rfl⟩ := (D.expandedSlotEquiv e hO m).surjective b
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact D.expandedNext_naturality e hO m x

theorem expandedPhase_naturality (m : H.orientation.StartFlag → ℕ)
    (x : SignedPairing.BoundarySlots
      (fun a => (D.pullback e).residualLength a (m (D.startEquiv e hO a)))) :
    SignedPairing.boundaryExpandPhase (fun b => D.residualLength b (m b)) D.incomingPhase
        (D.expandedSlotEquiv e hO m x) =
      SignedPairing.boundaryExpandPhase
        (fun a => (D.pullback e).residualLength a (m (D.startEquiv e hO a)))
        (D.pullback e).incomingPhase x := by
  rcases x with ⟨a, j⟩
  change D.incomingPhase (D.startEquiv e hO a) + (j.val : ZMod (2 * K)) =
    (D.pullback e).incomingPhase a + (j.val : ZMod (2 * K))
  rw [D.pullback_incomingPhase e hO]

theorem expandedColor_naturality (m : H.orientation.StartFlag → ℕ)
    (x : SignedPairing.BoundarySlots
      (fun a => (D.pullback e).residualLength a (m (D.startEquiv e hO a)))) :
    SignedPairing.boundaryExpandColor (fun b => D.residualLength b (m b)) D.incomingPhase
        D.coreColor (D.expandedSlotEquiv e hO m x) =
      SignedPairing.boundaryExpandColor
        (fun a => (D.pullback e).residualLength a (m (D.startEquiv e hO a)))
        (D.pullback e).incomingPhase (D.pullback e).coreColor x := by
  rcases x with ⟨a, j⟩
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [D.expandedSlotEquiv_last e hO m, SignedPairing.boundaryExpandColor_last] using
      (D.pullback_coreColor e hO a).symm
  · simp only [D.expandedSlotEquiv_interior e hO m, SignedPairing.boundaryExpandColor_interior]
    change (ginibreLetter K
      (D.incomingPhase (D.startEquiv e hO a) + (i.val : ZMod (2 * K)))).1 =
      (ginibreLetter K ((D.pullback e).incomingPhase a + (i.val : ZMod (2 * K)))).1
    rw [D.pullback_incomingPhase e hO]

/-- The expanded comparison preserves all three literal flag moves. -/
def expandedFlagIso (m : H.orientation.StartFlag → ℕ)
    (T : (D.pullback e).IndependentContours (fun a => m (D.startEquiv e hO a))) :
    FlagIso
      (((D.pullback e).expandedPairing (fun a => m (D.startEquiv e hO a)) T).flagMap
        (SignedPairing.boundaryExpandNext
          (fun a => (D.pullback e).residualLength a (m (D.startEquiv e hO a)))
          F.orientation.boundaryStep))
      ((D.expandedPairing m (D.independentContoursEquiv e hO m T)).flagMap
        (SignedPairing.boundaryExpandNext (fun b => D.residualLength b (m b))
          H.orientation.boundaryStep)) := by
  have q := ((D.pullback e).expandedPairing (fun a => m (D.startEquiv e hO a)) T).relabelFlagIso
    (D.expandedSlotEquiv e hO m)
    (SignedPairing.boundaryExpandNext
      (fun a => (D.pullback e).residualLength a (m (D.startEquiv e hO a)))
      F.orientation.boundaryStep)
  rw [D.expandedPairing_relabel, D.expandedNext_relabel] at q
  exact q

end Contours
end LevelData
end
end GinibreProducts.Ribbon.RibbonColoredContours
