import GinibreProducts.Ribbon.PruningHistoryInvariants
import GinibreProducts.Ribbon.BoundaryEnumeration
import GinibreProducts.Ribbon.OrientedPresentation
import GinibreProducts.Ribbon.SignedTreeNoncrossing
import GinibreProducts.Ribbon.StartPresentation

/-! An actual attached tree occupies one contiguous interval of the original
directed face boundary. Its cut boundary changes the old successor only at
the unique return to its root. All interval coordinates are original flag
occurrences; equal vertex labels or matrix colours do not identify positions. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace BoundaryEnumeration

private theorem iterate_ne_predecessor {α : Type*} [Fintype α]
    (p : Equiv.Perm α) (root : α) (hcycle : ∀ x y : α, p.SameCycle x y)
    {k : ℕ} (hk : k + 1 < Fintype.card α) :
    (p^[k]) root ≠ p.symm root := by
  intro heq
  have hhit : (p^[k + 1]) root = root := by
    rw [Function.iterate_succ_apply', heq, p.apply_symm_apply]
  have hpow : (p ^ (k + 1)) root = (p ^ 0) root := by
    simpa only [Equiv.Perm.coe_pow, Function.iterate_zero, id_eq] using hhit
  have hmod := ((isCycleOn p hcycle).pow_apply_eq_pow_apply (Finset.mem_univ root)).mp hpow
  change (k + 1) % (Finset.univ : Finset α).card =
    0 % (Finset.univ : Finset α).card at hmod
  rw [Finset.card_univ, Nat.mod_eq_of_lt hk, Nat.zero_mod] at hmod
  omega

/-- A circuit whose embedded successor changes only at the root wrap agrees
with the old successor through all its original, distinct circuit positions. -/
theorem iterateEmbedding_before_wrap {α β : Type*} [Fintype α]
    (p : Equiv.Perm α) (q : Equiv.Perm β) (embedding : α ↪ β) (root : α)
    (hcycle : ∀ x y : α, p.SameCycle x y)
    (hstep : ∀ f : α, f ≠ p.symm root → embedding (p f) = q (embedding f))
    (k : ℕ) (hk : k < Fintype.card α) :
    embedding ((p^[k]) root) = (q^[k]) (embedding root) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hprev := ih (by omega)
      rw [Function.iterate_succ_apply',
        hstep _ (iterate_ne_predecessor p root hcycle hk), hprev,
        Function.iterate_succ_apply']

end BoundaryEnumeration

namespace AttachedTreeBoundary

/-- Auxiliary raw roles can always be chosen on the original strip pairs.
They are used only to invoke the generic signed-tree criterion; the matching
of side occurrences remains the literal original strip matching. -/
def canonicalRawEndpointColoring (F : FiniteOrientedRibbon) : RawEndpointColoring F.map := by
  classical
  let index := Fintype.equivFin F.graph.Dart
  refine
    { raw := fun f => decide ((index (F.graph.edgeFlip
        (AttachedTreeFlagMap.ownDart F f))).val <
          (index (AttachedTreeFlagMap.ownDart F f)).val)
      along := ?_
      strip := ?_ }
  · intro f
    let d := AttachedTreeFlagMap.ownDart F f
    change decide ((index (F.graph.edgeFlip (F.graph.edgeFlip d))).val <
        (index (F.graph.edgeFlip d)).val) =
      !decide ((index (F.graph.edgeFlip d)).val < (index d).val)
    rw [F.graph.edgeFlip_edgeFlip]
    have hne : (index (F.graph.edgeFlip d)).val ≠ (index d).val := by
      intro h
      exact F.graph.fixedpointfree d (index.injective (Fin.ext h))
    by_cases hlt : (index (F.graph.edgeFlip d)).val < (index d).val
    · have hrev : ¬(index d).val < (index (F.graph.edgeFlip d)).val := by omega
      simp only [hlt, hrev, decide_true, decide_false, Bool.not_true]
    · have hrev : (index d).val < (index (F.graph.edgeFlip d)).val := by omega
      simp only [hlt, hrev, decide_true, decide_false, Bool.not_false]
  · intro f
    have heq : AttachedTreeFlagMap.ownDart F (F.map.r2 f) =
        AttachedTreeFlagMap.ownDart F f :=
      Quotient.sound (Or.inr (F.map.involutive2 f))
    change decide ((index (F.graph.edgeFlip
        (AttachedTreeFlagMap.ownDart F (F.map.r2 f)))).val <
          (index (AttachedTreeFlagMap.ownDart F (F.map.r2 f))).val) = _
    rw [heq]

/-- One actual pruning witness supplies every boundary invariant used by
the attached-tree cut. The graph and contour conclusions are derived below. -/
structure Data (F : FiniteOrientedRibbon) where
  core : FiniteOrientedRibbon
  transport : RibbonPruningTransport F core
  incidence : FiniteMultigraph.IncidenceEquiv core.graph
    (F.graph.inducedGraph F.graph.twoCoreVertices)
  natural : transport.IncidenceNaturality F.graph
    (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) incidence
  history : transport.IsLeafPruning
  connected : F.graph.Connected
  core_nonempty : F.graph.twoCoreVertices.Nonempty
  vertex : F.graph.Vertex
  outside : vertex ∉ F.graph.twoCoreVertices

def Data.ofWitness {F H : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)
    (e : FiniteMultigraph.IncidenceEquiv H.graph
      (F.graph.inducedGraph F.graph.twoCoreVertices))
    (hNatural : t.IncidenceNaturality F.graph
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph) e)
    (history : t.IsLeafPruning) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) : Data F :=
  ⟨H, t, e, hNatural, history, hconn, hcore, x, hx⟩

theorem exists_data (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) : Nonempty (Data F) := by
  obtain ⟨H, e, t, hNatural, hHistory⟩ :=
    F.graph.exists_ribbon_after_reduction_with_history
      F.graph.exists_reduction_to_twoCore
      ((F.graph.connected_iff_isInducedConnected_univ).mp hconn)
      F.graph.twoCore_isTwoClosed hcore F
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph)
  exact ⟨⟨H, t, e, hNatural, hHistory, hconn, hcore, x, hx⟩⟩

theorem exists_data_at (F : FiniteOrientedRibbon) (hconn : F.graph.Connected)
    (hcore : F.graph.twoCoreVertices.Nonempty) (x : F.graph.Vertex)
    (hx : x ∉ F.graph.twoCoreVertices) : ∃ D : Data F, D.vertex = x := by
  obtain ⟨H, e, t, hNatural, hHistory⟩ :=
    F.graph.exists_ribbon_after_reduction_with_history
      F.graph.exists_reduction_to_twoCore
      ((F.graph.connected_iff_isInducedConnected_univ).mp hconn)
      F.graph.twoCore_isTwoClosed hcore F
      (FiniteMultigraph.IncidenceEquiv.induced_univ F.graph)
  exact ⟨Data.ofWitness t e hNatural hHistory hconn hcore x hx, rfl⟩

namespace Data

variable {F : FiniteOrientedRibbon} (D : Data F)

abbrev cut : FiniteOrientedRibbon :=
  AttachedTreeFlagMap.ribbon D.natural D.history.deletedStripOrientation D.vertex

abbrev component : Finset F.graph.Vertex := F.graph.outsideCoreComponent D.vertex

def rootFlag : D.cut.Flag :=
  AttachedTreeFlagMap.rootFlag F D.connected D.core_nonempty D.vertex D.outside

def rootStart : D.cut.orientation.StartFlag :=
  D.cut.orientation.cornerStartEquiv (Quotient.mk D.cut.map.cornerSetoid D.rootFlag)

def startEmbedding : D.cut.orientation.StartFlag ↪ F.orientation.StartFlag where
  toFun f := ⟨f.val.val, f.property⟩
  inj' f g h := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : F.orientation.StartFlag => z.val) h

@[simp] theorem startEmbedding_val (f : D.cut.orientation.StartFlag) :
    (D.startEmbedding f).val = f.val.val := rfl

theorem rootStart_not_mem :
    AttachedTreeFlagMap.ownVertex F D.rootStart.val.val ∉ D.component := by
  have hroot := AttachedTreeFlagMap.rootFlag_not_mem F D.connected D.core_nonempty
    D.vertex D.outside
  change AttachedTreeFlagMap.ownVertex F
    (InvolutionPairColoring.start D.cut.map.r1 D.cut.orientation.endpoint D.rootFlag).val ∉
      D.component
  cases h : D.cut.orientation.endpoint D.rootFlag with
  | false =>
      rw [InvolutionPairColoring.start_of_false D.cut.map.r1 D.cut.orientation.endpoint h]
      exact hroot
  | true =>
      rw [InvolutionPairColoring.start_of_true D.cut.map.r1 D.cut.orientation.endpoint h]
      change AttachedTreeFlagMap.ownVertex F
        (AttachedTreeFlagMap.raw1 F D.vertex D.rootFlag.val) ∉ D.component
      rw [AttachedTreeFlagMap.ownVertex_raw1]
      exact hroot

private theorem outside_dart_eq_root (f : D.cut.Flag)
    (hf : AttachedTreeFlagMap.ownVertex F f.val ∉ D.component) :
    AttachedTreeFlagMap.ownDart F f.val = AttachedTreeFlagMap.ownDart F D.rootFlag.val := by
  have hother : AttachedTreeFlagMap.ownVertex F (F.map.r0 f.val) ∈ D.component :=
    f.property.resolve_left hf
  have hcore := AttachedTreeFlagMap.ownVertex_mem_core_of_not_mem F D.vertex f hf
  have hroot : AttachedTreeFlagMap.ownDart F (F.map.r0 f.val) =
      F.graph.outsideCoreRootDart D.connected D.core_nonempty D.vertex D.outside := by
    apply F.graph.outsideCoreRootDart_unique D.connected D.core_nonempty D.vertex D.outside
    · exact hother
    · change AttachedTreeFlagMap.ownVertex F (F.map.r0 (F.map.r0 f.val)) ∈
        F.graph.twoCoreVertices
      rw [F.map.involutive0 f.val]
      exact hcore
  have hflip := congrArg F.graph.edgeFlip hroot
  change AttachedTreeFlagMap.ownDart F (F.map.r0 (F.map.r0 f.val)) =
    F.graph.edgeFlip (F.graph.outsideCoreRootDart
      D.connected D.core_nonempty D.vertex D.outside) at hflip
  rw [F.map.involutive0 f.val] at hflip
  exact hflip.trans (AttachedTreeFlagMap.rootOldFlag_dart F D.connected D.core_nonempty
    D.vertex D.outside).symm

theorem corner_eq_root_of_not_mem (f : D.cut.Flag)
    (hf : AttachedTreeFlagMap.ownVertex F f.val ∉ D.component) :
    (Quotient.mk D.cut.map.cornerSetoid f : D.cut.map.Corner) =
      Quotient.mk D.cut.map.cornerSetoid D.rootFlag := by
  have h := Quotient.exact (D.outside_dart_eq_root f hf)
  change f.val = D.rootFlag.val ∨ F.map.r2 f.val = D.rootFlag.val at h
  rcases h with h | h
  · exact congrArg (Quotient.mk D.cut.map.cornerSetoid) (Subtype.ext h)
  · apply Quotient.sound
    apply Or.inr
    exact (AttachedTreeFlagMap.map_r1_of_not_mem F D.vertex f hf).trans (Subtype.ext h)

/-- There is exactly one start-coloured occurrence at the cut root. -/
theorem start_eq_root_of_not_mem (f : D.cut.orientation.StartFlag)
    (hf : AttachedTreeFlagMap.ownVertex F f.val.val ∉ D.component) : f = D.rootStart := by
  calc
    f = D.cut.orientation.cornerStartEquiv
        (Quotient.mk D.cut.map.cornerSetoid f.val) :=
      (D.cut.orientation.cornerStartEquiv.apply_symm_apply f).symm
    _ = D.cut.orientation.cornerStartEquiv
        (Quotient.mk D.cut.map.cornerSetoid D.rootFlag) :=
      congrArg D.cut.orientation.cornerStartEquiv (D.corner_eq_root_of_not_mem f.val hf)
    _ = D.rootStart := rfl

/-- Only the last step of the cut circuit changes the original successor. -/
theorem stepEmbedding_of_ne_wrap (f : D.cut.orientation.StartFlag)
    (hf : f ≠ D.cut.orientation.boundaryStep.symm D.rootStart) :
    D.startEmbedding (D.cut.orientation.boundaryStep f) =
      F.orientation.boundaryStep (D.startEmbedding f) := by
  classical
  have hend : AttachedTreeFlagMap.ownVertex F (F.map.r0 f.val.val) ∈ D.component := by
    by_contra hn
    have hstepOutside : AttachedTreeFlagMap.ownVertex F
        (D.cut.orientation.boundaryStep f).val.val ∉ D.component := by
      change AttachedTreeFlagMap.ownVertex F
        (AttachedTreeFlagMap.raw1 F D.vertex (F.map.r0 f.val.val)) ∉ D.component
      simpa only [AttachedTreeFlagMap.ownVertex_raw1] using hn
    have hroot := D.start_eq_root_of_not_mem (D.cut.orientation.boundaryStep f) hstepOutside
    apply hf
    exact (D.cut.orientation.boundaryStep.symm_apply_apply f).symm.trans
      (congrArg D.cut.orientation.boundaryStep.symm hroot)
  apply Subtype.ext
  change AttachedTreeFlagMap.raw1 F D.vertex (F.map.r0 f.val.val) =
    F.map.r1 (F.map.r0 f.val.val)
  exact AttachedTreeFlagMap.raw1_of_mem F D.vertex hend

theorem stepEmbedding_wrap :
    D.startEmbedding (D.cut.orientation.boundaryStep
      (D.cut.orientation.boundaryStep.symm D.rootStart)) = D.startEmbedding D.rootStart := by
  rw [D.cut.orientation.boundaryStep.apply_symm_apply]

def faceEquiv : D.cut.map.Face ≃ PUnit.{1} :=
  Classical.choice (D.cut.tree_faceEquiv_punit
    (AttachedTreeFlagMap.ribbon_connected D.natural D.history.deletedStripOrientation
      D.connected D.core_nonempty D.vertex D.outside)
    (AttachedTreeFlagMap.ribbon_defect D.natural D.history.deletedStripOrientation
      D.connected D.core_nonempty D.vertex D.outside))

local instance cutStartFintype : Fintype D.cut.orientation.StartFlag := Fintype.ofFinite _
local instance cutStartNonempty : Nonempty D.cut.orientation.StartFlag := ⟨D.rootStart⟩

abbrev length : ℕ := Fintype.card D.cut.orientation.StartFlag

theorem length_pos : 0 < D.length := Fintype.card_pos_iff.mpr ⟨D.rootStart⟩

local instance cutLengthNeZero : NeZero D.length := ⟨ne_of_gt D.length_pos⟩

theorem cut_sameCycle (f g : D.cut.orientation.StartFlag) :
    D.cut.orientation.boundaryStep.SameCycle f g :=
  (D.cut.orientation.face_iff_boundaryStep_sameCycle f g).mp
    (Quotient.exact (D.faceEquiv.injective (Subsingleton.elim _ _)))

theorem startEmbedding_iterate (k : ℕ) (hk : k < D.length) :
    D.startEmbedding ((D.cut.orientation.boundaryStep^[k]) D.rootStart) =
      (F.orientation.boundaryStep^[k]) (D.startEmbedding D.rootStart) :=
  BoundaryEnumeration.iterateEmbedding_before_wrap D.cut.orientation.boundaryStep
    F.orientation.boundaryStep D.startEmbedding D.rootStart D.cut_sameCycle
    D.stepEmbedding_of_ne_wrap k hk

def circuit : ZMod D.length ≃ D.cut.orientation.StartFlag :=
  D.cut.orientation.oneFaceEnumeration D.faceEquiv D.rootStart

@[simp] theorem circuit_zero : D.circuit 0 = D.rootStart :=
  D.cut.orientation.oneFaceEnumeration_zero D.faceEquiv D.rootStart

theorem circuit_add_one (i : ZMod D.length) :
    D.circuit (i + 1) = D.cut.orientation.boundaryStep (D.circuit i) :=
  D.cut.orientation.oneFaceEnumeration_add_one D.faceEquiv D.rootStart i

theorem circuit_apply (i : ZMod D.length) :
    D.circuit i = (D.cut.orientation.boundaryStep^[i.val]) D.rootStart := by
  change (D.cut.orientation.boundaryStep ^ i.val) D.rootStart = _
  rw [Equiv.Perm.coe_pow]

/-- Each genuine cut-tree slot is the same original boundary occurrence
at its original forward distance from the attachment. -/
theorem circuit_embedding (i : ZMod D.length) :
    D.startEmbedding (D.circuit i) =
      (F.orientation.boundaryStep^[i.val]) (D.startEmbedding D.rootStart) := by
  rw [D.circuit_apply]
  exact D.startEmbedding_iterate i.val i.val_lt

def intervalPoint (i : Fin D.length) : F.orientation.StartFlag :=
  D.startEmbedding ((D.cut.orientation.boundaryStep^[i.val]) D.rootStart)

theorem intervalPoint_old_iterate (i : Fin D.length) :
    D.intervalPoint i =
      (F.orientation.boundaryStep^[i.val]) (D.startEmbedding D.rootStart) :=
  D.startEmbedding_iterate i.val i.isLt

theorem intervalPoint_injective : Function.Injective D.intervalPoint := by
  intro i j hij
  apply Fin.ext
  have hp := D.startEmbedding.injective hij
  have hp' : (D.cut.orientation.boundaryStep ^ i.val) D.rootStart =
      (D.cut.orientation.boundaryStep ^ j.val) D.rootStart := by
    simpa only [Equiv.Perm.coe_pow] using hp
  have hm := ((BoundaryEnumeration.isCycleOn D.cut.orientation.boundaryStep D.cut_sameCycle).pow_apply_eq_pow_apply
    (Finset.mem_univ D.rootStart)).mp hp'
  change i.val % (Finset.univ : Finset D.cut.orientation.StartFlag).card =
    j.val % (Finset.univ : Finset D.cut.orientation.StartFlag).card at hm
  simpa only [Finset.card_univ, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hm

def intervalToCarrier (i : Fin D.length) :
    {f : F.orientation.StartFlag // AttachedTreeFlagMap.AliveS F D.vertex f.val} :=
  ⟨D.intervalPoint i, ((D.cut.orientation.boundaryStep^[i.val]) D.rootStart).val.property⟩

theorem intervalToCarrier_injective : Function.Injective D.intervalToCarrier := by
  intro i j h
  exact D.intervalPoint_injective (congrArg Subtype.val h)

theorem intervalToCarrier_surjective : Function.Surjective D.intervalToCarrier := by
  intro f
  let q : D.cut.orientation.StartFlag := ⟨⟨f.val.val, f.property⟩, f.val.property⟩
  obtain ⟨i, hi⟩ := D.circuit.surjective q
  refine ⟨⟨i.val, i.val_lt⟩, ?_⟩
  apply Subtype.ext
  change D.startEmbedding ((D.cut.orientation.boundaryStep^[i.val]) D.rootStart) = f.val
  rw [← D.circuit_apply i, hi]
  rfl

/-- The complete paired component is one literal contiguous boundary
substring, with every original side occurrence appearing once. -/
def intervalEquiv : Fin D.length ≃
    {f : F.orientation.StartFlag // AttachedTreeFlagMap.AliveS F D.vertex f.val} :=
  Equiv.ofBijective D.intervalToCarrier
    ⟨D.intervalToCarrier_injective, D.intervalToCarrier_surjective⟩

theorem intervalEquiv_val (i : Fin D.length) :
    (D.intervalEquiv i).val =
      (F.orientation.boundaryStep^[i.val]) (D.startEmbedding D.rootStart) :=
  D.intervalPoint_old_iterate i

def rawColoring (R : RawEndpointColoring F.map) : RawEndpointColoring D.cut.map where
  raw f := R.raw f.val
  along f := R.along f.val
  strip f := R.strip f.val

theorem circuit_permCongr :
    D.circuit.symm.permCongr D.cut.orientation.boundaryStep =
      SignedPairing.cyclicNext D.length := by
  ext i
  change D.circuit.symm (D.cut.orientation.boundaryStep (D.circuit i)) = i + 1
  rw [← D.circuit_add_one, D.circuit.symm_apply_apply]

/-- The literal original strip matching written in the actual cut boundary
coordinates. The raw coloring changes only its auxiliary transpose signs. -/
def pairing (R : RawEndpointColoring F.map) : SignedPairing (ZMod D.length) :=
  (D.cut.orientation.startPairing (D.rawColoring R)).relabel D.circuit.symm

def pairingFlagIso (R : RawEndpointColoring F.map) :
    FlagIso D.cut.map ((D.pairing R).flagMap (SignedPairing.cyclicNext D.length)) := by
  let E := (D.cut.orientation.startPairingFlagIso (D.rawColoring R)).trans
    ((D.cut.orientation.startPairing (D.rawColoring R)).relabelFlagIso
      D.circuit.symm D.cut.orientation.boundaryStep)
  have hnext := D.circuit_permCongr
  change FlagIso D.cut.map ((D.pairing R).flagMap
    (D.circuit.symm.permCongr D.cut.orientation.boundaryStep)) at E
  rw [hnext] at E
  exact E

theorem pairing_connected (R : RawEndpointColoring F.map) :
    ((D.pairing R).flagMap (SignedPairing.cyclicNext D.length)).toMultigraph.Connected :=
  (D.pairingFlagIso R).incidenceEquiv.connected_map
    (AttachedTreeFlagMap.ribbon_connected D.natural D.history.deletedStripOrientation
      D.connected D.core_nonempty D.vertex D.outside)

theorem pairing_defect (R : RawEndpointColoring F.map) :
    ((D.pairing R).flagMap (SignedPairing.cyclicNext D.length)).toMultigraph.defect = -1 :=
  (D.pairingFlagIso R).incidenceEquiv.defect_eq.symm.trans
    (AttachedTreeFlagMap.ribbon_defect D.natural D.history.deletedStripOrientation
      D.connected D.core_nonempty D.vertex D.outside)

/-- Noncrossing is derived from the actual tree graph of this substring. -/
theorem pairing_noncrossing (R : RawEndpointColoring F.map) (a c : ZMod D.length) :
    ¬ GinibreProducts.Series.TreeContour.Crossing a ((D.pairing R).partner a)
      c ((D.pairing R).partner c) :=
  (D.pairing R).noncrossing_of_tree (D.pairing_connected R) (D.pairing_defect R) a c

def sideEmbedding : D.cut.map.Side ↪ F.map.Side where
  toFun := Quotient.lift (fun f => Quotient.mk F.map.sideSetoid f.val) (by
    intro f g h
    apply Quotient.sound
    change f = g ∨ D.cut.map.r0 f = g at h
    change f.val = g.val ∨ F.map.r0 f.val = g.val
    rcases h with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h))
  inj' a b h := by
    induction a using Quotient.inductionOn with
    | h f =>
        induction b using Quotient.inductionOn with
        | h g =>
            have hr := Quotient.exact h
            change f.val = g.val ∨ F.map.r0 f.val = g.val at hr
            apply Quotient.sound
            change f = g ∨ D.cut.map.r0 f = g
            rcases hr with hr | hr
            · exact Or.inl (Subtype.ext hr)
            · exact Or.inr (Subtype.ext hr)

theorem sideEmbedding_partner (s : D.cut.map.Side) :
    D.sideEmbedding (D.cut.map.stripSidePartner s) =
      F.map.stripSidePartner (D.sideEmbedding s) := by
  induction s using Quotient.inductionOn with
  | h f => rfl

def oldSideAt (i : ZMod D.length) : F.map.Side :=
  D.sideEmbedding (D.cut.orientation.sideStartEquiv.symm (D.circuit i))

@[simp] theorem oldSideAt_eq_start (i : ZMod D.length) :
    D.oldSideAt i =
      Quotient.mk F.map.sideSetoid (D.startEmbedding (D.circuit i)).val := rfl

theorem oldSideAt_injective : Function.Injective D.oldSideAt :=
  D.sideEmbedding.injective.comp
    (D.cut.orientation.sideStartEquiv.symm.injective.comp D.circuit.injective)

theorem oldSideAt_old_iterate (i : ZMod D.length) :
    D.oldSideAt i = Quotient.mk F.map.sideSetoid
      ((F.orientation.boundaryStep^[i.val]) (D.startEmbedding D.rootStart)).val := by
  rw [D.oldSideAt_eq_start, D.circuit_embedding]

/-- Both matched positions in the literal substring are the two original
side occurrences of the same original strip. -/
theorem oldSideAt_partner (R : RawEndpointColoring F.map) (i : ZMod D.length) :
    D.oldSideAt ((D.pairing R).partner i) = F.map.stripSidePartner (D.oldSideAt i) := by
  have hpartner : D.circuit ((D.pairing R).partner i) =
      (D.cut.orientation.startPairing (D.rawColoring R)).partner (D.circuit i) := by
    change D.circuit (D.circuit.symm
      ((D.cut.orientation.startPairing (D.rawColoring R)).partner (D.circuit i))) = _
    rw [D.circuit.apply_symm_apply]
  change D.sideEmbedding (D.cut.orientation.sideStartEquiv.symm
      (D.circuit ((D.pairing R).partner i))) = _
  rw [hpartner, D.cut.orientation.startPairing_partner_side, D.sideEmbedding_partner]
  rfl

/-- The uncolored contour of the actual component substring. No period or
matrix-word condition is imposed at the artificial root turn. -/
def contour : GinibreProducts.Series.TreeContour.Contour D.length where
  partner := (D.pairing (canonicalRawEndpointColoring F)).partner
  involutive := (D.pairing (canonicalRawEndpointColoring F)).involutive
  no_fixed := (D.pairing (canonicalRawEndpointColoring F)).free
  noncrossing := D.pairing_noncrossing (canonicalRawEndpointColoring F)

theorem contour_partner_oldSideAt (i : ZMod D.length) :
    D.oldSideAt (D.contour.partner i) = F.map.stripSidePartner (D.oldSideAt i) :=
  D.oldSideAt_partner (canonicalRawEndpointColoring F) i

theorem contour_noncrossing (a c : ZMod D.length) :
    ¬ GinibreProducts.Series.TreeContour.Crossing a (D.contour.partner a)
      c (D.contour.partner c) := D.contour.noncrossing a c

end Data
end AttachedTreeBoundary
end
end GinibreProducts.Ribbon
