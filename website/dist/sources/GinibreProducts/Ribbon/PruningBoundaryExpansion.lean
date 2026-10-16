import GinibreProducts.Ribbon.PruningBoundaryCoordinates
import GinibreProducts.Ribbon.StartPresentation
import GinibreProducts.Ribbon.BoundaryExpansion

/-!
# Expansion coordinates for the original signed boundary

The block carrier has one last, retained core side and a finite interval of
deleted sides before it.  Its chart is the actual gap enumeration, so the
expanded successor reconstructs the original boundary permutation.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonPruningTransport
noncomputable section

variable {F H : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)

def restrictRaw (R : RawEndpointColoring F.map) : RawEndpointColoring H.map where
  raw f := R.raw (t.inclusion f)
  along f := by
    rw [t.along, R.along]
  strip f := by
    rw [t.strip, R.strip]

theorem startPairing_partner_inclusion (R : RawEndpointColoring F.map)
    (h : H.orientation.StartFlag) :
    t.startFlagEmbedding ((H.orientation.startPairing (t.restrictRaw R)).partner h) =
      (F.orientation.startPairing R).partner (t.startFlagEmbedding h) := by
  apply Subtype.ext
  change t.inclusion
      (InvolutionPairColoring.start H.map.r0 H.orientation.endpoint (H.map.r2 h.val)) =
    InvolutionPairColoring.start F.map.r0 F.orientation.endpoint
      (F.map.r2 (t.inclusion h.val))
  unfold InvolutionPairColoring.start
  rw [← t.strip h.val, ← t.orientation (H.map.r2 h.val)]
  by_cases hb : H.orientation.endpoint (H.map.r2 h.val) = true
  · simp only [if_pos hb]
    exact t.along _
  · simp only [if_neg hb]

theorem startPairing_transpose_inclusion (R : RawEndpointColoring F.map)
    (h : H.orientation.StartFlag) :
    (H.orientation.startPairing (t.restrictRaw R)).transpose h =
      (F.orientation.startPairing R).transpose (t.startFlagEmbedding h) := by
  rw [H.orientation.startPairing_transpose, F.orientation.startPairing_transpose]
  rfl

def expansionLength (h : H.orientation.StartFlag) : ℕ := t.cornerGapLength h - 1

theorem expansionLength_add_one (h : H.orientation.StartFlag) :
    t.expansionLength h + 1 = t.cornerGapLength h := by
  dsimp [expansionLength]
  have := t.cornerGapLength_pos h
  omega

def expansionStartEquiv (hSides : t.ContractsDeletedSides) :
    SignedPairing.BoundarySlots t.expansionLength ≃ F.orientation.StartFlag :=
  (Equiv.sigmaCongrRight fun h => finCongr (t.expansionLength_add_one h)).trans
    (t.startGapEquiv hSides)

theorem expansionStartEquiv_val (hSides : t.ContractsDeletedSides)
    (h : H.orientation.StartFlag) (i : Fin (t.expansionLength h + 1)) :
    t.expansionStartEquiv hSides ⟨h, i⟩ =
      (F.orientation.boundaryStep^[i.val + 1])
        (FirstReturn.previousRetained F.orientation.boundaryStep
          (Set.range t.startFlagEmbedding) (t.retainedStart h)).val := rfl

theorem expansionStartEquiv_last (hSides : t.ContractsDeletedSides)
    (h : H.orientation.StartFlag) :
    t.expansionStartEquiv hSides ⟨h, Fin.last (t.expansionLength h)⟩ =
      t.startFlagEmbedding h := by
  rw [t.expansionStartEquiv_val]
  change (F.orientation.boundaryStep^[t.expansionLength h + 1])
    (FirstReturn.previousRetained F.orientation.boundaryStep
      (Set.range t.startFlagEmbedding) (t.retainedStart h)).val = _
  rw [t.expansionLength_add_one]
  exact FirstReturn.previousRetained_hit F.orientation.boundaryStep
    (Set.range t.startFlagEmbedding) (t.retainedStart h)

/-- The reconstructed successor is exactly the original prescribed
successor under the literal gap chart. -/
theorem expansionStartEquiv_next (hSides : t.ContractsDeletedSides)
    (hreturn : t.FirstReturnCompatible)
    (a : SignedPairing.BoundarySlots t.expansionLength) :
    t.expansionStartEquiv hSides
        (SignedPairing.boundaryExpandNext t.expansionLength H.orientation.boundaryStep a) =
      F.orientation.boundaryStep (t.expansionStartEquiv hSides a) := by
  rcases a with ⟨h, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [SignedPairing.boundaryExpandNext_apply_last, t.expansionStartEquiv_last,
      t.expansionStartEquiv_val, t.previousRetained_retainedStart hreturn]
    rfl
  · rw [SignedPairing.boundaryExpandNext_apply_interior,
      t.expansionStartEquiv_val, t.expansionStartEquiv_val]
    change (F.orientation.boundaryStep^[i.val + 1 + 1]) _ =
      F.orientation.boundaryStep ((F.orientation.boundaryStep^[i.val + 1]) _)
    exact Function.iterate_succ_apply' _ _ _

theorem expansionStartEquiv_permCongr_next (hSides : t.ContractsDeletedSides)
    (hreturn : t.FirstReturnCompatible) :
    (t.expansionStartEquiv hSides).permCongr
        (SignedPairing.boundaryExpandNext t.expansionLength H.orientation.boundaryStep) =
      F.orientation.boundaryStep := by
  apply Equiv.ext
  intro f
  change t.expansionStartEquiv hSides
      (SignedPairing.boundaryExpandNext t.expansionLength H.orientation.boundaryStep
        ((t.expansionStartEquiv hSides).symm f)) = F.orientation.boundaryStep f
  rw [t.expansionStartEquiv_next hSides hreturn, Equiv.apply_symm_apply]

/-- The side occurrences in a deleted interval, indexed directly by its
actual reduced start flag.  The finite cast changes no position value. -/
def expansionBlockSideEquiv (hSides : t.ContractsDeletedSides)
    (h : H.orientation.StartFlag) :
    Fin (t.expansionLength h) ≃ t.DeletedSidesAt (H.orientation.sideStartEquiv.symm h) :=
  (finCongr (congrArg (fun z => t.cornerGapLength z - 1)
    (H.orientation.sideStartEquiv.apply_symm_apply h))).symm.trans
      (t.deletedSideIntervalEquiv hSides (H.orientation.sideStartEquiv.symm h))

def expansionBlockPairing (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (R : RawEndpointColoring F.map)
    (h : H.orientation.StartFlag) : SignedPairing (Fin (t.expansionLength h)) :=
  (t.fibrePairing hEdges hSides R (H.orientation.sideStartEquiv.symm h)).relabel
    (t.expansionBlockSideEquiv hSides h).symm

def expansionPairing (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (R : RawEndpointColoring F.map) :
    SignedPairing (SignedPairing.BoundarySlots t.expansionLength) :=
  (H.orientation.startPairing (t.restrictRaw R)).boundaryExpand t.expansionLength
    (t.expansionBlockPairing hEdges hSides R)

theorem expansionBlockSide_start (hSides : t.ContractsDeletedSides)
    (h : H.orientation.StartFlag) (i : Fin (t.expansionLength h)) :
    F.orientation.sideStartEquiv (t.expansionBlockSideEquiv hSides h i).val =
      t.expansionStartEquiv hSides ⟨h, i.castSucc⟩ := by
  let j : Fin (t.cornerGapLength
      (H.orientation.sideStartEquiv (H.orientation.sideStartEquiv.symm h)) - 1) :=
    (finCongr (congrArg (fun z => t.cornerGapLength z - 1)
      (H.orientation.sideStartEquiv.apply_symm_apply h))).symm i
  change F.orientation.sideStartEquiv
      (t.deletedSideIntervalEquiv hSides (H.orientation.sideStartEquiv.symm h) j).val =
    t.expansionStartEquiv hSides ⟨h, i.castSucc⟩
  rw [t.deletedSideIntervalEquiv_start, t.expansionStartEquiv_val]
  have hj : j.val = i.val := rfl
  simp only [hj, Equiv.apply_symm_apply, Fin.val_castSucc]

theorem expansionBlockPairing_partner_original (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (R : RawEndpointColoring F.map)
    (h : H.orientation.StartFlag) (i : Fin (t.expansionLength h)) :
    (t.expansionBlockSideEquiv hSides h
      ((t.expansionBlockPairing hEdges hSides R h).partner i)).val =
        F.map.stripSidePartner (t.expansionBlockSideEquiv hSides h i).val := by
  change ((t.expansionBlockSideEquiv hSides h)
    ((t.expansionBlockSideEquiv hSides h).symm
      ((t.fibrePairing hEdges hSides R (H.orientation.sideStartEquiv.symm h)).partner
        (t.expansionBlockSideEquiv hSides h i)))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Pairing the reconstructed block positions reproduces the original Wick
partner, including the retained core partner and every deleted strip. -/
theorem expansionPairing_partner (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (R : RawEndpointColoring F.map)
    (a : SignedPairing.BoundarySlots t.expansionLength) :
    t.expansionStartEquiv hSides ((t.expansionPairing hEdges hSides R).partner a) =
      (F.orientation.startPairing R).partner (t.expansionStartEquiv hSides a) := by
  rcases a with ⟨h, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · change t.expansionStartEquiv hSides
        (((H.orientation.startPairing (t.restrictRaw R)).boundaryExpand t.expansionLength
          (t.expansionBlockPairing hEdges hSides R)).partner
            ⟨h, Fin.last (t.expansionLength h)⟩) = _
    rw [SignedPairing.boundaryExpand_partner_last, t.expansionStartEquiv_last,
      t.expansionStartEquiv_last]
    exact t.startPairing_partner_inclusion R h
  · change t.expansionStartEquiv hSides
        (((H.orientation.startPairing (t.restrictRaw R)).boundaryExpand t.expansionLength
          (t.expansionBlockPairing hEdges hSides R)).partner ⟨h, i.castSucc⟩) = _
    rw [SignedPairing.boundaryExpand_partner_interior]
    apply F.orientation.sideStartEquiv.symm.injective
    rw [← t.expansionBlockSide_start, ← t.expansionBlockSide_start,
      F.orientation.startPairing_partner_side,
      F.orientation.sideStartEquiv.symm_apply_apply,
      F.orientation.sideStartEquiv.symm_apply_apply]
    exact t.expansionBlockPairing_partner_original hEdges hSides R h i

theorem expansionPairing_transpose (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (R : RawEndpointColoring F.map)
    (a : SignedPairing.BoundarySlots t.expansionLength) :
    (t.expansionPairing hEdges hSides R).transpose a =
      (F.orientation.startPairing R).transpose (t.expansionStartEquiv hSides a) := by
  rcases a with ⟨h, i⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · change ((H.orientation.startPairing (t.restrictRaw R)).boundaryExpand t.expansionLength
        (t.expansionBlockPairing hEdges hSides R)).transpose
          ⟨h, Fin.last (t.expansionLength h)⟩ = _
    rw [SignedPairing.boundaryExpand_transpose_last, t.expansionStartEquiv_last]
    exact t.startPairing_transpose_inclusion R h
  · change ((H.orientation.startPairing (t.restrictRaw R)).boundaryExpand t.expansionLength
        (t.expansionBlockPairing hEdges hSides R)).transpose ⟨h, i.castSucc⟩ = _
    rw [SignedPairing.boundaryExpand_transpose_interior,
      F.orientation.startPairing_transpose]
    change R.raw (F.orientation.sideStartEquiv
      (t.expansionBlockSideEquiv hSides h i).val).val = _
    rw [t.expansionBlockSide_start]

private theorem expansion_pairing_ext {α : Type*} {P Q : SignedPairing α}
    (hp : P.partner = Q.partner) (ht : P.transpose = Q.transpose) : P = Q := by
  cases P
  cases Q
  cases hp
  cases ht
  rfl

/-- Relabelling the reconstructed signed matching by its literal interval
chart gives exactly the original signed matching, not merely its counts. -/
theorem expansionPairing_relabel (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (R : RawEndpointColoring F.map) :
    (t.expansionPairing hEdges hSides R).relabel (t.expansionStartEquiv hSides) =
      F.orientation.startPairing R := by
  apply expansion_pairing_ext
  · apply Equiv.ext
    intro f
    obtain ⟨a, rfl⟩ := (t.expansionStartEquiv hSides).surjective f
    rw [SignedPairing.relabel_partner, t.expansionPairing_partner]
  · funext f
    obtain ⟨a, rfl⟩ := (t.expansionStartEquiv hSides).surjective f
    rw [SignedPairing.relabel_transpose, t.expansionPairing_transpose]

/-- Decoding the actual extracted block data reconstructs all original
flag moves.  The only hypotheses are proved pruning invariants. -/
def extractedBoundaryExpansionFlagIso (hEdges : t.ContractsDeletedEdges)
    (hSides : t.ContractsDeletedSides) (hreturn : t.FirstReturnCompatible)
    (R : RawEndpointColoring F.map) :
    FlagIso
      ((t.expansionPairing hEdges hSides R).flagMap
        (SignedPairing.boundaryExpandNext t.expansionLength H.orientation.boundaryStep))
      F.map := by
  have e := (t.expansionPairing hEdges hSides R).relabelFlagIso
    (t.expansionStartEquiv hSides)
    (SignedPairing.boundaryExpandNext t.expansionLength H.orientation.boundaryStep)
  rw [t.expansionPairing_relabel hEdges hSides R,
    t.expansionStartEquiv_permCongr_next hSides hreturn] at e
  exact e.trans (F.orientation.startPairingFlagIso R).symm

end
end GinibreProducts.Ribbon.RibbonPruningTransport
