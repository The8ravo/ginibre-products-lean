import GinibreProducts.Ribbon.LeafCoreUniqueness
import GinibreProducts.Ribbon.PruningBoundaryCoordinates
import GinibreProducts.Ribbon.SuppressionSideNaturality

/-!
# Actual pruning intervals do not depend on the leaf-deletion order

A core comparison commuting with the original inclusions identifies the
literal retained subsets, the previous retained occurrences, their first
return lengths, and every position in each corner interval. This keeps
the original matching positions when a reconstructed history is compared
with a canonically selected history.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonPruningTransport
noncomputable section

variable {F H J : FiniteOrientedRibbon}
    (t : RibbonPruningTransport F H) (u : RibbonPruningTransport F J)
    (e : FlagIso H.map J.map)
    (hO : ∀ f, J.orientation.endpoint (e.equiv f) = H.orientation.endpoint f)
    (hinc : ∀ f, u.inclusion (e.equiv f) = t.inclusion f)

include hinc in
theorem startEmbedding_naturality (a : H.orientation.StartFlag) :
    u.startFlagEmbedding (e.orientedStartEquiv H.orientation J.orientation hO a) =
      t.startFlagEmbedding a :=
  Subtype.ext (hinc a.val)

include hO hinc in
theorem retainedStartRange_naturality :
    Set.range t.startFlagEmbedding = Set.range u.startFlagEmbedding := by
  ext f
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨e.orientedStartEquiv H.orientation J.orientation hO a,
      t.startEmbedding_naturality u e hO hinc a⟩
  · rintro ⟨a, rfl⟩
    let d := e.orientedStartEquiv H.orientation J.orientation hO
    refine ⟨d.symm a, ?_⟩
    have hh := t.startEmbedding_naturality u e hO hinc (d.symm a)
    exact hh.symm.trans (congrArg u.startFlagEmbedding (d.apply_symm_apply a))

def gapPrevious (a : H.orientation.StartFlag) : F.orientation.StartFlag :=
  (FirstReturn.previousRetained F.orientation.boundaryStep
    (Set.range t.startFlagEmbedding) (t.retainedStart a)).val

theorem gapPrevious_eq_embedding (ht : t.IsLeafPruning) (a : H.orientation.StartFlag) :
    t.gapPrevious a = t.startFlagEmbedding (H.orientation.boundaryStep.symm a) := by
  have hh := t.previousRetained_retainedStart ht.firstReturnCompatible
    (H.orientation.boundaryStep.symm a)
  rw [H.orientation.boundaryStep.apply_symm_apply] at hh
  exact congrArg Subtype.val hh

include hinc in
theorem gapPrevious_naturality (ht : t.IsLeafPruning) (hu : u.IsLeafPruning)
    (a : H.orientation.StartFlag) :
    t.gapPrevious a =
      u.gapPrevious (e.orientedStartEquiv H.orientation J.orientation hO a) := by
  let d := e.orientedStartEquiv H.orientation J.orientation hO
  have hprev : J.orientation.boundaryStep.symm (d a) =
      d (H.orientation.boundaryStep.symm a) := by
    apply J.orientation.boundaryStep.injective
    rw [J.orientation.boundaryStep.apply_symm_apply,
      ← e.orientedStartEquiv_boundaryStep H.orientation J.orientation hO,
      H.orientation.boundaryStep.apply_symm_apply]
  calc
    t.gapPrevious a = t.startFlagEmbedding (H.orientation.boundaryStep.symm a) :=
      t.gapPrevious_eq_embedding ht a
    _ = u.startFlagEmbedding (d (H.orientation.boundaryStep.symm a)) :=
      (t.startEmbedding_naturality u e hO hinc _).symm
    _ = u.startFlagEmbedding (J.orientation.boundaryStep.symm (d a)) :=
      congrArg u.startFlagEmbedding hprev.symm
    _ = u.gapPrevious (d a) := (u.gapPrevious_eq_embedding hu (d a)).symm

include hinc in
theorem cornerGapLength_naturality (ht : t.IsLeafPruning) (hu : u.IsLeafPruning)
    (a : H.orientation.StartFlag) :
    t.cornerGapLength a =
      u.cornerGapLength (e.orientedStartEquiv H.orientation J.orientation hO a) := by
  have hset := t.retainedStartRange_naturality u e hO hinc
  have hp := t.gapPrevious_naturality u e hO hinc ht hu a
  have hfirstT : FirstReturn.IsFirst F.orientation.boundaryStep
      (Set.range t.startFlagEmbedding) (t.gapPrevious a) (t.cornerGapLength a) :=
    FirstReturn.returnTime_spec F.orientation.boundaryStep
      (Set.range t.startFlagEmbedding)
      (FirstReturn.previousRetained F.orientation.boundaryStep
        (Set.range t.startFlagEmbedding) (t.retainedStart a))
  have hfirstU : FirstReturn.IsFirst F.orientation.boundaryStep
      (Set.range u.startFlagEmbedding)
      (u.gapPrevious (e.orientedStartEquiv H.orientation J.orientation hO a))
      (u.cornerGapLength (e.orientedStartEquiv H.orientation J.orientation hO a)) :=
    FirstReturn.returnTime_spec F.orientation.boundaryStep
      (Set.range u.startFlagEmbedding)
      (FirstReturn.previousRetained F.orientation.boundaryStep
        (Set.range u.startFlagEmbedding)
        (u.retainedStart (e.orientedStartEquiv H.orientation J.orientation hO a)))
  rw [hset, hp] at hfirstT
  exact hfirstT.unique hfirstU

/-- The finite cast changes only the bound, never the original occurrence. -/
theorem cornerGapEquiv_naturality (ht : t.IsLeafPruning) (hu : u.IsLeafPruning)
    (a : H.orientation.StartFlag) (i : Fin (t.cornerGapLength a)) :
    (u.cornerGapEquiv hu.contractsDeletedSides
      (e.orientedStartEquiv H.orientation J.orientation hO a)
      (Fin.cast (t.cornerGapLength_naturality u e hO hinc ht hu a) i)).val =
        (t.cornerGapEquiv ht.contractsDeletedSides a i).val := by
  rw [u.cornerGapEquiv_val, t.cornerGapEquiv_val]
  change (F.orientation.boundaryStep^[i.val + 1])
      (u.gapPrevious (e.orientedStartEquiv H.orientation J.orientation hO a)) =
    (F.orientation.boundaryStep^[i.val + 1]) (t.gapPrevious a)
  rw [← t.gapPrevious_naturality u e hO hinc ht hu a]

end
end GinibreProducts.Ribbon.RibbonPruningTransport
