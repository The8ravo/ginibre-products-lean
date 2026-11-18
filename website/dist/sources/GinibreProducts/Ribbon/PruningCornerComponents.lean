import GinibreProducts.Ribbon.FlagLeafFaces
import GinibreProducts.Ribbon.PruningHistory

/-! Leaf pruning contracts the corners of each removed strip and reverses
its endpoint roles in the old face direction. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

noncomputable section

namespace FlagMap.LocalLeafData

variable {α : Type*} {M : FlagMap α} (D : M.LocalLeafData)

theorem cornerFromOld_eq_attachment_of_removed {f : α} (hf : D.removed f) :
    D.cornerFromOld (Quotient.mk M.cornerSetoid f) = D.attachmentCorner := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact D.cornerFromOld_c
  · have h : (Quotient.mk M.cornerSetoid D.tip : M.Corner) =
        Quotient.mk M.cornerSetoid D.c := Quotient.sound (Or.inr D.r1_tip)
    exact (congrArg D.cornerFromOld h).trans D.cornerFromOld_c
  · exact D.cornerFromOld_a
  · exact D.cornerFromOld_b

/-- Both sides of a deleted strip contract to the actual attachment corner. -/
theorem cornerFromOld_r2_of_removed {f : α} (hf : D.removed f) :
    D.cornerFromOld (Quotient.mk M.cornerSetoid f) =
      D.cornerFromOld (Quotient.mk M.cornerSetoid (M.r2 f)) :=
  (D.cornerFromOld_eq_attachment_of_removed hf).trans
    (D.cornerFromOld_eq_attachment_of_removed (D.removed_r2_of_removed hf)).symm

/-- The two endpoint corners of a deleted side contract together as well. -/
theorem cornerFromOld_r0_of_removed {f : α} (hf : D.removed f) :
    D.cornerFromOld (Quotient.mk M.cornerSetoid f) =
      D.cornerFromOld (Quotient.mk M.cornerSetoid (M.r0 f)) :=
  (D.cornerFromOld_eq_attachment_of_removed hf).trans
    (D.cornerFromOld_eq_attachment_of_removed (D.removed_r0_of_removed hf)).symm

end FlagMap.LocalLeafData

namespace RibbonPruningTransport

variable {F H J : FiniteOrientedRibbon}

private theorem on_deleted_flag {a : RibbonPruningTransport F H}
    {b : RibbonPruningTransport H J} {P : F.Flag → Prop}
    (old : ∀ f, (¬ ∃ g, a.inclusion g = f) → P f)
    (later : ∀ g, (¬ ∃ j, b.inclusion j = g) → P (a.inclusion g))
    (f : F.Flag) (hf : ¬ ∃ j, (a.trans b).inclusion j = f) : P f := by
  by_cases h : ∃ g, a.inclusion g = f
  · obtain ⟨g, rfl⟩ := h
    exact later g (by rintro ⟨j, rfl⟩; exact hf ⟨j, rfl⟩)
  · exact old f h

/-- A deleted strip identifies its two incident original corner occurrences.
This property concerns the actual transported corner map. -/
def ContractsDeletedEdges (t : RibbonPruningTransport F H) : Prop :=
  ∀ f : F.Flag, (¬ ∃ g : H.Flag, t.inclusion g = f) →
    t.corners (Quotient.mk F.map.cornerSetoid f) =
      t.corners (Quotient.mk F.map.cornerSetoid (F.map.r2 f))

/-- A deleted side identifies its endpoint corner occurrences. Together with
`ContractsDeletedEdges`, this permits transport across a deleted edge. -/
def ContractsDeletedSides (t : RibbonPruningTransport F H) : Prop :=
  ∀ f : F.Flag, (¬ ∃ g : H.Flag, t.inclusion g = f) →
    t.corners (Quotient.mk F.map.cornerSetoid f) =
      t.corners (Quotient.mk F.map.cornerSetoid (F.map.r0 f))

theorem contractsDeletedEdges_refl (F : FiniteOrientedRibbon) :
    (refl F).ContractsDeletedEdges := by
  intro f hf
  exact False.elim (hf ⟨f, rfl⟩)

theorem contractsDeletedSides_refl (F : FiniteOrientedRibbon) :
    (refl F).ContractsDeletedSides := by
  intro f hf
  exact False.elim (hf ⟨f, rfl⟩)

theorem ContractsDeletedEdges.trans {a : RibbonPruningTransport F H}
    {b : RibbonPruningTransport H J} (ha : a.ContractsDeletedEdges)
    (hb : b.ContractsDeletedEdges) : (a.trans b).ContractsDeletedEdges := by
  intro f hf
  refine on_deleted_flag (fun g hg => congrArg b.corners (ha g hg)) ?_ f hf
  intro g hg
  simpa only [RibbonPruningTransport.trans, Function.comp_apply, ← a.strip,
    a.corner_inclusion] using hb g hg

theorem ContractsDeletedSides.trans {a : RibbonPruningTransport F H}
    {b : RibbonPruningTransport H J} (ha : a.ContractsDeletedSides)
    (hb : b.ContractsDeletedSides) : (a.trans b).ContractsDeletedSides := by
  intro f hf
  refine on_deleted_flag (fun g hg => congrArg b.corners (ha g hg)) ?_ f hf
  intro g hg
  simpa only [RibbonPruningTransport.trans, Function.comp_apply, ← a.along,
    a.corner_inclusion] using hb g hg

end RibbonPruningTransport

namespace FlagMap.LocalLeafData

variable {α : Type*} {M : FlagMap α} (D : M.LocalLeafData)

theorem endpoint_r2_of_removed (O : FaceOrientation M) {f : α}
    (hf : D.removed f) : O.endpoint (M.r2 f) = !(O.endpoint f) := by
  have hc : O.endpoint D.tip = !(O.endpoint D.c) := by
    simpa only [D.r1_c] using O.corner D.c
  have ha : O.endpoint D.b = !(O.endpoint D.a) := by
    rw [← D.r0_tip, O.along, hc, Bool.not_not]
    simpa only [D.r0_a] using O.along D.a
  rcases hf with rfl | rfl | rfl | rfl
  · exact hc
  · simpa only [D.r1_tip, D.r2_tip] using O.corner D.tip
  · exact ha
  · rw [D.r2_b, ha, Bool.not_not]

end FlagMap.LocalLeafData

namespace RibbonPruningTransport

variable {F H J : FiniteOrientedRibbon}

/-- The prescribed old face directions give opposite endpoint roles on
every actual strip removed by this pruning. -/
def DeletedStripOrientation (t : RibbonPruningTransport F H) : Prop :=
  ∀ f : F.Flag, (¬ ∃ g : H.Flag, t.inclusion g = f) →
    F.orientation.endpoint (F.map.r2 f) = !(F.orientation.endpoint f)

theorem deletedStripOrientation_refl (F : FiniteOrientedRibbon) :
    (refl F).DeletedStripOrientation := by
  intro f hf
  exact False.elim (hf ⟨f, rfl⟩)

theorem DeletedStripOrientation.trans {a : RibbonPruningTransport F H}
    {b : RibbonPruningTransport H J} (ha : a.DeletedStripOrientation)
    (hb : b.DeletedStripOrientation) : (a.trans b).DeletedStripOrientation := by
  intro f hf
  refine on_deleted_flag ha ?_ f hf
  intro g hg
  simpa only [a.orientation, a.strip] using hb g hg

end RibbonPruningTransport

namespace FiniteOrientedRibbon

variable (F : FiniteOrientedRibbon) (D : F.map.LocalLeafData)

private theorem removed_of_not_surviving {f : F.Flag}
    (h : ¬ ∃ g, (F.leafTransport D).inclusion g = f) : D.removed f := by
  by_contra hs
  exact h ⟨⟨f, hs⟩, rfl⟩

theorem leafTransport_contractsDeletedEdges : (F.leafTransport D).ContractsDeletedEdges :=
  fun _ h => D.cornerFromOld_r2_of_removed (F.removed_of_not_surviving D h)

theorem leafTransport_contractsDeletedSides : (F.leafTransport D).ContractsDeletedSides :=
  fun _ h => D.cornerFromOld_r0_of_removed (F.removed_of_not_surviving D h)

theorem leafTransport_deletedStripOrientation : (F.leafTransport D).DeletedStripOrientation :=
  fun _ h => D.endpoint_r2_of_removed F.orientation (F.removed_of_not_surviving D h)

end FiniteOrientedRibbon

namespace RibbonPruningTransport

variable {F H : FiniteOrientedRibbon} {t : RibbonPruningTransport F H}

/-- Corner contraction and strip orientation hold along the same actual leaf history. -/
theorem IsLeafPruning.corner_orientation_invariants (history : t.IsLeafPruning) :
    t.ContractsDeletedEdges ∧ t.ContractsDeletedSides ∧ t.DeletedStripOrientation := by
  induction history with
  | refl F =>
      exact ⟨contractsDeletedEdges_refl F, contractsDeletedSides_refl F,
        deletedStripOrientation_refl F⟩
  | leaf F D tail _ ih =>
      exact ⟨(F.leafTransport_contractsDeletedEdges D).trans ih.1,
        (F.leafTransport_contractsDeletedSides D).trans ih.2.1,
        (F.leafTransport_deletedStripOrientation D).trans ih.2.2⟩

theorem IsLeafPruning.contractsDeletedEdges (history : t.IsLeafPruning) :
    t.ContractsDeletedEdges := history.corner_orientation_invariants.1

theorem IsLeafPruning.contractsDeletedSides (history : t.IsLeafPruning) :
    t.ContractsDeletedSides := history.corner_orientation_invariants.2.1

theorem IsLeafPruning.deletedStripOrientation (history : t.IsLeafPruning) :
    t.DeletedStripOrientation := history.corner_orientation_invariants.2.2

end RibbonPruningTransport

end
end GinibreProducts.Ribbon
