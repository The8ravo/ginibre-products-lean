import GinibreProducts.Ribbon.EdgeSubdivisionRecovery
import GinibreProducts.Ribbon.SuppressionIntervalChart
import GinibreProducts.Ribbon.SignedRawColoring

/-! # Suppressing an inserted chain recovers its exact ordered data

Under the recovered literal core labels, the canonical finite return
width is the inserted length. Every interval index is the same original
segment index, and extraction reads the same individual raw sign there.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

noncomputable section

variable {α : Type} [Fintype α] (P : SignedPairing α) (ℓ : α → ℕ)
    (hpairLength : ∀ a, ℓ (P.partner a) = ℓ a)
    (hpos : ∀ a, 0 < ℓ a) (next : Equiv.Perm α)
    (σ : EdgeSubdivisionSlots ℓ → Bool)
    {C : FiniteOrientedRibbon}
    (t : RibbonSuppressionTransport (P.edgeSubdivisionRibbon ℓ hpairLength hpos next σ) C)
    (hcarrier : Set.range t.inclusion = Set.range (edgeSubdivisionFlagEmbedding ℓ hpos))

theorem edgeSubdivision_extracted_width (f : C.orientation.StartFlag) :
    t.returnWidth f =
      ℓ (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f.val).1 := by
  have h := edgeSubdivision_boundary_firstReturn ℓ hpos next P hpairLength σ
    (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f.val).1
  rw [← edgeSubdivision_recovered_start_range P ℓ hpairLength hpos next σ t hcarrier,
    edgeSubdivisionCoreEquiv_start P ℓ hpairLength hpos next σ t hcarrier f] at h
  exact (t.returnWidth_first f).unique h

theorem edgeSubdivision_extracted_position (hf : t.FirstReturnCompatible)
    (ha : t.EveryStartArrives) (f : C.orientation.StartFlag) (i : Fin (t.returnWidth f)) :
    t.sideIntervalChart hf ha ⟨f, i⟩ =
      (P.edgeSubdivisionPairing ℓ hpairLength σ).startFlagEquiv
        (edgeSubdivisionNext ℓ hpos next)
        ⟨(edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f.val).1,
          ⟨i.val, by rw [← edgeSubdivision_extracted_width P ℓ hpairLength hpos next σ t hcarrier f]
                     exact i.isLt⟩⟩ := by
  have hi : i.val <
      ℓ (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f.val).1 := by
    rw [← edgeSubdivision_extracted_width P ℓ hpairLength hpos next σ t hcarrier f]
    exact i.isLt
  rw [t.sideIntervalChart_apply,
    ← edgeSubdivisionCoreEquiv_start P ℓ hpairLength hpos next σ t hcarrier f]
  change (((P.edgeSubdivisionPairing ℓ hpairLength σ).faceOrientation
      (edgeSubdivisionNext ℓ hpos next)).boundaryStep^[i.val])
      ((P.edgeSubdivisionPairing ℓ hpairLength σ).startFlagEquiv
        (edgeSubdivisionNext ℓ hpos next) (edgeSubdivisionFirst ℓ hpos
          (edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f.val).1)) = _
  rw [edgeSubdivision_boundary_iterate,
    edgeSubdivisionNext_iterate_lt ℓ hpos next _ i.val hi]

theorem edgeSubdivision_extracted_sign (hf : t.FirstReturnCompatible)
    (ha : t.EveryStartArrives) (f : C.orientation.StartFlag) (i : Fin (t.returnWidth f)) :
    (t.intervalPairing hf ha
      ((P.edgeSubdivisionPairing ℓ hpairLength σ).rawColoring
        (edgeSubdivisionNext ℓ hpos next))).transpose ⟨f, i⟩ =
      σ ⟨(edgeSubdivisionCoreEquiv P ℓ hpairLength hpos next σ t hcarrier f.val).1,
        ⟨i.val, by rw [← edgeSubdivision_extracted_width P ℓ hpairLength hpos next σ t hcarrier f]
                   exact i.isLt⟩⟩ := by
  rw [t.intervalPairing_transpose,
    edgeSubdivision_extracted_position P ℓ hpairLength hpos next σ t hcarrier hf ha f i]
  change Bool.xor false (σ _) = σ _
  exact Bool.false_xor _

end

end GinibreProducts.Ribbon.SignedPairing
