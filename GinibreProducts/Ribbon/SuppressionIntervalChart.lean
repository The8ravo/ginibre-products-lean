import GinibreProducts.Ribbon.SuppressionSideIntervals
import GinibreProducts.Ribbon.EdgeSubdivisionRigidity
import GinibreProducts.Ribbon.StartPresentation
import Mathlib.Logic.Equiv.Sum

/-! # An actual suppression has literal global ordered path coordinates

The finite first-return intervals partition all original side starts.
Their global chart transports the original signed pairing exactly. The
retained endpoints are the first start and last end of each such interval.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

noncomputable section

namespace FaceOrientation

variable {α : Type*} {M : FlagMap α} (O : FaceOrientation M)

/-- The same signed presentation with its literal flag function kept
independent of the proof identifying the successor permutations. -/
def literalStartPairingFlagIso (R : RawEndpointColoring M) :
    FlagIso M ((O.startPairing R).flagMap O.boundaryStep) where
  equiv := O.sideFlagEquiv.trans (Equiv.prodCongr O.sideStartEquiv (Equiv.refl Bool))
  map0 f := ((O.signedPairingFlagIso R).trans
    ((O.signedPairing R).relabelFlagIso O.sideStartEquiv O.boundaryNext)).map0 f
  map2 f := ((O.signedPairingFlagIso R).trans
    ((O.signedPairing R).relabelFlagIso O.sideStartEquiv O.boundaryNext)).map2 f
  map1 f := by
    let q := O.sideFlagEquiv.trans (Equiv.prodCongr O.sideStartEquiv (Equiv.refl Bool))
    have h := ((O.signedPairingFlagIso R).trans
      ((O.signedPairing R).relabelFlagIso O.sideStartEquiv O.boundaryNext)).map1 f
    change q (M.r1 f) = ((O.startPairing R).flagMap
      (O.sideStartEquiv.permCongr O.boundaryNext)).r1 (q f) at h
    rw [O.sideStart_permCongr_boundaryNext] at h
    exact h

theorem literalStartPairingFlagIso_symm_start (R : RawEndpointColoring M) (a : O.StartFlag) :
    (O.literalStartPairingFlagIso R).equiv.symm (a, false) = a.val := by
  change (O.sideStartEquiv (O.sideStartEquiv.symm a)).val = a.val
  rw [O.sideStartEquiv.apply_symm_apply]

theorem literalStartPairingFlagIso_symm_end (R : RawEndpointColoring M) (a : O.StartFlag) :
    (O.literalStartPairingFlagIso R).equiv.symm (a, true) = M.r0 a.val := by
  change M.r0 (O.sideStartEquiv (O.sideStartEquiv.symm a)).val = M.r0 a.val
  rw [O.sideStartEquiv.apply_symm_apply]

end FaceOrientation

namespace RibbonSuppressionTransport

open SignedPairing

variable {F H : FiniteOrientedRibbon} (t : RibbonSuppressionTransport F H)
    (hfirst : t.FirstReturnCompatible) (ht : t.EveryStartArrives)

def sideIntervalChart : EdgeSubdivisionSlots t.returnWidth ≃ F.orientation.StartFlag :=
  (Equiv.sigmaCongrRight fun a => t.sideIntervalEquiv hfirst ht a).trans
    (Equiv.sigmaFiberEquiv (t.sideOwner ht))

@[simp] theorem sideIntervalChart_apply (a : H.orientation.StartFlag) (i : Fin (t.returnWidth a)) :
    t.sideIntervalChart hfirst ht ⟨a, i⟩ =
      (F.orientation.boundaryStep^[i.val]) (t.startFlagEmbedding a) :=
  t.sideIntervalEquiv_val hfirst ht a i

@[simp] theorem sideIntervalChart_first (a : H.orientation.StartFlag) :
    t.sideIntervalChart hfirst ht (edgeSubdivisionFirst t.returnWidth t.returnWidth_pos a) =
      t.startFlagEmbedding a :=
  t.sideIntervalChart_apply hfirst ht a ⟨0, t.returnWidth_pos a⟩

@[simp] theorem sideIntervalChart_symm_owner (f : F.orientation.StartFlag) :
    ((t.sideIntervalChart hfirst ht).symm f).1 = t.sideOwner ht f := rfl

theorem sideIntervalChart_next (s : EdgeSubdivisionSlots t.returnWidth) :
    t.sideIntervalChart hfirst ht
        (edgeSubdivisionNext t.returnWidth t.returnWidth_pos H.orientation.boundaryStep s) =
      F.orientation.boundaryStep (t.sideIntervalChart hfirst ht s) := by
  rcases s with ⟨a, i⟩
  by_cases hi : i.val + 1 < t.returnWidth a
  · rw [edgeSubdivisionNext_interior t.returnWidth t.returnWidth_pos H.orientation.boundaryStep a i hi,
      t.sideIntervalChart_apply, t.sideIntervalChart_apply]
    exact Function.iterate_succ_apply' _ _ _
  · have hlast : (⟨a, i⟩ : EdgeSubdivisionSlots t.returnWidth) =
        edgeSubdivisionLast t.returnWidth t.returnWidth_pos a := by
      apply edgeSubdivisionSlot_ext
      · rfl
      · have := i.isLt
        change i.val = t.returnWidth a - 1
        omega
    rw [hlast, edgeSubdivisionNext_last, t.sideIntervalChart_first, t.sideIntervalChart_apply]
    have he : t.returnWidth a - 1 + 1 = t.returnWidth a := by
      have := t.returnWidth_pos a
      omega
    have hend := t.returnWidth_end hfirst a
    rw [← he, Function.iterate_succ_apply'] at hend
    exact hend.symm

theorem sideIntervalChart_permCongr_next :
    (t.sideIntervalChart hfirst ht).permCongr
        (edgeSubdivisionNext t.returnWidth t.returnWidth_pos H.orientation.boundaryStep) =
      F.orientation.boundaryStep := by
  apply Equiv.ext
  intro f
  change t.sideIntervalChart hfirst ht
      (edgeSubdivisionNext t.returnWidth t.returnWidth_pos H.orientation.boundaryStep
        ((t.sideIntervalChart hfirst ht).symm f)) = F.orientation.boundaryStep f
  rw [t.sideIntervalChart_next, Equiv.apply_symm_apply]

def intervalPairing (R : RawEndpointColoring F.map) :
    SignedPairing (EdgeSubdivisionSlots t.returnWidth) :=
  (F.orientation.startPairing R).relabel (t.sideIntervalChart hfirst ht).symm

private theorem interval_pairing_ext {α : Type*} {P Q : SignedPairing α}
    (hp : P.partner = Q.partner) (hs : P.transpose = Q.transpose) : P = Q := by
  cases P
  cases Q
  cases hp
  cases hs
  rfl

/-- The original individual raw transpose bits are retained at the exact
ordered occurrences. No auxiliary suppressed-core sign is substituted. -/
theorem intervalPairing_transpose (R : RawEndpointColoring F.map)
    (s : EdgeSubdivisionSlots t.returnWidth) :
    (t.intervalPairing hfirst ht R).transpose s =
      R.raw (t.sideIntervalChart hfirst ht s).val := by
  change (F.orientation.startPairing R).transpose
    ((t.sideIntervalChart hfirst ht).symm.symm s) = _
  rw [Equiv.symm_symm, F.orientation.startPairing_transpose]

theorem intervalPairing_relabel (R : RawEndpointColoring F.map) :
    (t.intervalPairing hfirst ht R).relabel (t.sideIntervalChart hfirst ht) =
      F.orientation.startPairing R := by
  apply interval_pairing_ext
  · apply Equiv.ext
    intro a
    change t.sideIntervalChart hfirst ht
      ((t.sideIntervalChart hfirst ht).symm
        ((F.orientation.startPairing R).partner
          (t.sideIntervalChart hfirst ht ((t.sideIntervalChart hfirst ht).symm a)))) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · funext a
    change (F.orientation.startPairing R).transpose
      (t.sideIntervalChart hfirst ht ((t.sideIntervalChart hfirst ht).symm a)) = _
    rw [Equiv.apply_symm_apply]

def intervalPairingFlagIso (R : RawEndpointColoring F.map) :
    FlagIso ((t.intervalPairing hfirst ht R).flagMap
      (edgeSubdivisionNext t.returnWidth t.returnWidth_pos H.orientation.boundaryStep))
      ((F.orientation.startPairing R).flagMap F.orientation.boundaryStep) where
  equiv := Equiv.prodCongr (t.sideIntervalChart hfirst ht) (Equiv.refl Bool)
  map0 f := by
    let q := Equiv.prodCongr (t.sideIntervalChart hfirst ht) (Equiv.refl Bool)
    have h := ((t.intervalPairing hfirst ht R).relabelFlagIso
      (t.sideIntervalChart hfirst ht)
      (edgeSubdivisionNext t.returnWidth t.returnWidth_pos H.orientation.boundaryStep)).map0 f
    change q (((t.intervalPairing hfirst ht R).flagMap
      (edgeSubdivisionNext t.returnWidth t.returnWidth_pos H.orientation.boundaryStep)).r0 f) =
      (((t.intervalPairing hfirst ht R).relabel (t.sideIntervalChart hfirst ht)).flagMap
        ((t.sideIntervalChart hfirst ht).permCongr
          (edgeSubdivisionNext t.returnWidth t.returnWidth_pos H.orientation.boundaryStep))).r0 (q f) at h
    rw [t.intervalPairing_relabel hfirst ht R, t.sideIntervalChart_permCongr_next] at h
    exact h
  map1 f := by
    let q := Equiv.prodCongr (t.sideIntervalChart hfirst ht) (Equiv.refl Bool)
    have h := ((t.intervalPairing hfirst ht R).relabelFlagIso
      (t.sideIntervalChart hfirst ht)
      (edgeSubdivisionNext t.returnWidth t.returnWidth_pos H.orientation.boundaryStep)).map1 f
    change q (((t.intervalPairing hfirst ht R).flagMap
      (edgeSubdivisionNext t.returnWidth t.returnWidth_pos H.orientation.boundaryStep)).r1 f) =
      (((t.intervalPairing hfirst ht R).relabel (t.sideIntervalChart hfirst ht)).flagMap
        ((t.sideIntervalChart hfirst ht).permCongr
          (edgeSubdivisionNext t.returnWidth t.returnWidth_pos H.orientation.boundaryStep))).r1 (q f) at h
    rw [t.intervalPairing_relabel hfirst ht R, t.sideIntervalChart_permCongr_next] at h
    exact h
  map2 f := by
    let q := Equiv.prodCongr (t.sideIntervalChart hfirst ht) (Equiv.refl Bool)
    have h := ((t.intervalPairing hfirst ht R).relabelFlagIso
      (t.sideIntervalChart hfirst ht)
      (edgeSubdivisionNext t.returnWidth t.returnWidth_pos H.orientation.boundaryStep)).map2 f
    change q (((t.intervalPairing hfirst ht R).flagMap
      (edgeSubdivisionNext t.returnWidth t.returnWidth_pos H.orientation.boundaryStep)).r2 f) =
      (((t.intervalPairing hfirst ht R).relabel (t.sideIntervalChart hfirst ht)).flagMap
        ((t.sideIntervalChart hfirst ht).permCongr
          (edgeSubdivisionNext t.returnWidth t.returnWidth_pos H.orientation.boundaryStep))).r2 (q f) at h
    rw [t.intervalPairing_relabel hfirst ht R, t.sideIntervalChart_permCongr_next] at h
    exact h

def intervalFlagIso (R : RawEndpointColoring F.map) :
    FlagIso ((t.intervalPairing hfirst ht R).flagMap
      (edgeSubdivisionNext t.returnWidth t.returnWidth_pos H.orientation.boundaryStep)) F.map :=
  (t.intervalPairingFlagIso hfirst ht R).trans
    (F.orientation.literalStartPairingFlagIso R).symm

theorem intervalFlagIso_start (R : RawEndpointColoring F.map)
    (s : EdgeSubdivisionSlots t.returnWidth) :
    (t.intervalFlagIso hfirst ht R).equiv (s, false) =
      (t.sideIntervalChart hfirst ht s).val := by
  change (F.orientation.literalStartPairingFlagIso R).equiv.symm
    (t.sideIntervalChart hfirst ht s, false) = _
  exact F.orientation.literalStartPairingFlagIso_symm_start R _

theorem intervalFlagIso_end (R : RawEndpointColoring F.map)
    (s : EdgeSubdivisionSlots t.returnWidth) :
    (t.intervalFlagIso hfirst ht R).equiv (s, true) =
      F.map.r0 (t.sideIntervalChart hfirst ht s).val := by
  change (F.orientation.literalStartPairingFlagIso R).equiv.symm
    (t.sideIntervalChart hfirst ht s, true) = _
  exact F.orientation.literalStartPairingFlagIso_symm_end R _

theorem intervalFlagIso_endpoint (R : RawEndpointColoring F.map)
    (f : EdgeSubdivisionSlots t.returnWidth × Bool) :
    F.orientation.endpoint ((t.intervalFlagIso hfirst ht R).equiv f) = f.2 := by
  rcases f with ⟨s, b⟩
  cases b
  · rw [t.intervalFlagIso_start]
    exact (t.sideIntervalChart hfirst ht s).property
  · rw [t.intervalFlagIso_end, F.orientation.along]
    simp only [(t.sideIntervalChart hfirst ht s).property, Bool.not_false]

theorem intervalFlagIso_first (R : RawEndpointColoring F.map) (a : H.orientation.StartFlag) :
    (t.intervalFlagIso hfirst ht R).equiv
      (edgeSubdivisionFirst t.returnWidth t.returnWidth_pos a, false) = t.inclusion a.val := by
  calc
    _ = (t.sideIntervalChart hfirst ht
        (edgeSubdivisionFirst t.returnWidth t.returnWidth_pos a)).val :=
      t.intervalFlagIso_start hfirst ht R _
    _ = (t.startFlagEmbedding a).val :=
      congrArg Subtype.val (t.sideIntervalChart_first hfirst ht a)
    _ = t.inclusion a.val := rfl

theorem intervalFlagIso_last (R : RawEndpointColoring F.map) (a : H.orientation.StartFlag) :
    (t.intervalFlagIso hfirst ht R).equiv
      (edgeSubdivisionLast t.returnWidth t.returnWidth_pos a, true) =
      t.inclusion (H.map.r0 a.val) := by
  rw [t.intervalFlagIso_end]
  apply F.map.r1.injective
  rw [← t.corner]
  have hend := t.returnWidth_end hfirst a
  have he : t.returnWidth a - 1 + 1 = t.returnWidth a := by
    have := t.returnWidth_pos a
    omega
  rw [← he, Function.iterate_succ_apply'] at hend
  have hv := congrArg Subtype.val hend
  change F.map.r1 (F.map.r0
    ((F.orientation.boundaryStep^[t.returnWidth a - 1]) (t.startFlagEmbedding a)).val) =
      t.inclusion (H.map.r1 (H.map.r0 a.val)) at hv
  simpa only [t.sideIntervalChart_apply, edgeSubdivisionLast] using hv

theorem intervalFlagIso_endpoints (R : RawEndpointColoring F.map)
    (S : RawEndpointColoring H.map) (f : H.orientation.StartFlag × Bool) :
    (t.intervalFlagIso hfirst ht R).equiv
        (edgeSubdivisionFlagEmbedding t.returnWidth t.returnWidth_pos f) =
      t.inclusion ((H.orientation.literalStartPairingFlagIso S).equiv.symm f) := by
  rcases f with ⟨a, b⟩
  cases b
  · rw [edgeSubdivisionFlagEmbedding_start, H.orientation.literalStartPairingFlagIso_symm_start]
    exact t.intervalFlagIso_first hfirst ht R a
  · rw [edgeSubdivisionFlagEmbedding_end, H.orientation.literalStartPairingFlagIso_symm_end]
    exact t.intervalFlagIso_last hfirst ht R a

end RibbonSuppressionTransport

end

end GinibreProducts.Ribbon
