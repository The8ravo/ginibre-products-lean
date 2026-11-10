import GinibreProducts.Ribbon.EdgeSubdivisionColors
import GinibreProducts.Ribbon.SuppressionIntervalChart

set_option autoImplicit false

/-!
# Actual quotient vertex levels on the colored subdivision

The independent pair words descend to actual ribbon vertices. Unit steps
and every raw matrix endpoint role are proved, including both original
core endpoints. No completed boundary word is supplied.
-/


namespace GinibreProducts.Ribbon.EdgeSubdivisionColors.Plan
noncomputable section

open ColorChain SignedPairing

variable {Dart : Type} [Fintype Dart] {P : VertexPresentation.Data Dart} {K : ℕ}
  (D : EdgeSubdivisionColors.Plan P K) (O : FaceOrientation P.flagMap)
  (S : RawEndpointColoring P.flagMap)

def subdivision : FiniteOrientedRibbon :=
  (O.startPairing S).edgeSubdivisionRibbon (D.sideLength O) (D.pairLength O S)
    (D.sidePositive O) O.boundaryStep (D.sigma O)

def flagHeight (f : EdgeSubdivisionSlots (D.sideLength O) × Bool) : ℕ :=
  D.sideHeight O f.1.1 (f.1.2.val + if f.2 then 1 else 0)

omit [Fintype Dart] in
theorem flagHeight_le (f : EdgeSubdivisionSlots (D.sideLength O) × Bool) :
    D.flagHeight O f ≤ K := by
  apply D.dartHeight_le
  have hi := f.1.2.isLt
  change f.1.2.val + (if f.2 then 1 else 0) ≤ D.sideLength O f.1.1
  split_ifs <;> omega

theorem flagHeight_corner_end (s : EdgeSubdivisionSlots (D.sideLength O)) :
    D.flagHeight O ((D.subdivision O S).map.r1 (s, true)) = D.flagHeight O (s, true) := by
  rcases s with ⟨a, i⟩
  by_cases hi : i.val + 1 < D.sideLength O a
  · change D.flagHeight O
      (edgeSubdivisionNext (D.sideLength O) (D.sidePositive O) O.boundaryStep ⟨a, i⟩, false) = _
    rw [edgeSubdivisionNext_interior (D.sideLength O) (D.sidePositive O) O.boundaryStep a i hi]
    rfl
  · have hi' : i.val = D.sideLength O a - 1 := by have := i.isLt; omega
    have hs : (⟨a, i⟩ : EdgeSubdivisionSlots (D.sideLength O)) =
        edgeSubdivisionLast (D.sideLength O) (D.sidePositive O) a := by
      apply edgeSubdivisionSlot_ext
      · rfl
      · exact hi'
    change D.flagHeight O
      (edgeSubdivisionNext (D.sideLength O) (D.sidePositive O) O.boundaryStep ⟨a, i⟩, false) = _
    rw [hs, edgeSubdivisionNext_last]
    have he : D.sideLength O a - 1 + 1 = D.sideLength O a := by
      have := D.sidePositive O a
      omega
    simpa only [flagHeight, edgeSubdivisionFirst, edgeSubdivisionLast,
      Bool.false_eq_true, if_false, if_true, Nat.zero_add, Nat.add_zero, he] using
      (D.seam O a).symm

theorem flagHeight_r1 (f : (D.subdivision O S).Flag) :
    D.flagHeight O ((D.subdivision O S).map.r1 f) = D.flagHeight O f := by
  rcases f with ⟨s, b⟩
  cases b with
  | true => exact D.flagHeight_corner_end O S s
  | false =>
      let next := edgeSubdivisionNext (D.sideLength O) (D.sidePositive O) O.boundaryStep
      have h := D.flagHeight_corner_end O S (next.symm s)
      change D.flagHeight O (next (next.symm s), false) =
        D.flagHeight O (next.symm s, true) at h
      rw [next.apply_symm_apply] at h
      exact h.symm

theorem flagHeight_r2 (f : (D.subdivision O S).Flag) :
    D.flagHeight O ((D.subdivision O S).map.r2 f) = D.flagHeight O f := by
  rcases f with ⟨s, b⟩
  let t := (O.startPairing S).edgeSubdivisionMate (D.sideLength O) (D.pairLength O S) s
  have ht : t.2.val = if (O.startPairing S).edgeHolonomy s.1 = true
      then D.sideLength O s.1 - 1 - s.2.val else s.2.val := rfl
  have hb := s.2.isLt
  have hbound : t.2.val +
      (if Bool.xor b ((O.startPairing S).edgeHolonomy s.1) then 1 else 0) ≤
        D.sideLength O s.1 := by
    cases hh : (O.startPairing S).edgeHolonomy s.1 <;> cases b <;>
      simp only [hh, Bool.false_eq_true, if_false, if_true, Bool.xor_false,
        Bool.xor_true, Bool.not_false, Bool.not_true] at ht ⊢ <;> omega
  have hp := D.pairedHeight O S s.1 _ hbound
  change D.flagHeight O
    (((O.startPairing S).edgeSubdivisionPairing (D.sideLength O) (D.pairLength O S)
      (D.sigma O)).across (s, b)) = _
  rw [(O.startPairing S).edgeSubdivisionPairing_across (D.sideLength O)
    (D.pairLength O S) (D.sigma O) (D.sigmaSigns O S)]
  change D.sideHeight O ((O.startPairing S).partner s.1)
      (t.2.val + if Bool.xor b ((O.startPairing S).edgeHolonomy s.1) then 1 else 0) =
    D.sideHeight O s.1 (s.2.val + if b then 1 else 0)
  rw [hp]
  cases hh : (O.startPairing S).edgeHolonomy s.1 <;> cases b <;>
    simp only [hh, Bool.false_eq_true, if_false, if_true, Bool.xor_false,
      Bool.xor_true, Bool.not_false, Bool.not_true] at ht ⊢ <;>
    congr 1 <;> omega

theorem flagHeight_vertex {f g : (D.subdivision O S).Flag}
    (h : (D.subdivision O S).map.vertexSetoid f g) :
    D.flagHeight O f = D.flagHeight O g := by
  change Relation.EqvGen (fun f g => (D.subdivision O S).map.r1 f = g ∨
    (D.subdivision O S).map.r2 f = g) f g at h
  apply Relation.EqvGen.eqvGen_le (r' := Function.onFun Eq (D.flagHeight O)) _ h
  rintro a b (rfl | rfl)
  · exact (D.flagHeight_r1 O S a).symm
  · exact (D.flagHeight_r2 O S a).symm

def level : (D.subdivision O S).map.Vertex → Fin (K + 1) :=
  Quotient.lift (fun f => ⟨D.flagHeight O f, by have := D.flagHeight_le O f; omega⟩)
    (by
      intro f g h
      apply Fin.ext
      exact D.flagHeight_vertex O S h)

@[simp] theorem level_mk_val (f : (D.subdivision O S).Flag) :
    (D.level O S (Quotient.mk (D.subdivision O S).map.vertexSetoid f)).val =
      D.flagHeight O f := rfl

def levelData : RibbonColoredContours.LevelData (D.subdivision O S) K where
  rawColoring := ((O.startPairing S).edgeSubdivisionPairing (D.sideLength O)
    (D.pairLength O S) (D.sigma O)).rawColoring
      (edgeSubdivisionNext (D.sideLength O) (D.sidePositive O) O.boundaryStep)
  level := D.level O S
  unitSteps f := by
    rcases f with ⟨s, b⟩
    have h := D.dartHeight_unit s.1.val.1 s.2.val s.2.isLt
    change D.sideHeight O s.1 (s.2.val + 1) = D.sideHeight O s.1 s.2.val + 1 ∨
      D.sideHeight O s.1 s.2.val = D.sideHeight O s.1 (s.2.val + 1) + 1 at h
    cases b with
    | false =>
        change D.sideHeight O s.1 s.2.val + 1 = D.sideHeight O s.1 (s.2.val + 1) ∨
          D.sideHeight O s.1 (s.2.val + 1) + 1 = D.sideHeight O s.1 s.2.val
        omega
    | true =>
        change D.sideHeight O s.1 (s.2.val + 1) + 1 = D.sideHeight O s.1 s.2.val ∨
          D.sideHeight O s.1 s.2.val + 1 = D.sideHeight O s.1 (s.2.val + 1)
        omega
  raw_eq_level f := by
    rcases f with ⟨s, b⟩
    cases b with
    | false =>
        change Bool.xor false (D.sigma O s) = D.sigma O s
        exact Bool.false_xor _
    | true =>
        change Bool.xor true (D.sigma O s) = decide
          (D.sideHeight O s.1 s.2.val < D.sideHeight O s.1 (s.2.val + 1))
        rw [Bool.true_xor, sigma, ← decide_not]
        exact decide_eq_decide.mpr (D.sideHeight_up_iff_not_down O s).symm

def endpointEmbedding : P.Flag ↪ (D.subdivision O S).Flag :=
  (O.literalStartPairingFlagIso S).equiv.toEmbedding.trans
    (edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O))

theorem levelData_endpoint_start (a : O.StartFlag) :
    (D.levelData O S).level
      (Quotient.mk (D.subdivision O S).map.vertexSetoid
        (edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O) (a, false))) =
      D.colors (P.dartVertex a.val.1) := by
  apply Fin.ext
  exact D.sideHeight_zero O a

theorem levelData_endpoint_end (a : O.StartFlag) :
    (D.levelData O S).level
      (Quotient.mk (D.subdivision O S).map.vertexSetoid
        (edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O) (a, true))) =
      D.colors (P.dartVertex (P.partner a.val.1)) := by
  apply Fin.ext
  have he : D.sideLength O a - 1 + 1 = D.sideLength O a := by
    have := D.sidePositive O a
    omega
  change D.sideHeight O a (D.sideLength O a - 1 + 1) = _
  rw [he]
  exact D.sideHeight_last O a

theorem levelData_endpoint (f : P.Flag) :
    (D.levelData O S).level
      (Quotient.mk (D.subdivision O S).map.vertexSetoid (D.endpointEmbedding O S f)) =
      D.colors (P.dartVertex f.1) := by
  let e := O.literalStartPairingFlagIso S
  obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.symm.surjective f
  cases b with
  | false =>
      change (D.levelData O S).level (Quotient.mk _
        (edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O)
          (e.equiv (e.equiv.symm (a, false))))) = _
      rw [e.equiv.apply_symm_apply, O.literalStartPairingFlagIso_symm_start]
      exact D.levelData_endpoint_start O S a
  | true =>
      change (D.levelData O S).level (Quotient.mk _
        (edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O)
          (e.equiv (e.equiv.symm (a, true))))) = _
      rw [e.equiv.apply_symm_apply, O.literalStartPairingFlagIso_symm_end]
      exact D.levelData_endpoint_end O S a

end
end GinibreProducts.Ribbon.EdgeSubdivisionColors.Plan

/-! # Original raw endpoint signs of the independently colored paths -/


namespace GinibreProducts.Ribbon.EdgeSubdivisionColors.Plan
noncomputable section

open ColorChain SignedPairing

variable {Dart : Type} [Fintype Dart] {P : VertexPresentation.Data Dart} {K : ℕ}
  (D : EdgeSubdivisionColors.Plan P K) (O : FaceOrientation P.flagMap)
  (S : RawEndpointColoring P.flagMap)

theorem endpointEmbedding_corner (f : P.Flag) :
    D.endpointEmbedding O S (P.flagMap.r1 f) =
      (D.subdivision O S).map.r1 (D.endpointEmbedding O S f) := by
  change edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O)
      ((O.literalStartPairingFlagIso S).equiv (P.flagMap.r1 f)) = _
  rw [(O.literalStartPairingFlagIso S).map1]
  exact (O.startPairing S).edgeSubdivisionFlagEmbedding_corner (D.sideLength O)
    (D.pairLength O S) (D.sidePositive O) O.boundaryStep (D.sigma O) _

theorem outwardNeighborLevel (f : P.Flag) :
    ((D.levelData O S).level
      (Quotient.mk (D.subdivision O S).map.vertexSetoid
        ((D.subdivision O S).map.r0 (D.endpointEmbedding O S f)))).val =
      D.dartHeight f.1 1 := by
  let e := O.literalStartPairingFlagIso S
  obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.symm.surjective f
  cases b with
  | false =>
      change ((D.levelData O S).level (Quotient.mk _
        ((D.subdivision O S).map.r0
          (edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O)
            (e.equiv (e.equiv.symm (a, false))))))).val = _
      rw [e.equiv.apply_symm_apply, O.literalStartPairingFlagIso_symm_start]
      rfl
  | true =>
      change ((D.levelData O S).level (Quotient.mk _
        ((D.subdivision O S).map.r0
          (edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O)
            (e.equiv (e.equiv.symm (a, true))))))).val = _
      rw [e.equiv.apply_symm_apply, O.literalStartPairingFlagIso_symm_end]
      change D.dartHeight a.val.1 (D.sideLength O a - 1) =
        D.dartHeight (P.partner a.val.1) 1
      have hpos : 0 < D.dartLength a.val.1 := D.sidePositive O a
      exact (D.dartHeight_partner a.val.1 1 (Nat.succ_le_of_lt hpos)).symm

def outwardSign (d : Dart) : Bool := decide (D.dartHeight d 1 < D.dartHeight d 0)

theorem raw_eq_outwardSign (f : P.Flag) :
    (D.levelData O S).rawColoring.raw (D.endpointEmbedding O S f) = D.outwardSign f.1 := by
  rw [(D.levelData O S).raw_eq_level, D.outwardNeighborLevel O S,
    D.levelData_endpoint O S]
  unfold outwardSign
  rw [D.dartHeight_zero]

end
end GinibreProducts.Ribbon.EdgeSubdivisionColors.Plan
