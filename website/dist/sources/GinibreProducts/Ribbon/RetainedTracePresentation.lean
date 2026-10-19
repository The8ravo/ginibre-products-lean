import GinibreProducts.Ribbon.MarkedReductionPushforward
import GinibreProducts.Ribbon.VertexPresentationEquiv
import GinibreProducts.Ribbon.MarkedFaceOrientation
import GinibreProducts.Ribbon.MarkedFlagIsoUniqueness
import GinibreProducts.Ribbon.FlagIsoDegree

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RetainedTracePacket
noncomputable section

open ActualMapClass
attribute [local instance] Classical.propDecidable

def representative {s h : ℕ} (q : RetainedMapIndex s h) :
    RetainedMarkedMap q.1.val s (q.1.val - h) := Quotient.out q.2

theorem representative_spec {s h : ℕ} (q : RetainedMapIndex s h) :
    (Quotient.mk _ (representative q) :
      RetainedClasses q.1.val s (q.1.val - h)) = q.2 := Quotient.out_eq q.2

def presentation {s h : ℕ} (q : RetainedMapIndex s h) :
    VertexPresentation.Data (representative q).map.Halfedge :=
  (representative q).map.vertexPresentation

def presentationChart {s h : ℕ} (q : RetainedMapIndex s h) :
    FlagIso (representative q).map (presentation q).flagMap :=
  (representative q).map.vertexPresentationIso

def markedPresentationMarks {s h : ℕ} (q : RetainedMapIndex s h) :
    Fin s → (presentation q).Flag :=
  fun j => (presentationChart q).equiv ((representative q).marks j)

theorem markedPresentationMarks_distinct {s h : ℕ} (q : RetainedMapIndex s h) :
    ∀ i j : Fin s, i ≠ j → ¬ (presentation q).flagMap.faceSetoid
      (markedPresentationMarks q i) (markedPresentationMarks q j) := by
  intro i j hij hface
  apply (representative q).distinctMarks i j hij
  apply Quotient.exact
  apply (presentationChart q).faceEquiv.injective
  simpa only [FlagIso.faceEquiv_mk, markedPresentationMarks] using Quotient.sound hface

theorem markedPresentationMarks_exhaustive {s h : ℕ} (q : RetainedMapIndex s h) :
    ∀ f : (presentation q).Flag, ∃ j : Fin s,
      (presentation q).flagMap.faceSetoid f (markedPresentationMarks q j) := by
  intro f
  obtain ⟨j, hj⟩ := (representative q).everyFaceMarked ((presentationChart q).equiv.symm f)
  refine ⟨j, Quotient.exact ?_⟩
  have hq := congrArg (presentationChart q).faceEquiv (Quotient.sound hj)
  simpa only [FlagIso.faceEquiv_mk, Equiv.apply_symm_apply, markedPresentationMarks] using hq

def markedPresentationOrientation {s h : ℕ} (q : RetainedMapIndex s h) :
    FaceOrientation (presentation q).flagMap :=
  (presentation q).flagMap.markedFaceOrientation (markedPresentationMarks q)
    (markedPresentationMarks_distinct q) (markedPresentationMarks_exhaustive q)

@[simp] theorem markedPresentationOrientation_mark {s h : ℕ}
    (q : RetainedMapIndex s h) (j : Fin s) :
    (markedPresentationOrientation q).endpoint (markedPresentationMarks q j) = false :=
  (presentation q).flagMap.markedFaceOrientation_endpoint_mark (markedPresentationMarks q)
    (markedPresentationMarks_distinct q) (markedPresentationMarks_exhaustive q) j

theorem orientation_compat {α : Type} {s h : ℕ}
    (q : RetainedMapIndex s h) (M : FlagMap α) (O : FaceOrientation M)
    (marks : Fin s → α)
    (hexhaustive : ∀ f, ∃ j, M.faceSetoid f (marks j))
    (hstart : ∀ j, O.endpoint (marks j) = false)
    (e : FlagIso M (presentation q).flagMap)
    (hmarks : ∀ j, e.equiv (marks j) = markedPresentationMarks q j)
    (f : α) :
    (markedPresentationOrientation q).endpoint (e.equiv f) = O.endpoint f := by
  let Q : FaceOrientation M :=
    { endpoint := fun a => (markedPresentationOrientation q).endpoint (e.equiv a)
      along := fun a => by rw [e.map0, (markedPresentationOrientation q).along]
      corner := fun a => by rw [e.map1, (markedPresentationOrientation q).corner] }
  have hQ : ∀ j, Q.endpoint (marks j) = false := by
    intro j
    change (markedPresentationOrientation q).endpoint (e.equiv (marks j)) = false
    rw [hmarks j]
    exact markedPresentationOrientation_mark q j
  exact (congrArg (fun R : FaceOrientation M => R.endpoint f)
    (FaceOrientation.eq_of_marks O Q marks hexhaustive hstart hQ)).symm

theorem canonical_connected {s h : ℕ} (q : RetainedMapIndex s h) (hs : 0 < s) :
    (presentation q).flagMap.toMultigraph.Connected := by
  letI : Nonempty (presentation q).Flag := ⟨markedPresentationMarks q ⟨0, hs⟩⟩
  exact (presentation q).flagMap.toMultigraph_connected
    ((presentationChart q).isConnected_map (representative q).connected)

theorem canonical_minDegree {s h : ℕ} (q : RetainedMapIndex s h) :
    ∀ v, 2 ≤ (presentation q).flagMap.toMultigraph.degree v := by
  intro v
  have hd := (representative q).minDegree ((presentationChart q).vertexEquiv.symm v)
  rw [(presentationChart q).degree_eq] at hd
  simpa only [Equiv.apply_symm_apply] using hd

theorem canonical_degreeTwoMarked {s h : ℕ} (q : RetainedMapIndex s h) :
    ∀ v, (presentation q).flagMap.toMultigraph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk (presentation q).flagMap.vertexSetoid
        (markedPresentationMarks q j) : (presentation q).flagMap.Vertex) = v := by
  intro v hv
  have hd : (representative q).map.toMultigraph.degree
      ((presentationChart q).vertexEquiv.symm v) = 2 := by
    rw [(presentationChart q).degree_eq]
    simpa only [Equiv.apply_symm_apply] using hv
  obtain ⟨j, hj⟩ := (representative q).degreeTwoMarked _ hd
  refine ⟨j, ?_⟩
  change Quotient.mk (presentation q).flagMap.vertexSetoid
    ((presentationChart q).equiv ((representative q).marks j)) = v
  rw [← (presentationChart q).vertexEquiv_mk, hj, Equiv.apply_symm_apply]

theorem presentation_pair_natCard {s h : ℕ} (q : RetainedMapIndex s h) :
    Nat.card (presentation q).Pair = q.1.val := by
  calc
    Nat.card (presentation q).Pair = Nat.card (presentation q).flagMap.Edge :=
      (presentation q).card_edge.symm
    _ = Nat.card (representative q).map.Edge :=
      (Nat.card_congr (presentationChart q).edgeEquiv).symm
    _ = (representative q).map.toMultigraph.edgeCount :=
      (representative q).map.natCard_edge_eq_edgeCount
    _ = q.1.val := (representative q).edgeCount_eq

theorem presentation_rotation_natCard {s h : ℕ} (q : RetainedMapIndex s h) :
    Nat.card (presentation q).RotationOrbit = q.1.val - h := by
  calc
    Nat.card (presentation q).RotationOrbit = Nat.card (representative q).map.Vertex :=
      (representative q).map.vertexPresentation_card_vertices
    _ = q.1.val - h := (representative q).vertexCount

theorem canonical_defect_eq {s h : ℕ} (q : RetainedMapIndex s h) :
    (presentation q).flagMap.toMultigraph.defect = (h : ℤ) := by
  have hedge : (presentation q).flagMap.toMultigraph.edgeCount = q.1.val := by
    calc
      (presentation q).flagMap.toMultigraph.edgeCount =
          Nat.card (presentation q).flagMap.Edge :=
        (presentation q).flagMap.natCard_edge_eq_edgeCount.symm
      _ = q.1.val := ((presentation q).card_edge).trans (presentation_pair_natCard q)
  have hver : Fintype.card (presentation q).flagMap.toMultigraph.Vertex =
      q.1.val - h := by
    have hc := Nat.card_congr (presentationChart q).vertexEquiv
    rw [(representative q).vertexCount] at hc
    rw [← Nat.card_eq_fintype_card]
    exact hc.symm
  change ((presentation q).flagMap.toMultigraph.edgeCount : ℤ) -
    (Fintype.card (presentation q).flagMap.toMultigraph.Vertex : ℤ) = _
  rw [hedge, hver]
  have hr := (Finset.mem_Icc.mp q.1.property).1
  omega

theorem canonical_defect_eq_h {s h : ℕ} (q : RetainedMapIndex s h) :
    (presentation q).flagMap.toMultigraph.defect = (h : ℤ) := canonical_defect_eq q

end
end GinibreProducts.Ribbon.RetainedTracePacket

namespace GinibreProducts.Ribbon.TraceRetainedClassFibre
noncomputable section

open TracePositiveClassFibre ActualMapClass RetainedTracePacket
attribute [local instance] Classical.propDecidable

variable {s K h : ℕ} {n : Fin s → ℕ}
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j, 0 < n j) (hh : 0 < h)

abbrev CoreChart (A : Matching K n h) (q : RetainedMapIndex s h) :=
  FlagIso.MarkedIso (reduction hs hK hn hh A).retained.map (representative q).map
    (reduction hs hK hn hh A).marks (representative q).marks

theorem coreChart_subsingleton (A : Matching K n h) (q : RetainedMapIndex s h) :
    Subsingleton (CoreChart hs hK hn hh A q) :=
  FlagIso.markedIso_subsingleton
    ((reduction hs hK hn hh A).retained.map.system_connected_of_toMultigraph_connected
      (reduction hs hK hn hh A).connected) hs _ _

theorem classIndex_eq_iff_coreChart (A : Matching K n h) (q : RetainedMapIndex s h) :
    classIndex hs hK hn hh A = q ↔
      (reduction hs hK hn hh A).edgeCount = q.1.val ∧
        Nonempty (CoreChart hs hK hn hh A q) := by
  constructor
  · intro hq
    subst q
    obtain ⟨e, he⟩ := standardMap_chart hs hK hn hh A
    have hclass :
        (Quotient.mk _ (standardMap hs hK hn hh A) :
          RetainedClasses (reduction hs hK hn hh A).edgeCount s
            ((reduction hs hK hn hh A).edgeCount - h)) =
        Quotient.mk _ (representative (classIndex hs hK hn hh A)) :=
      (representative_spec (classIndex hs hK hn hh A)).symm
    obtain ⟨d, hd⟩ := Quotient.exact hclass
    refine ⟨rfl, ⟨⟨e.trans d, ?_⟩⟩⟩
    intro j
    change d.equiv (e.equiv ((reduction hs hK hn hh A).marks j)) = _
    rw [he j]
    exact hd j
  · rintro ⟨hE, ⟨e⟩⟩
    rcases q with ⟨⟨E, hErange⟩, q⟩
    change (reduction hs hK hn hh A).edgeCount = E at hE
    subst E
    obtain ⟨d, hd⟩ := standardMap_chart hs hK hn hh A
    have hiso : RetainedMarkedMap.Isomorphic (standardMap hs hK hn hh A)
        (representative ⟨⟨(reduction hs hK hn hh A).edgeCount, hErange⟩, q⟩) := by
      refine ⟨d.symm.trans e.val, ?_⟩
      intro j
      change e.val.equiv (d.equiv.symm ((standardMap hs hK hn hh A).marks j)) = _
      have hj : d.equiv.symm ((standardMap hs hK hn hh A).marks j) =
          (reduction hs hK hn hh A).marks j := by
        rw [← hd j, Equiv.symm_apply_apply]
      rw [hj]
      exact e.property j
    have hclass :
        (Quotient.mk _ (standardMap hs hK hn hh A) :
          RetainedClasses (reduction hs hK hn hh A).edgeCount s
            ((reduction hs hK hn hh A).edgeCount - h)) = q :=
      (Quotient.sound hiso).trans
        (representative_spec ⟨⟨(reduction hs hK hn hh A).edgeCount, hErange⟩, q⟩)
    exact congrArg
      (fun z : RetainedClasses (reduction hs hK hn hh A).edgeCount s
          ((reduction hs hK hn hh A).edgeCount - h) =>
        (⟨⟨(reduction hs hK hn hh A).edgeCount, hErange⟩, z⟩ : RetainedMapIndex s h)) hclass

structure PresentedMatching (q : RetainedMapIndex s h) where
  original : Matching K n h
  edge_count : (reduction hs hK hn hh original).edgeCount = q.1.val
  chart : CoreChart hs hK hn hh original q

theorem PresentedMatching.ext {q : RetainedMapIndex s h}
    (A B : PresentedMatching hs hK hn hh q) (heq : A.original = B.original) : A = B := by
  cases A with
  | mk a ha ca =>
    cases B with
    | mk b hb cb =>
      cases heq
      have hc : ca = cb := (coreChart_subsingleton hs hK hn hh a q).elim _ _
      cases hc
      rfl

instance (q : RetainedMapIndex s h) : Finite (PresentedMatching hs hK hn hh q) :=
  Finite.of_injective PresentedMatching.original
    (fun _ _ h => PresentedMatching.ext hs hK hn hh _ _ h)

instance (q : RetainedMapIndex s h) : Fintype (PresentedMatching hs hK hn hh q) :=
  Fintype.ofFinite _

def presentedMatchingEquiv (q : RetainedMapIndex s h) :
    Fibre hs hK hn hh q ≃ PresentedMatching hs hK hn hh q where
  toFun A :=
    let hA := (classIndex_eq_iff_coreChart hs hK hn hh A.val q).mp A.property
    ⟨A.val, hA.1, Classical.choice hA.2⟩
  invFun A := ⟨A.original,
    (classIndex_eq_iff_coreChart hs hK hn hh A.original q).mpr
      ⟨A.edge_count, ⟨A.chart⟩⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv A := PresentedMatching.ext hs hK hn hh _ A rfl

theorem card_fibre_eq_card_presented (q : RetainedMapIndex s h) :
    Nat.card (Fibre hs hK hn hh q) =
      Nat.card (PresentedMatching hs hK hn hh q) :=
  Nat.card_congr (presentedMatchingEquiv hs hK hn hh q)

end
end GinibreProducts.Ribbon.TraceRetainedClassFibre
