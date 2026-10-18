import GinibreProducts.Ribbon.ActualMarkedVertexRange
import GinibreProducts.Ribbon.MarkedVertexStandardization
import GinibreProducts.Ribbon.MarkedFaceOrientation
import GinibreProducts.Ribbon.SuppressionNaturality
import GinibreProducts.Ribbon.SuppressionSideNaturality
import GinibreProducts.Ribbon.FlagConnectivity
import GinibreProducts.Tails.ActualMapEdgeRange

/-!
The map from retained marked classes to fully suppressed marked classes.

Marks move along the actual side quotient map of a degree-two suppression.
The comparison theorem keeps these quotient maps tied to their original
flags.  It proves independence of suppression order and of standard charts.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace RibbonSuppressionTransport

variable {F G H J : FiniteOrientedRibbon}

/-- A raw marked corner follows its side through the actual suppression. -/
def markedFlag (t : RibbonSuppressionTransport F H) (f : F.Flag) : H.Flag :=
  (H.orientation.sideStartEquiv (t.sides (Quotient.mk F.map.sideSetoid f))).val

theorem markedFlag_endpoint (t : RibbonSuppressionTransport F H) (f : F.Flag) :
    H.orientation.endpoint (t.markedFlag f) = false :=
  (H.orientation.sideStartEquiv (t.sides (Quotient.mk F.map.sideSetoid f))).property

theorem markedFlag_face (t : RibbonSuppressionTransport F H) (f : F.Flag) :
    (Quotient.mk H.map.faceSetoid (t.markedFlag f) : H.map.Face) =
      t.faces (Quotient.mk F.map.faceSetoid f) := by
  have h := congrArg H.map.sideFace
    (H.orientation.sideStartEquiv.symm_apply_apply
      (t.sides (Quotient.mk F.map.sideSetoid f)))
  change (Quotient.mk H.map.faceSetoid (t.markedFlag f) : H.map.Face) =
    H.map.sideFace (t.sides (Quotient.mk F.map.sideSetoid f)) at h
  exact h.trans (t.side_face _)

theorem markedFlag_naturality (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport G J) (ht : t.IsSuppression) (hu : u.IsSuppression)
    (e : FlagIso F.map G.map) (d : FlagIso H.map J.map)
    (hO : ∀ f, G.orientation.endpoint (e.equiv f) = F.orientation.endpoint f)
    (hinc : ∀ f, e.equiv (t.inclusion f) = u.inclusion (d.equiv f)) (f : F.Flag) :
    d.equiv (t.markedFlag f) = u.markedFlag (e.equiv f) := by
  let hD := t.endpoint_naturality_of_inclusion u e d hO hinc
  let g : J.orientation.StartFlag :=
    ⟨d.equiv (t.markedFlag f), (hD _).trans (t.markedFlag_endpoint f)⟩
  have hs : J.orientation.sideStartEquiv.symm g =
      u.sides (Quotient.mk G.map.sideSetoid (e.equiv f)) := by
    change (Quotient.mk J.map.sideSetoid (d.equiv (t.markedFlag f)) : J.map.Side) = _
    rw [← d.sideEquiv_mk]
    change d.sideEquiv
      (H.orientation.sideStartEquiv.symm
        (H.orientation.sideStartEquiv (t.sides (Quotient.mk F.map.sideSetoid f)))) = _
    rw [H.orientation.sideStartEquiv.symm_apply_apply,
      ht.sides_naturality hu e d hO hinc]
    rfl
  have hg : g = J.orientation.sideStartEquiv
      (u.sides (Quotient.mk G.map.sideSetoid (e.equiv f))) := by
    apply J.orientation.sideStartEquiv.symm.injective
    rw [hs, J.orientation.sideStartEquiv.symm_apply_apply]
  exact congrArg Subtype.val hg

/-- Any two complete degree-two suppressions compare on the original flags.
The source chart may relabel flags, vertices, edges, and directions. -/
theorem exists_completeComparison (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport G J) (ht : t.IsDegreeTwoSuppression)
    (hu : u.IsDegreeTwoSuppression) (hminF : ∀ v, 2 ≤ F.graph.degree v)
    (hminH : ∀ v, 3 ≤ H.graph.degree v) (hminJ : ∀ v, 3 ≤ J.graph.degree v)
    (e : FlagIso F.map G.map)
    (hO : ∀ f, G.orientation.endpoint (e.equiv f) = F.orientation.endpoint f) :
    ∃ d : FlagIso H.map J.map,
      (∀ f, e.equiv (t.inclusion f) = u.inclusion (d.equiv f)) ∧
      (∀ f, J.orientation.endpoint (d.equiv f) = H.orientation.endpoint f) ∧
      ∀ f, d.equiv (t.markedFlag f) = u.markedFlag (e.equiv f) := by
  obtain ⟨L, v, hv, a, _, ha⟩ := hu.transfer F e hO
  have hminL : ∀ w, 3 ≤ L.graph.degree w := by
    intro w
    change 3 ≤ L.map.toMultigraph.degree w
    rw [a.degree_eq]
    exact hminJ _
  let hc := ht.carrier_eq hv hminF hminH hminL
  let c := t.sameCarrierFlagIso v hc ht.isSuppression hv.isSuppression
  let d := c.trans a
  have hinc : ∀ f, e.equiv (t.inclusion f) = u.inclusion (d.equiv f) := by
    intro f
    have hf := t.sameCarrierEquiv_inclusion v hc f
    exact (congrArg e.equiv hf).symm.trans (ha (c.equiv f))
  exact ⟨d, hinc, t.endpoint_naturality_of_inclusion u e d hO hinc,
    t.markedFlag_naturality u ht.isSuppression hu.isSuppression e d hO hinc⟩

end RibbonSuppressionTransport

/-- A full suppression, with its literal side and surviving-flag maps. -/
structure MarkedCompleteSuppression (F : FiniteOrientedRibbon) where
  reduced : FiniteOrientedRibbon
  transport : RibbonSuppressionTransport F reduced
  history : transport.IsDegreeTwoSuppression
  connected : reduced.graph.Connected
  minDegree : ∀ v, 3 ≤ reduced.graph.degree v

namespace MarkedCompleteSuppression

variable {F G : FiniteOrientedRibbon} {s h : ℕ}

theorem nonempty (F : FiniteOrientedRibbon)
    (hc : F.graph.Connected) (hm : ∀ v, 2 ≤ F.graph.degree v)
    (hp : 0 < F.graph.defect) : Nonempty (MarkedCompleteSuppression F) := by
  obtain ⟨H, red, hcH, hmH⟩ := F.exists_suppression_to_minDegree_three hc hm hp
  obtain ⟨t, ht⟩ := red.sideTransport_with_degree_history
  exact ⟨⟨H, t, ht, hcH, hmH⟩⟩

def extract (F : FiniteOrientedRibbon)
    (hc : F.graph.Connected) (hm : ∀ v, 2 ≤ F.graph.degree v)
    (hp : 0 < F.graph.defect) : MarkedCompleteSuppression F :=
  Classical.choice (nonempty F hc hm hp)

variable (D : MarkedCompleteSuppression F)

def marks (marks : Fin s → F.Flag) : Fin s → D.reduced.Flag :=
  D.transport.markedFlag ∘ marks

theorem defect_eq : D.reduced.graph.defect = F.graph.defect :=
  D.history.reduction.defect_eq

theorem marks_distinct (marks : Fin s → F.Flag)
    (hdistinct : ∀ i j, i ≠ j → ¬ F.map.faceSetoid (marks i) (marks j)) :
    ∀ i j, i ≠ j → ¬ D.reduced.map.faceSetoid (D.marks marks i) (D.marks marks j) := by
  intro i j hij hface
  apply hdistinct i j hij
  apply Quotient.exact
  apply D.transport.faces.injective
  rw [← D.transport.markedFlag_face, ← D.transport.markedFlag_face]
  exact Quotient.sound hface

theorem everyFace_marked (marks : Fin s → F.Flag)
    (hexhaustive : ∀ f, ∃ j, F.map.faceSetoid f (marks j)) :
    ∀ f, ∃ j, D.reduced.map.faceSetoid f (D.marks marks j) := by
  intro f
  obtain ⟨g, hg⟩ := Quotient.exists_rep
    (D.transport.faces.symm (Quotient.mk D.reduced.map.faceSetoid f))
  obtain ⟨j, hj⟩ := hexhaustive g
  refine ⟨j, Quotient.exact ?_⟩
  change (Quotient.mk D.reduced.map.faceSetoid f : D.reduced.map.Face) =
    Quotient.mk D.reduced.map.faceSetoid (D.transport.markedFlag (marks j))
  rw [D.transport.markedFlag_face]
  apply D.transport.faces.symm.injective
  rw [D.transport.faces.symm_apply_apply, ← hg]
  exact Quotient.sound hj

def edgeCount : ℕ := D.reduced.graph.edgeCount

theorem vertexCard_eq (hd : F.graph.defect = (h : ℤ)) :
    Nat.card D.reduced.map.Vertex = D.edgeCount - h := by
  have hr := D.defect_eq.trans hd
  change (D.reduced.graph.edgeCount : ℤ) -
    (Fintype.card D.reduced.graph.Vertex : ℤ) = (h : ℤ) at hr
  letI : Fintype D.reduced.map.Vertex := D.reduced.graph.vertexFintype
  rw [Nat.card_eq_fintype_card]
  change Fintype.card D.reduced.graph.Vertex = D.edgeCount - h
  dsimp only [edgeCount]
  omega

theorem exists_standardMap (marks : Fin s → F.Flag)
    (hdistinct : ∀ i j, i ≠ j → ¬ F.map.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f, ∃ j, F.map.faceSetoid f (marks j))
    (hd : F.graph.defect = (h : ℤ)) :
    ∃ A : ActualMapClass.MarkedMap D.edgeCount s (D.edgeCount - h),
      ∃ e : FlagIso D.reduced.map A.map,
        ∀ j, e.equiv (D.marks marks j) = A.marks j := by
  have hhalf : Nat.card D.reduced.map.Halfedge = 2 * D.edgeCount := by
    letI : Fintype D.reduced.map.Halfedge := D.reduced.graph.dartFintype
    rw [Nat.card_eq_fintype_card]
    exact D.reduced.graph.card_dart_eq_two_mul_edgeCount
  exact Tails.ActualMapSurjection.exists_standardMarkedMap D.reduced.map (D.marks marks)
    (D.reduced.map.system_connected_of_toMultigraph_connected D.connected)
    (D.vertexCard_eq hd) hhalf D.minDegree
    (D.marks_distinct marks hdistinct) (D.everyFace_marked marks hexhaustive)

def standardMap (marks : Fin s → F.Flag)
    (hdistinct : ∀ i j, i ≠ j → ¬ F.map.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f, ∃ j, F.map.faceSetoid f (marks j))
    (hd : F.graph.defect = (h : ℤ)) :
    ActualMapClass.MarkedMap D.edgeCount s (D.edgeCount - h) :=
  Classical.choose (D.exists_standardMap marks hdistinct hexhaustive hd)

theorem standardMap_chart (marks : Fin s → F.Flag)
    (hdistinct : ∀ i j, i ≠ j → ¬ F.map.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f, ∃ j, F.map.faceSetoid f (marks j))
    (hd : F.graph.defect = (h : ℤ)) :
    ∃ e : FlagIso D.reduced.map (D.standardMap marks hdistinct hexhaustive hd).map,
      ∀ j, e.equiv (D.marks marks j) =
        (D.standardMap marks hdistinct hexhaustive hd).marks j :=
  Classical.choose_spec (D.exists_standardMap marks hdistinct hexhaustive hd)

theorem edge_range (hd : F.graph.defect = (h : ℤ)) (_hh : 0 < h) :
    D.edgeCount ∈ Finset.Icc (h + 1) (3 * h) := by
  have hr := D.defect_eq.trans hd
  letI : Nonempty D.reduced.graph.Vertex := D.connected.1
  have hv : 0 < Fintype.card D.reduced.graph.Vertex := Fintype.card_pos
  have he := (D.reduced.graph.reducedDegreeData D.minDegree).edge_le_three_defect
  change (D.reduced.graph.edgeCount : ℤ) -
    (Fintype.card D.reduced.graph.Vertex : ℤ) = (h : ℤ) at hr
  change (D.reduced.graph.edgeCount : ℤ) ≤
    3 * ((D.reduced.graph.edgeCount : ℤ) -
      (Fintype.card D.reduced.graph.Vertex : ℤ)) at he
  change D.reduced.graph.edgeCount ∈ Finset.Icc (h + 1) (3 * h)
  rw [Finset.mem_Icc]
  constructor <;> omega

/-- The old class index of a given actual full suppression. -/
def index (marks : Fin s → F.Flag)
    (hdistinct : ∀ i j, i ≠ j → ¬ F.map.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f, ∃ j, F.map.faceSetoid f (marks j))
    (hd : F.graph.defect = (h : ℤ)) (hh : 0 < h) :
    Tails.ModerateActualMapClasses s h :=
  ⟨⟨D.edgeCount, D.edge_range hd hh⟩,
    Quotient.mk _ (D.standardMap marks hdistinct hexhaustive hd)⟩

end MarkedCompleteSuppression

namespace ActualMapClass

/-- Standard marked charts determine the same size-indexed old class even
when the two presentations initially have different size parameters. -/
theorem moderateIndex_eq_of_markedIso {E E' s h : ℕ}
    (A : MarkedMap E s (E - h)) (B : MarkedMap E' s (E' - h))
    (e : FlagIso A.map B.map) (hm : ∀ j, e.equiv (A.marks j) = B.marks j)
    (hE : E ∈ Finset.Icc (h + 1) (3 * h))
    (hE' : E' ∈ Finset.Icc (h + 1) (3 * h)) :
    (⟨⟨E, hE⟩, Quotient.mk _ A⟩ : Tails.ModerateActualMapClasses s h) =
      ⟨⟨E', hE'⟩, Quotient.mk _ B⟩ := by
  have hEE' : E = E' := by
    have hc := Nat.card_congr e.halfedgeEquiv
    rw [A.halfedgeCount, B.halfedgeCount] at hc
    omega
  subst E'
  apply congrArg (fun q : Classes E s (E - h) =>
    (⟨⟨E, hE⟩, q⟩ : Tails.ModerateActualMapClasses s h))
  exact Quotient.sound ⟨e, hm⟩

end ActualMapClass

namespace MarkedCompleteSuppression

variable {F G : FiniteOrientedRibbon} {s h : ℕ}
    (D : MarkedCompleteSuppression F) (E : MarkedCompleteSuppression G)

/-- Full suppression gives one old class under every mark-preserving
oriented source chart, independently of all suppression choices. -/
theorem index_eq_of_comparison (marksF : Fin s → F.Flag) (marksG : Fin s → G.Flag)
    (hdistinctF : ∀ i j, i ≠ j → ¬ F.map.faceSetoid (marksF i) (marksF j))
    (hexhaustiveF : ∀ f, ∃ j, F.map.faceSetoid f (marksF j))
    (hdistinctG : ∀ i j, i ≠ j → ¬ G.map.faceSetoid (marksG i) (marksG j))
    (hexhaustiveG : ∀ f, ∃ j, G.map.faceSetoid f (marksG j))
    (hdF : F.graph.defect = (h : ℤ)) (hdG : G.graph.defect = (h : ℤ))
    (hh : 0 < h) (hminF : ∀ v, 2 ≤ F.graph.degree v)
    (e : FlagIso F.map G.map)
    (hO : ∀ f, G.orientation.endpoint (e.equiv f) = F.orientation.endpoint f)
    (hm : ∀ j, e.equiv (marksF j) = marksG j) :
    D.index marksF hdistinctF hexhaustiveF hdF hh =
      E.index marksG hdistinctG hexhaustiveG hdG hh := by
  obtain ⟨r, _, _, hr⟩ := D.transport.exists_completeComparison E.transport
    D.history E.history hminF D.minDegree E.minDegree e hO
  obtain ⟨a, ha⟩ := D.standardMap_chart marksF hdistinctF hexhaustiveF hdF
  obtain ⟨b, hb⟩ := E.standardMap_chart marksG hdistinctG hexhaustiveG hdG
  apply ActualMapClass.moderateIndex_eq_of_markedIso
    (D.standardMap marksF hdistinctF hexhaustiveF hdF)
    (E.standardMap marksG hdistinctG hexhaustiveG hdG)
    ((a.symm.trans r).trans b)
  intro j
  change b.equiv (r.equiv (a.equiv.symm
    ((D.standardMap marksF hdistinctF hexhaustiveF hdF).marks j))) = _
  rw [← ha j, a.equiv.symm_apply_apply]
  change b.equiv (r.equiv (D.transport.markedFlag (marksF j))) = _
  rw [hr, hm j]
  exact hb j

/-- Any standard chart of an actual full suppression computes its index. -/
theorem index_eq_standardChart (marks : Fin s → F.Flag)
    (hdistinct : ∀ i j, i ≠ j → ¬ F.map.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f, ∃ j, F.map.faceSetoid f (marks j))
    (hd : F.graph.defect = (h : ℤ)) (hh : 0 < h)
    {edge : ℕ} (A : ActualMapClass.MarkedMap edge s (edge - h))
    (a : FlagIso D.reduced.map A.map)
    (ha : ∀ j, a.equiv (D.marks marks j) = A.marks j)
    (hedge : edge ∈ Finset.Icc (h + 1) (3 * h)) :
    D.index marks hdistinct hexhaustive hd hh =
      (⟨⟨edge, hedge⟩, Quotient.mk _ A⟩ : Tails.ModerateActualMapClasses s h) := by
  obtain ⟨b, hb⟩ := D.standardMap_chart marks hdistinct hexhaustive hd
  apply ActualMapClass.moderateIndex_eq_of_markedIso
    (D.standardMap marks hdistinct hexhaustive hd) A (b.symm.trans a)
  intro j
  change a.equiv (b.equiv.symm
    ((D.standardMap marks hdistinct hexhaustive hd).marks j)) = _
  rw [← hb j, b.equiv.symm_apply_apply]
  exact ha j

end MarkedCompleteSuppression

namespace FlagIso

/-- One start mark on every face forces a mark-preserving chart to preserve
the prescribed endpoint roles. -/
theorem endpoint_eq_of_marks {α β : Type*} {M : FlagMap α} {N : FlagMap β}
    (e : FlagIso M N) (O : FaceOrientation M) (Q : FaceOrientation N)
    {s : ℕ} (marks : Fin s → α) (marks' : Fin s → β)
    (hexhaustive : ∀ f, ∃ j, M.faceSetoid f (marks j))
    (hm : ∀ j, e.equiv (marks j) = marks' j)
    (hO : ∀ j, O.endpoint (marks j) = false)
    (hQ : ∀ j, Q.endpoint (marks' j) = false) :
    ∀ f, Q.endpoint (e.equiv f) = O.endpoint f := by
  let P : FaceOrientation M :=
    { endpoint := fun f => Q.endpoint (e.equiv f)
      along := fun f => by rw [e.map0, Q.along]
      corner := fun f => by rw [e.map1, Q.corner] }
  have hP : ∀ j, P.endpoint (marks j) = false := by
    intro j
    change Q.endpoint (e.equiv (marks j)) = false
    rw [hm j, hQ j]
  have heq : O = P := O.eq_of_marks P marks hexhaustive hO hP
  intro f
  exact (congrArg (fun R : FaceOrientation M => R.endpoint f) heq).symm

end FlagIso

namespace MarkedCompleteSuppression

variable {F G : FiniteOrientedRibbon} {s h : ℕ}
    (D : MarkedCompleteSuppression F) (E : MarkedCompleteSuppression G)

/-- The endpoint hypothesis is automatic for actual indexed start marks. -/
theorem index_eq_of_markedChart (marksF : Fin s → F.Flag) (marksG : Fin s → G.Flag)
    (hdistinctF : ∀ i j, i ≠ j → ¬ F.map.faceSetoid (marksF i) (marksF j))
    (hexhaustiveF : ∀ f, ∃ j, F.map.faceSetoid f (marksF j))
    (hdistinctG : ∀ i j, i ≠ j → ¬ G.map.faceSetoid (marksG i) (marksG j))
    (hexhaustiveG : ∀ f, ∃ j, G.map.faceSetoid f (marksG j))
    (hdF : F.graph.defect = (h : ℤ)) (hdG : G.graph.defect = (h : ℤ))
    (hh : 0 < h) (hminF : ∀ v, 2 ≤ F.graph.degree v)
    (e : FlagIso F.map G.map) (hm : ∀ j, e.equiv (marksF j) = marksG j)
    (hstartF : ∀ j, F.orientation.endpoint (marksF j) = false)
    (hstartG : ∀ j, G.orientation.endpoint (marksG j) = false) :
    D.index marksF hdistinctF hexhaustiveF hdF hh =
      E.index marksG hdistinctG hexhaustiveG hdG hh :=
  D.index_eq_of_comparison E marksF marksG hdistinctF hexhaustiveF hdistinctG
    hexhaustiveG hdF hdG hh hminF e
    (e.endpoint_eq_of_marks F.orientation G.orientation marksF marksG
      hexhaustiveF hm hstartF hstartG) hm

end MarkedCompleteSuppression

namespace ActualMapClass
namespace RetainedMarkedMap

variable {E s V h : ℕ} (A : RetainedMarkedMap E s V)

/-- Face directions are fixed by the actual indexed raw marks. -/
def ribbon : FiniteOrientedRibbon :=
  FiniteOrientedRibbon.ofMap A.map
    (A.map.markedFaceOrientation A.marks A.distinctMarks A.everyFaceMarked)

theorem ribbon_mark_endpoint (j : Fin s) :
    A.ribbon.orientation.endpoint (A.marks j) = false :=
  A.map.markedFaceOrientation_endpoint_mark A.marks A.distinctMarks A.everyFaceMarked j

theorem ribbon_defect : A.ribbon.graph.defect = (E : ℤ) - (V : ℤ) := by
  change (A.map.toMultigraph.edgeCount : ℤ) -
    (Fintype.card A.map.toMultigraph.Vertex : ℤ) = _
  rw [A.edgeCount_eq, A.vertexCount_eq]

theorem ribbon_defect_of (hd : V + h = E) : A.ribbon.graph.defect = (h : ℤ) := by
  rw [A.ribbon_defect]
  omega

theorem ribbon_connected (hp : 0 < A.ribbon.graph.defect) : A.ribbon.graph.Connected := by
  have hE : 0 < E := by have := A.ribbon_defect; omega
  letI : Nonempty (StandardFlags E) :=
    ⟨((⟨0, by omega⟩ : Fin (2 * E)), false)⟩
  exact A.map.toMultigraph_connected A.connected

def completeSuppression (hd : V + h = E) (hh : 0 < h) :
    MarkedCompleteSuppression A.ribbon :=
  MarkedCompleteSuppression.extract A.ribbon
    (A.ribbon_connected (by rw [A.ribbon_defect_of hd]; exact_mod_cast hh))
    A.minDegree (by rw [A.ribbon_defect_of hd]; exact_mod_cast hh)

/-- Fully suppressing all degree-two vertices gives the old marked class. -/
def oldIndex (hd : V + h = E) (hh : 0 < h) : Tails.ModerateActualMapClasses s h :=
  (A.completeSuppression hd hh).index A.marks A.distinctMarks A.everyFaceMarked
    (A.ribbon_defect_of hd) hh

theorem oldIndex_eq_of_isomorphic {B : RetainedMarkedMap E s V}
    (hd : V + h = E) (hh : 0 < h) (hab : A.Isomorphic B) :
    A.oldIndex hd hh = B.oldIndex hd hh := by
  obtain ⟨e, hm⟩ := hab
  exact (A.completeSuppression hd hh).index_eq_of_markedChart
    (B.completeSuppression hd hh) A.marks B.marks A.distinctMarks A.everyFaceMarked
    B.distinctMarks B.everyFaceMarked (A.ribbon_defect_of hd) (B.ribbon_defect_of hd)
    hh A.minDegree e hm A.ribbon_mark_endpoint B.ribbon_mark_endpoint

/-- Any actual full suppression of a marked chart computes the projection.
This form applies before the retained map is put on standard flags. -/
theorem oldIndex_eq_of_fullSuppression {F : FiniteOrientedRibbon}
    (D : MarkedCompleteSuppression F) (marks : Fin s → F.Flag)
    (hdistinct : ∀ i j, i ≠ j → ¬ F.map.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f, ∃ j, F.map.faceSetoid f (marks j))
    (hmin : ∀ v, 2 ≤ F.graph.degree v)
    (hstart : ∀ j, F.orientation.endpoint (marks j) = false)
    (hdF : F.graph.defect = (h : ℤ)) (hd : V + h = E) (hh : 0 < h)
    (e : FlagIso F.map A.map) (hm : ∀ j, e.equiv (marks j) = A.marks j) :
    A.oldIndex hd hh = D.index marks hdistinct hexhaustive hdF hh := by
  exact (D.index_eq_of_markedChart (A.completeSuppression hd hh)
    marks A.marks hdistinct hexhaustive A.distinctMarks A.everyFaceMarked
    hdF (A.ribbon_defect_of hd) hh hmin e hm hstart A.ribbon_mark_endpoint).symm

end RetainedMarkedMap

/-- Full suppression descends to the genuine retained marked quotient. -/
def projectRetainedClasses {E s V h : ℕ} (hd : V + h = E) (hh : 0 < h) :
    RetainedClasses E s V → Tails.ModerateActualMapClasses s h :=
  Quotient.lift (fun A => A.oldIndex hd hh)
    (fun _ _ hab => RetainedMarkedMap.oldIndex_eq_of_isomorphic _ hd hh hab)

@[simp] theorem projectRetainedClasses_mk {E s V h : ℕ}
    (hd : V + h = E) (hh : 0 < h) (A : RetainedMarkedMap E s V) :
    projectRetainedClasses hd hh (Quotient.mk (retainedIsomorphismSetoid E s V) A) =
      A.oldIndex hd hh := rfl

/-- The canonical projection from actual retained classes at positive defect
to the old fully suppressed classes. Its domain uses the enlarged range. -/
def projectRetainedMapIndex {s h : ℕ} (hh : 0 < h) (q : RetainedMapIndex s h) :
    Tails.ModerateActualMapClasses s h :=
  projectRetainedClasses (by have := (Finset.mem_Icc.mp q.1.property).1; omega) hh q.2

@[simp] theorem projectRetainedMapIndex_mk {E s h : ℕ}
    (hh : 0 < h) (hE : E ∈ Finset.Icc (h + 1) (3 * h + s))
    (A : RetainedMarkedMap E s (E - h)) :
    projectRetainedMapIndex hh
      (⟨⟨E, hE⟩, Quotient.mk (retainedIsomorphismSetoid E s (E - h)) A⟩ :
        RetainedMapIndex s h) =
      A.oldIndex (by have := (Finset.mem_Icc.mp hE).1; omega) hh := rfl

end ActualMapClass

end
end GinibreProducts.Ribbon
