import GinibreProducts.Ribbon.FlagSuppression
import GinibreProducts.Ribbon.IncidenceEquiv

/-! The flag suppression and the incidence splice have the same actual vertices, darts, supporting-vertex map, and edge involution. The quotient equivalences below are induced by inclusion of surviving flags. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap.LocalSuppressionData

variable {α : Type*} {M : FlagMap α} (D : M.LocalSuppressionData)

theorem center_iff_of_old_vertex {f g : α} (h : M.vertexSetoid f g) :
    D.center f ↔ D.center g := by
  change Relation.EqvGen
    (fun a b => M.r1 a = b ∨ M.r2 a = b) f g at h
  induction h with
  | rel f g h =>
      rcases h with rfl | rfl
      · exact (D.stable1 f).symm
      · exact (D.stable2 f).symm
  | refl f => exact Iff.rfl
  | symm f g _ ih => exact ih.symm
  | trans f g h _ _ hfg hgh => exact hfg.trans hgh

theorem old_vertex_of_new_vertex {f g : D.Alive}
    (h : D.map.vertexSetoid f g) : M.vertexSetoid f.val g.val := by
  change Relation.EqvGen
    (fun a b : D.Alive => D.map.r1 a = b ∨ D.map.r2 a = b) f g at h
  induction h with
  | rel f g h =>
      rcases h with rfl | rfl
      · exact M.vertex_r1 f.val
      · exact M.vertex_r2 f.val
  | refl f => exact M.vertexSetoid.refl _
  | symm f g _ ih => exact M.vertexSetoid.symm ih
  | trans f g h _ _ hfg hgh => exact M.vertexSetoid.trans hfg hgh

theorem new_vertex_of_old_vertex {f g : D.Alive}
    (h : M.vertexSetoid f.val g.val) : D.map.vertexSetoid f g := by
  have aux : ∀ {a b : α}, M.vertexSetoid a b →
      ∀ (ha : ¬ D.center a) (hb : ¬ D.center b),
        D.map.vertexSetoid ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab
    change Relation.EqvGen
      (fun x y => M.r1 x = y ∨ M.r2 x = y) a b at hab
    induction hab with
    | rel a b hab =>
        intro ha hb
        rcases hab with rfl | rfl
        · exact D.map.vertex_r1 ⟨a, ha⟩
        · exact D.map.vertex_r2 ⟨a, ha⟩
    | refl a =>
        intro ha hb
        exact D.map.vertexSetoid.refl _
    | symm a b _ ih =>
        intro ha hb
        exact D.map.vertexSetoid.symm (ih hb ha)
    | trans a b c hab hbc ihab ihbc =>
        intro ha hc
        have hb : ¬ D.center b :=
          fun hb => ha ((D.center_iff_of_old_vertex hab).mpr hb)
        exact D.map.vertexSetoid.trans (ihab ha hb) (ihbc hb hc)
  exact aux h f.property g.property

theorem vertex_relation_iff (f g : D.Alive) :
    D.map.vertexSetoid f g ↔ M.vertexSetoid f.val g.val :=
  ⟨D.old_vertex_of_new_vertex, D.new_vertex_of_old_vertex⟩

theorem halfedge_relation_iff (f g : D.Alive) :
    D.map.halfedgeSetoid f g ↔ M.halfedgeSetoid f.val g.val := by
  change (f = g ∨ D.map.r2 f = g) ↔
    (f.val = g.val ∨ M.r2 f.val = g.val)
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

noncomputable def halfedgeEquiv (v : M.Vertex)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = v) :
    D.map.Halfedge ≃ {h : M.Halfedge // M.halfedgeVertex h ≠ v} :=
  (Equiv.subtypeQuotientEquivQuotientSubtype
    (fun f : α => ¬ D.center f)
    (s₁ := M.halfedgeSetoid) (s₂ := D.map.halfedgeSetoid)
    (fun h : M.Halfedge => M.halfedgeVertex h ≠ v)
    (fun f => by
      change (¬ D.center f) ↔
        (Quotient.mk M.vertexSetoid f : M.Vertex) ≠ v
      exact not_congr (hcenter f))
    (fun f g => D.halfedge_relation_iff f g)).symm

noncomputable def vertexEquiv (v : M.Vertex)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = v) :
    D.map.Vertex ≃ {w : M.Vertex // w ≠ v} :=
  (Equiv.subtypeQuotientEquivQuotientSubtype
    (fun f : α => ¬ D.center f)
    (s₁ := M.vertexSetoid) (s₂ := D.map.vertexSetoid)
    (fun w : M.Vertex => w ≠ v)
    (fun f => not_congr (hcenter f))
    (fun f g => D.vertex_relation_iff f g)).symm

@[simp] theorem halfedgeEquiv_mk (v : M.Vertex)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = v) (f : D.Alive) :
    (D.halfedgeEquiv v hcenter
      (Quotient.mk D.map.halfedgeSetoid f)).val =
      Quotient.mk M.halfedgeSetoid f.val := rfl

@[simp] theorem vertexEquiv_mk (v : M.Vertex)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = v) (f : D.Alive) :
    (D.vertexEquiv v hcenter
      (Quotient.mk D.map.vertexSetoid f)).val =
      Quotient.mk M.vertexSetoid f.val := rfl

theorem incidence_compat (v : M.Vertex)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = v)
    (h : D.map.Halfedge) :
    (D.vertexEquiv v hcenter (D.map.halfedgeVertex h)).val =
      M.halfedgeVertex (D.halfedgeEquiv v hcenter h).val := by
  induction h using Quotient.inductionOn with
  | h f => rfl

theorem halfedge_r1_ne_of_center (f : α) (hf : D.center f) :
    (Quotient.mk M.halfedgeSetoid (M.r1 f) : M.Halfedge) ≠
      Quotient.mk M.halfedgeSetoid f := by
  intro h
  have hh := Quotient.exact h
  change M.r1 f = f ∨ M.r2 (M.r1 f) = f at hh
  rcases hh with hh | hh
  · exact M.free1 f hh
  · have hs : M.r1 f = M.r2 f := by
      have h' := congrArg M.r2 hh
      rw [M.involutive2] at h'
      exact h'
    exact D.separated12 f hf hs

end GinibreProducts.Ribbon.FlagMap.LocalSuppressionData



namespace GinibreProducts.Ribbon.FlagMap.LocalSuppressionData

variable {α : Type} {M : FlagMap α} [Fintype α]
variable (D : M.LocalSuppressionData)

noncomputable instance aliveFintype : Fintype D.Alive := by
  classical
  exact inferInstance

/-- On actual old halfedge classes, the flag splice is the incidence splice.
The `r1` move exchanges the two ports because it cannot fix an incidence at
the center and those two incidences exhaust the vertex. -/
theorem raw0_halfedge_eq_rawFlip
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center)
    (f : α) :
    (Quotient.mk M.halfedgeSetoid (D.raw0 f) : M.Halfedge) =
      E.rawFlip (Quotient.mk M.halfedgeSetoid f) := by
  classical
  let q : α → M.toMultigraph.Dart :=
    fun c => Quotient.mk M.halfedgeSetoid c
  have hports (c : α) (hc : D.center c) :
      q c = E.left ∨ q c = E.right :=
    (E.incident (q c)).mp ((hcenter c).mp hc)
  have hswapL (c : α) (hc : D.center c) (hl : q c = E.left) :
      q (M.r1 c) = E.right := by
    rcases hports (M.r1 c) ((D.stable1 c).mpr hc) with h | h
    · exact (D.halfedge_r1_ne_of_center c hc (h.trans hl.symm)).elim
    · exact h
  have hswapR (c : α) (hc : D.center c) (hr : q c = E.right) :
      q (M.r1 c) = E.left := by
    rcases hports (M.r1 c) ((D.stable1 c).mpr hc) with h | h
    · exact h
    · exact (D.halfedge_r1_ne_of_center c hc (h.trans hr.symm)).elim
  change q (D.raw0 f) = E.rawFlip (q f)
  by_cases hc : D.center (M.r0 f)
  · have hp := hports (M.r0 f) hc
    change M.toMultigraph.edgeFlip (q f) = E.left ∨
      M.toMultigraph.edgeFlip (q f) = E.right at hp
    rcases hp with hl | hr
    · calc
        q (D.raw0 f) = q (M.r0 (M.r1 (M.r0 f))) :=
          congrArg q (D.raw0_of_center f hc)
        _ = M.toMultigraph.edgeFlip (q (M.r1 (M.r0 f))) := rfl
        _ = M.toMultigraph.edgeFlip E.right :=
          congrArg M.toMultigraph.edgeFlip (hswapL (M.r0 f) hc hl)
        _ = E.rawFlip (q f) := by
          simp only [FiniteMultigraph.SuppressionData.rawFlip, if_pos hl]
    · have hnl : M.toMultigraph.edgeFlip (q f) ≠ E.left := by
        rw [hr]
        exact E.distinct.symm
      calc
        q (D.raw0 f) = q (M.r0 (M.r1 (M.r0 f))) :=
          congrArg q (D.raw0_of_center f hc)
        _ = M.toMultigraph.edgeFlip (q (M.r1 (M.r0 f))) := rfl
        _ = M.toMultigraph.edgeFlip E.left :=
          congrArg M.toMultigraph.edgeFlip (hswapR (M.r0 f) hc hr)
        _ = E.rawFlip (q f) := by
          simp only [FiniteMultigraph.SuppressionData.rawFlip,
            if_neg hnl, if_pos hr]
  · have hnl : M.toMultigraph.edgeFlip (q f) ≠ E.left := by
      intro h
      apply hc
      exact (hcenter (M.r0 f)).mpr
        ((E.incident (M.toMultigraph.edgeFlip (q f))).mpr (Or.inl h))
    have hnr : M.toMultigraph.edgeFlip (q f) ≠ E.right := by
      intro h
      apply hc
      exact (hcenter (M.r0 f)).mpr
        ((E.incident (M.toMultigraph.edgeFlip (q f))).mpr (Or.inr h))
    calc
      q (D.raw0 f) = q (M.r0 f) :=
        congrArg q (D.raw0_of_not_center f hc)
      _ = M.toMultigraph.edgeFlip (q f) := rfl
      _ = E.rawFlip (q f) := by
        simp only [FiniteMultigraph.SuppressionData.rawFlip,
          if_neg hnl, if_neg hnr]

theorem halfedgeEquiv_flip
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center)
    (h : D.map.Halfedge) :
    (D.halfedgeEquiv E.center hcenter (D.map.halfedgeFlip h)).val =
      E.rawFlip (D.halfedgeEquiv E.center hcenter h).val := by
  induction h using Quotient.inductionOn with
  | h f =>
      change (Quotient.mk M.halfedgeSetoid (D.raw0 f.val) : M.Halfedge) =
        E.rawFlip (Quotient.mk M.halfedgeSetoid f.val)
      exact D.raw0_halfedge_eq_rawFlip E hcenter f.val

noncomputable def graphDartEquiv
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center) :
    D.map.Halfedge ≃ E.graph.Dart :=
  D.halfedgeEquiv E.center hcenter

noncomputable def graphVertexEquiv
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center) :
    D.map.Vertex ≃ E.graph.Vertex :=
  D.vertexEquiv E.center hcenter

theorem graphDartEquiv_flip
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center)
    (h : D.map.Halfedge) :
    D.graphDartEquiv E hcenter (D.map.halfedgeFlip h) =
      E.graph.edgeFlip (D.graphDartEquiv E hcenter h) := by
  apply Subtype.ext
  change (D.halfedgeEquiv E.center hcenter (D.map.halfedgeFlip h)).val =
    E.rawFlip (D.halfedgeEquiv E.center hcenter h).val
  exact D.halfedgeEquiv_flip E hcenter h

theorem graph_incidence_compat
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center)
    (h : D.map.Halfedge) :
    D.graphVertexEquiv E hcenter (D.map.halfedgeVertex h) =
      E.graph.vertex (D.graphDartEquiv E hcenter h) := by
  apply Subtype.ext
  exact D.incidence_compat E.center hcenter h

/-- The actual suppressed flag graph is isomorphic to the graph obtained
by the already constructed incidence suppression. -/
noncomputable def graphEquiv
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center) :
    FiniteMultigraph.IncidenceEquiv D.map.toMultigraph E.graph where
  vertices := D.graphVertexEquiv E hcenter
  darts := D.graphDartEquiv E hcenter
  vertex_commutes := D.graph_incidence_compat E hcenter
  flip_commutes := D.graphDartEquiv_flip E hcenter

/-- These counts follow from the actual quotient equivalences. -/
theorem map_card_vertex_add_one
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center) :
    Fintype.card D.map.toMultigraph.Vertex + 1 =
      Fintype.card M.toMultigraph.Vertex := by
  rw [(D.graphEquiv E hcenter).card_vertex_eq]
  exact E.graph_card_vertex_add_one

theorem map_card_dart_add_two
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center) :
    Fintype.card D.map.toMultigraph.Dart + 2 =
      Fintype.card M.toMultigraph.Dart := by
  rw [(D.graphEquiv E hcenter).card_dart_eq]
  exact E.graph_card_dart_add_two

theorem map_edgeCount_add_one
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center) :
    D.map.toMultigraph.edgeCount + 1 = M.toMultigraph.edgeCount := by
  rw [(D.graphEquiv E hcenter).edgeCount_eq]
  exact E.graph_edgeCount_add_one

theorem map_defect
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center) :
    D.map.toMultigraph.defect = M.toMultigraph.defect :=
  (D.graphEquiv E hcenter).defect_eq.trans E.graph_defect

theorem map_degree
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center)
    (w : D.map.toMultigraph.Vertex) :
    D.map.toMultigraph.degree w =
      M.toMultigraph.degree (D.graphVertexEquiv E hcenter w).val := by
  rw [(D.graphEquiv E hcenter).degree_eq, E.graph_degree]
  rfl

theorem map_connected
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center)
    (hconn : M.toMultigraph.Connected) : D.map.toMultigraph.Connected :=
  (D.graphEquiv E hcenter).symm.connected_map (E.graph_connected hconn)

end GinibreProducts.Ribbon.FlagMap.LocalSuppressionData

namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type} (M : FlagMap α) [Fintype α]

/-- Every actual degree-two vertex in the connected positive-defect sector
admits the flag splice, with the exact incidence splice and face bijection. -/
theorem exists_degreeTwo_flagSuppression (v : M.Vertex)
    (hdegree : M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected)
    (hhigh : ∃ w : M.toMultigraph.Vertex, 3 ≤ M.toMultigraph.degree w) :
    ∃ D : M.LocalSuppressionData,
      (∀ f, D.center f ↔ (Quotient.mk M.vertexSetoid f : M.Vertex) = v) ∧
      ∃ E : FiniteMultigraph.SuppressionData M.toMultigraph,
        E.center = v ∧
        Nonempty (FiniteMultigraph.IncidenceEquiv D.map.toMultigraph E.graph) ∧
        D.map.toMultigraph.Connected ∧
        D.map.toMultigraph.defect = M.toMultigraph.defect ∧
        Nat.card D.map.Face = Nat.card M.Face ∧
        (M.system.IsConnected → D.map.system.IsConnected) := by
  let D := M.localSuppressionDataOfDegreeTwoConnectedHigh v hdegree hconn hhigh
  obtain ⟨E, hE⟩ :=
    M.toMultigraph.exists_suppressionData_of_degree_two_connected_high
      v hdegree hconn hhigh
  have hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center := by
    intro f
    change ((Quotient.mk M.vertexSetoid f : M.Vertex) = v) ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center
    rw [hE]
  refine ⟨D, (fun _ => Iff.rfl), E, hE, ⟨D.graphEquiv E hcenter⟩,
    D.map_connected E hcenter hconn, D.map_defect E hcenter, ?_,
    D.map_system_connected⟩
  exact (Nat.card_congr D.faceEquiv).symm

/-- A connected degree-two cycle can be contracted while another vertex
remains, with the same actual incidence and face identifications. -/
theorem exists_degreeTwo_flagSuppression_of_other (v : M.Vertex)
    (hdegree : M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected)
    (hother : ∃ w : M.toMultigraph.Vertex, w ≠ v) :
    ∃ D : M.LocalSuppressionData,
      (∀ f, D.center f ↔ (Quotient.mk M.vertexSetoid f : M.Vertex) = v) ∧
      ∃ E : FiniteMultigraph.SuppressionData M.toMultigraph,
        E.center = v ∧
        Nonempty (FiniteMultigraph.IncidenceEquiv D.map.toMultigraph E.graph) ∧
        D.map.toMultigraph.Connected ∧
        D.map.toMultigraph.defect = M.toMultigraph.defect ∧
        Nat.card D.map.Face = Nat.card M.Face ∧
        (M.system.IsConnected → D.map.system.IsConnected) := by
  let D := M.localSuppressionDataOfDegreeTwoConnectedOther v hdegree hconn hother
  obtain ⟨E, hE⟩ := M.toMultigraph.exists_suppressionData_of_degree_two v hdegree
    (M.toMultigraph.external_of_degree_two_connected v hdegree hconn hother)
  have hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center := by
    intro f
    change ((Quotient.mk M.vertexSetoid f : M.Vertex) = v) ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center
    rw [hE]
  refine ⟨D, (fun _ => Iff.rfl), E, hE, ⟨D.graphEquiv E hcenter⟩,
    D.map_connected E hcenter hconn, D.map_defect E hcenter, ?_,
    D.map_system_connected⟩
  exact (Nat.card_congr D.faceEquiv).symm

end GinibreProducts.Ribbon.FlagMap


