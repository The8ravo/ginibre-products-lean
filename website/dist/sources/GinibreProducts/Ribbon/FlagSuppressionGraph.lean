import GinibreProducts.Ribbon.FlagSuppression
import GinibreProducts.Ribbon.FlagMultigraph
import GinibreProducts.Ribbon.IncidenceEquiv

/-! The surviving flag quotients identify the vertices and darts after a
degree-two splice. These equivalences preserve degrees and determine the new
defect. The flag retraction preserves connectivity. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap.LocalSuppressionData

variable {α : Type*} {M : FlagMap α} (D : M.LocalSuppressionData)

theorem center_iff_of_old_vertex {f g : α} (h : M.vertexSetoid f g) :
    D.center f ↔ D.center g := by
  apply Iff.of_eq
  refine Setoid.eqvGen_le (s := Setoid.ker D.center) ?_ h
  rintro a b (rfl | rfl)
  · exact propext (D.stable1 a).symm
  · exact propext (D.stable2 a).symm

theorem old_vertex_of_new_vertex {f g : D.Alive}
    (h : D.map.vertexSetoid f g) : M.vertexSetoid f.val g.val := by
  refine Setoid.eqvGen_le (s := Setoid.comap Subtype.val M.vertexSetoid) ?_ h
  rintro a b (rfl | rfl)
  · exact M.vertex_r1 a.val
  · exact M.vertex_r2 a.val

theorem new_vertex_of_old_vertex {f g : D.Alive}
    (h : M.vertexSetoid f.val g.val) : D.map.vertexSetoid f g := by
  classical
  let extend (a : α) : D.Alive := if ha : ¬ D.center a then ⟨a, ha⟩ else f
  have aux : D.map.vertexSetoid (extend f.val) (extend g.val) := by
    refine Setoid.eqvGen_le (s := Setoid.comap extend D.map.vertexSetoid) ?_ h
    rintro a b (rfl | rfl) <;> change D.map.vertexSetoid (extend a) (extend _) <;>
      by_cases ha : ¬ D.center a
    · have hb := (not_congr (D.stable1 a)).mpr ha
      simp only [extend, dif_pos ha, dif_pos hb]
      exact D.map.vertex_r1 ⟨a, ha⟩
    · have hb := (not_congr (D.stable1 a)).not.mpr ha
      simpa only [extend, dif_neg ha, dif_neg hb] using D.map.vertexSetoid.refl f
    · have hb := (not_congr (D.stable2 a)).mpr ha
      simp only [extend, dif_pos ha, dif_pos hb]
      exact D.map.vertex_r2 ⟨a, ha⟩
    · have hb := (not_congr (D.stable2 a)).not.mpr ha
      simpa only [extend, dif_neg ha, dif_neg hb] using D.map.vertexSetoid.refl f
  simpa only [extend, dif_pos f.property, dif_pos g.property] using aux

theorem vertex_relation_iff (f g : D.Alive) :
    D.map.vertexSetoid f g ↔ M.vertexSetoid f.val g.val :=
  ⟨D.old_vertex_of_new_vertex, D.new_vertex_of_old_vertex⟩

theorem halfedge_relation_iff (f g : D.Alive) :
    D.map.halfedgeSetoid f g ↔ M.halfedgeSetoid f.val g.val := by
  change (f = g ∨ D.map.r2 f = g) ↔
    (f.val = g.val ∨ M.r2 f.val = g.val)
  exact or_congr Subtype.ext_iff Subtype.ext_iff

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

end GinibreProducts.Ribbon.FlagMap.LocalSuppressionData



namespace GinibreProducts.Ribbon.FlagMap.LocalSuppressionData

variable {α : Type} {M : FlagMap α} [Fintype α]
variable (D : M.LocalSuppressionData)

noncomputable instance aliveFintype : Fintype D.Alive := by
  classical
  exact inferInstance

noncomputable def graphVertexEquiv
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center) :
    D.map.Vertex ≃ {w : M.Vertex // w ≠ E.center} :=
  D.vertexEquiv E.center hcenter

theorem map_card_vertex_add_one
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center) :
    Fintype.card D.map.toMultigraph.Vertex + 1 =
      Fintype.card M.toMultigraph.Vertex := by
  classical
  letI : Fintype M.Vertex := M.toMultigraph.vertexFintype
  letI : Fintype D.map.Vertex := D.map.toMultigraph.vertexFintype
  letI : DecidableEq M.Vertex := M.toMultigraph.vertexDecidableEq
  have hcard := Fintype.card_congr (D.graphVertexEquiv E hcenter)
  exact (congrArg (fun n : ℕ => n + 1) hcard).trans
    (M.toMultigraph.card_vertex_ne_add_one E.center)

theorem map_card_dart_add_two
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center) :
    Fintype.card D.map.toMultigraph.Dart + 2 =
      Fintype.card M.toMultigraph.Dart := by
  classical
  letI : Fintype M.Halfedge := M.toMultigraph.dartFintype
  letI : Fintype D.map.Halfedge := D.map.toMultigraph.dartFintype
  letI : DecidableEq M.Vertex := M.toMultigraph.vertexDecidableEq
  have hcard := Fintype.card_congr (D.halfedgeEquiv E.center hcenter)
  exact (congrArg (fun n : ℕ => n + 2) hcard).trans
    (M.toMultigraph.card_dart_vertex_ne_add_two E.center E.left E.right E.distinct E.incident)

theorem map_defect
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center) :
    D.map.toMultigraph.defect = M.toMultigraph.defect :=
  M.toMultigraph.defect_eq_of_card_vertex_add_one_of_card_dart_add_two
    D.map.toMultigraph (D.map_card_vertex_add_one E hcenter)
    (D.map_card_dart_add_two E hcenter)

theorem map_degree
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center)
    (w : D.map.toMultigraph.Vertex) :
    D.map.toMultigraph.degree w =
      M.toMultigraph.degree (D.graphVertexEquiv E hcenter w).val := by
  classical
  letI : Fintype D.map.Halfedge := D.map.toMultigraph.dartFintype
  letI : Fintype M.Halfedge := M.toMultigraph.dartFintype
  let e := D.halfedgeEquiv E.center hcenter
  let v := D.graphVertexEquiv E hcenter
  have incidence (d : D.map.Halfedge) :
      D.map.halfedgeVertex d = w ↔ M.halfedgeVertex (e d).val = (v w).val := by
    rw [← D.incidence_compat E.center hcenter d]
    exact (v.injective.eq_iff).symm.trans Subtype.ext_iff
  let e' := (e.subtypeEquiv (q := fun d => M.halfedgeVertex d.val = (v w).val) incidence).trans
    (Equiv.subtypeSubtypeEquivSubtype
      (p := fun d : M.Halfedge => M.halfedgeVertex d ≠ E.center)
      (q := fun d : M.Halfedge => M.halfedgeVertex d = (v w).val)
      (fun h hz => (v w).property (h.symm.trans hz)))
  have degree_card (G : FiniteMultigraph) (u : G.Vertex) :
      G.degree u = Fintype.card {d : G.Dart // G.vertex d = u} :=
    (Fintype.card_subtype _).symm
  rw [degree_card, degree_card]
  exact Fintype.card_congr e'

theorem map_connected
    (E : FiniteMultigraph.SuppressionData M.toMultigraph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center)
    (hconn : M.toMultigraph.Connected) : D.map.toMultigraph.Connected := by
  obtain ⟨f, hf⟩ := Quotient.exists_rep (M.toMultigraph.vertex (M.toMultigraph.edgeFlip E.left))
  letI : Nonempty D.Alive :=
    ⟨⟨f, fun hc => E.left_external (hf.symm.trans ((hcenter f).mp hc))⟩⟩
  exact D.map.toMultigraph_connected
    (D.map_system_connected (M.system_connected_of_toMultigraph_connected hconn))

end GinibreProducts.Ribbon.FlagMap.LocalSuppressionData

namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type} (M : FlagMap α) [Fintype α]

/-- A connected degree-two vertex with a different surviving vertex
admits a flag splice preserving connectivity and defect. -/
theorem exists_degreeTwo_flagSuppression (v : M.Vertex)
    (hdegree : M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected)
    (hother : ∃ w : M.toMultigraph.Vertex, w ≠ v) :
    ∃ D : M.LocalSuppressionData,
      (∀ f, D.center f ↔ (Quotient.mk M.vertexSetoid f : M.Vertex) = v) ∧
      ∃ E : FiniteMultigraph.SuppressionData M.toMultigraph,
        E.center = v ∧
        D.map.toMultigraph.Connected ∧
        D.map.toMultigraph.defect = M.toMultigraph.defect := by
  have hext := M.toMultigraph.external_of_degree_two_connected v hdegree hconn hother
  let D := M.localSuppressionDataOfDegreeTwo v hdegree
    (fun f hf => hext (Quotient.mk M.halfedgeSetoid f) hf)
  obtain ⟨E, hE⟩ := M.toMultigraph.exists_suppressionData_of_degree_two v hdegree hext
  have hcenter : ∀ f, D.center f ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center := by
    intro f
    change ((Quotient.mk M.vertexSetoid f : M.Vertex) = v) ↔
      (Quotient.mk M.vertexSetoid f : M.Vertex) = E.center
    rw [hE]
  exact ⟨D, (fun _ => Iff.rfl), E, hE,
    D.map_connected E hcenter hconn, D.map_defect E hcenter⟩

end GinibreProducts.Ribbon.FlagMap
