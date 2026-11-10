import GinibreProducts.Ribbon.FlagSuppression
import GinibreProducts.Ribbon.FlagConnectivity
import GinibreProducts.Ribbon.IncidenceEquiv

/-! The surviving flag quotients identify the vertices and darts after a
degree-two splice. These equivalences preserve degrees and determine the new
defect. The flag retraction preserves connectivity. -/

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
  let e := D.halfedgeEquiv E.center hcenter
  let v := D.graphVertexEquiv E hcenter
  have hincidence (d : D.map.Halfedge) :
      D.map.halfedgeVertex d = w ↔ M.halfedgeVertex (e d).val = (v w).val := by
    rw [← D.incidence_compat E.center hcenter d]
    exact ⟨fun h => congrArg (fun u => (v u).val) h,
      fun h => v.injective (Subtype.ext h)⟩
  unfold FiniteMultigraph.degree
  apply Finset.card_bij (fun d _ => (e d).val)
  · intro d hd
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hincidence d).mp (Finset.mem_filter.mp hd).2⟩
  · intro d _ d' _ h
    exact e.injective (Subtype.ext h)
  · intro d hd
    have hv : M.halfedgeVertex d = (v w).val := (Finset.mem_filter.mp hd).2
    let oldDart : {a : M.Halfedge // M.halfedgeVertex a ≠ E.center} :=
      ⟨d, fun hc => (v w).property (hv.symm.trans hc)⟩
    refine ⟨e.symm oldDart, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      congrArg Subtype.val (e.apply_symm_apply oldDart)⟩
    apply (hincidence _).mpr
    rw [e.apply_symm_apply]
    exact hv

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

/-- Every degree-two vertex in the connected positive-defect sector admits
the flag splice, preserving connectivity and defect. -/
theorem exists_degreeTwo_flagSuppression (v : M.Vertex)
    (hdegree : M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected)
    (hhigh : ∃ w : M.toMultigraph.Vertex, 3 ≤ M.toMultigraph.degree w) :
    ∃ D : M.LocalSuppressionData,
      (∀ f, D.center f ↔ (Quotient.mk M.vertexSetoid f : M.Vertex) = v) ∧
      ∃ E : FiniteMultigraph.SuppressionData M.toMultigraph,
        E.center = v ∧
        D.map.toMultigraph.Connected ∧
        D.map.toMultigraph.defect = M.toMultigraph.defect := by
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
  exact ⟨D, (fun _ => Iff.rfl), E, hE,
    D.map_connected E hcenter hconn, D.map_defect E hcenter⟩

end GinibreProducts.Ribbon.FlagMap


