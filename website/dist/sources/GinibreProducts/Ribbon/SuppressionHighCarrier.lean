import GinibreProducts.Ribbon.SuppressionFirstReturn
import GinibreProducts.Ribbon.BoundaryGap

/-!
# The original high-degree carrier of an actual suppression

The incidence witness and the literal flag transport are kept in one
history. Surviving vertices retain their degrees, and every original
vertex whose degree differs from two survives. If the final graph has
minimum degree three, its flags are exactly the original flags at vertices
of degree at least three. No choice of splicing order enters this carrier.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace FiniteMultigraph.SuppressionData

theorem center_degree_eq_two {G : FiniteMultigraph} (E : SuppressionData G) :
    G.degree E.center = 2 := by
  classical
  have hset : Finset.univ.filter (fun d => G.vertex d = E.center) = {E.left, E.right} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    exact E.incident d
  unfold FiniteMultigraph.degree
  rw [hset]
  simp [E.distinct]

end FiniteMultigraph.SuppressionData

namespace RibbonSuppressionTransport

variable {F H J : FiniteOrientedRibbon}

private theorem old_vertex_of_new (t : RibbonSuppressionTransport F H)
    {f g : H.Flag} (h : H.map.vertexSetoid f g) :
    F.map.vertexSetoid (t.inclusion f) (t.inclusion g) := by
  change Relation.EqvGen (fun a b => H.map.r1 a = b ∨ H.map.r2 a = b) f g at h
  induction h with
  | rel f g h =>
    rcases h with rfl | rfl
    · rw [t.corner]
      exact F.map.vertex_r1 (t.inclusion f)
    · rw [t.strip]
      exact F.map.vertex_r2 (t.inclusion f)
  | refl f => exact F.map.vertexSetoid.refl _
  | symm f g _ ih => exact F.map.vertexSetoid.symm ih
  | trans f g k _ _ hfg hgk => exact F.map.vertexSetoid.trans hfg hgk

/-- The original supporting vertex of each surviving vertex. -/
def vertexMap (t : RibbonSuppressionTransport F H) : H.map.Vertex → F.map.Vertex :=
  Quotient.lift (fun f => Quotient.mk F.map.vertexSetoid (t.inclusion f))
    (fun _ _ h => Quotient.sound (t.old_vertex_of_new h))

@[simp] theorem vertexMap_mk (t : RibbonSuppressionTransport F H) (f : H.Flag) :
    t.vertexMap (Quotient.mk H.map.vertexSetoid f) =
      Quotient.mk F.map.vertexSetoid (t.inclusion f) := rfl

@[simp] theorem vertexMap_refl (F : FiniteOrientedRibbon) (v : F.map.Vertex) :
    (refl F).vertexMap v = v := by
  induction v using Quotient.inductionOn with
  | h f => rfl

@[simp] theorem vertexMap_trans (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport H J) (v : J.map.Vertex) :
    (t.trans u).vertexMap v = t.vertexMap (u.vertexMap v) := by
  induction v using Quotient.inductionOn with
  | h f => rfl

/-- The local incidence suppression belongs to the very same flag history. -/
inductive IsDegreeTwoSuppression : {F H : FiniteOrientedRibbon} →
    RibbonSuppressionTransport F H → Prop
  | refl (F : FiniteOrientedRibbon) :
      IsDegreeTwoSuppression (RibbonSuppressionTransport.refl F)
  | suppress (F : FiniteOrientedRibbon) (D : F.map.LocalSuppressionData)
      (E : FiniteMultigraph.SuppressionData F.graph)
      (hcenter : ∀ f, D.center f ↔
        (Quotient.mk F.map.vertexSetoid f : F.map.Vertex) = E.center)
      {H : FiniteOrientedRibbon} (tail : RibbonSuppressionTransport (F.suppress D) H)
      (history : IsDegreeTwoSuppression tail) :
      IsDegreeTwoSuppression ((F.suppressionTransport D).trans tail)

theorem IsDegreeTwoSuppression.isSuppression {t : RibbonSuppressionTransport F H}
    (history : t.IsDegreeTwoSuppression) : t.IsSuppression := by
  induction history with
  | refl F => exact .refl F
  | suppress F D E hcenter tail _ ih => exact .suppress F D tail ih

theorem IsDegreeTwoSuppression.vertex_relation_iff {t : RibbonSuppressionTransport F H}
    (history : t.IsDegreeTwoSuppression) (f g : H.Flag) :
    H.map.vertexSetoid f g ↔ F.map.vertexSetoid (t.inclusion f) (t.inclusion g) := by
  induction history with
  | refl F => rfl
  | suppress F D E hcenter tail _ ih =>
    exact (ih f g).trans (D.vertex_relation_iff (tail.inclusion f) (tail.inclusion g))

theorem IsDegreeTwoSuppression.vertexMap_injective {t : RibbonSuppressionTransport F H}
    (history : t.IsDegreeTwoSuppression) : Function.Injective t.vertexMap := by
  intro v w h
  induction v using Quotient.inductionOn with
  | h f =>
    induction w using Quotient.inductionOn with
    | h g =>
      exact Quotient.sound ((history.vertex_relation_iff f g).mpr (Quotient.exact h))

def vertexEmbedding (t : RibbonSuppressionTransport F H)
    (history : t.IsDegreeTwoSuppression) : H.map.Vertex ↪ F.map.Vertex :=
  ⟨t.vertexMap, history.vertexMap_injective⟩

private theorem vertexMap_suppress (F : FiniteOrientedRibbon)
    (D : F.map.LocalSuppressionData) (E : FiniteMultigraph.SuppressionData F.graph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk F.map.vertexSetoid f : F.map.Vertex) = E.center)
    (v : (F.suppress D).map.Vertex) :
    (F.suppressionTransport D).vertexMap v = (D.graphVertexEquiv E hcenter v).val := by
  induction v using Quotient.inductionOn with
  | h f => rfl

private theorem degree_eq_suppress (F : FiniteOrientedRibbon)
    (D : F.map.LocalSuppressionData) (E : FiniteMultigraph.SuppressionData F.graph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk F.map.vertexSetoid f : F.map.Vertex) = E.center)
    (v : (F.suppress D).map.Vertex) :
    (F.suppress D).graph.degree v =
      F.graph.degree ((F.suppressionTransport D).vertexMap v) := by
  rw [vertexMap_suppress F D E hcenter]
  exact D.map_degree E hcenter v

/-- Degrees are preserved at their original supporting vertices. -/
theorem IsDegreeTwoSuppression.degree_eq {t : RibbonSuppressionTransport F H}
    (history : t.IsDegreeTwoSuppression) (v : H.map.Vertex) :
    H.graph.degree v = F.graph.degree (t.vertexMap v) := by
  induction history with
  | refl F => rw [vertexMap_refl]
  | suppress F D E hcenter tail _ ih =>
    rw [vertexMap_trans]
    exact (ih v).trans (degree_eq_suppress F D E hcenter (tail.vertexMap v))

private theorem high_survives_suppress (F : FiniteOrientedRibbon)
    (D : F.map.LocalSuppressionData) (E : FiniteMultigraph.SuppressionData F.graph)
    (hcenter : ∀ f, D.center f ↔
      (Quotient.mk F.map.vertexSetoid f : F.map.Vertex) = E.center)
    (v : F.map.Vertex) (hv : F.graph.degree v ≠ 2) :
    ∃ w, (F.suppressionTransport D).vertexMap w = v := by
  have hne : v ≠ E.center := by
    intro h
    apply hv
    rw [h]
    exact E.center_degree_eq_two
  let e := D.graphVertexEquiv E hcenter
  refine ⟨e.symm ⟨v, hne⟩, ?_⟩
  rw [vertexMap_suppress F D E hcenter]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨v, hne⟩)

/-- Every original vertex of degree other than two is retained. -/
theorem IsDegreeTwoSuppression.high_survives {t : RibbonSuppressionTransport F H}
    (history : t.IsDegreeTwoSuppression) (v : F.map.Vertex)
    (hv : F.graph.degree v ≠ 2) : ∃ w, t.vertexMap w = v := by
  induction history with
  | refl F => exact ⟨v, vertexMap_refl F v⟩
  | suppress F D E hcenter tail _ ih =>
    obtain ⟨w, hw⟩ := high_survives_suppress F D E hcenter v hv
    have hdegree : (F.suppress D).graph.degree w ≠ 2 := by
      rw [degree_eq_suppress F D E hcenter, hw]
      exact hv
    obtain ⟨z, hz⟩ := ih w hdegree
    refine ⟨z, ?_⟩
    rw [vertexMap_trans, hz, hw]


end RibbonSuppressionTransport

end
end GinibreProducts.Ribbon
