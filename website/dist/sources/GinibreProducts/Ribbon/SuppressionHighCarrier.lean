import GinibreProducts.Ribbon.SuppressionFirstReturn
import GinibreProducts.Ribbon.ArrivalSegment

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

/-- The final minimum-degree-three vertex carrier is canonical inside the
original minimum-degree-two graph. -/
theorem IsDegreeTwoSuppression.vertex_range_iff {t : RibbonSuppressionTransport F H}
    (history : t.IsDegreeTwoSuppression)
    (_hminF : ∀ v, 2 ≤ F.graph.degree v) (hminH : ∀ v, 3 ≤ H.graph.degree v)
    (v : F.map.Vertex) :
    (∃ w, t.vertexMap w = v) ↔ 3 ≤ F.graph.degree v := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [← history.degree_eq]
    exact hminH w
  · intro hv
    exact history.high_survives v (by omega)

private theorem flag_in_range_of_vertex_in_range (t : RibbonSuppressionTransport F H)
    (f : F.Flag) (h : ∃ v, t.vertexMap v = Quotient.mk F.map.vertexSetoid f) :
    f ∈ Set.range t.inclusion := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨g, rfl⟩ := Quotient.exists_rep v
  have hrel : F.map.vertexSetoid (t.inclusion g) f := Quotient.exact hv
  have stable : ∀ {x y : F.Flag}, F.map.vertexSetoid x y →
      (x ∈ Set.range t.inclusion ↔ y ∈ Set.range t.inclusion) := by
    intro x y hxy
    change Relation.EqvGen (fun a b => F.map.r1 a = b ∨ F.map.r2 a = b) x y at hxy
    induction hxy with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact (t.mem_range_inclusion_corner_iff x).symm
      · constructor
        · rintro ⟨g, rfl⟩
          exact ⟨H.map.r2 g, t.strip g⟩
        · rintro ⟨g, hg⟩
          refine ⟨H.map.r2 g, ?_⟩
          rw [t.strip, hg, F.map.involutive2]
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ hxy hyz => exact hxy.trans hyz
  exact (stable hrel).mp ⟨g, rfl⟩

/-- Every flag at an original high-degree vertex survives, and no other
flag survives. This is equality of actual flag occurrences. -/
theorem IsDegreeTwoSuppression.flag_range_iff {t : RibbonSuppressionTransport F H}
    (history : t.IsDegreeTwoSuppression)
    (hminF : ∀ v, 2 ≤ F.graph.degree v) (hminH : ∀ v, 3 ≤ H.graph.degree v)
    (f : F.Flag) :
    f ∈ Set.range t.inclusion ↔
      3 ≤ F.graph.degree (Quotient.mk F.map.vertexSetoid f) := by
  rw [← history.vertex_range_iff hminF hminH]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨Quotient.mk H.map.vertexSetoid g, rfl⟩
  · exact t.flag_in_range_of_vertex_in_range f

theorem IsDegreeTwoSuppression.carrier_eq {t : RibbonSuppressionTransport F H}
    {u : RibbonSuppressionTransport F J} (ht : t.IsDegreeTwoSuppression)
    (hu : u.IsDegreeTwoSuppression) (hminF : ∀ v, 2 ≤ F.graph.degree v)
    (hminH : ∀ v, 3 ≤ H.graph.degree v) (hminJ : ∀ v, 3 ≤ J.graph.degree v) :
    Set.range t.inclusion = Set.range u.inclusion := by
  ext f
  exact (ht.flag_range_iff hminF hminH f).trans (hu.flag_range_iff hminF hminJ f).symm

/-- The intermediate flags of an actual reduced edge are distinct original
positions at degree-two vertices. Its terminal flag is the prescribed
opposite end in the reduced map. -/
theorem IsDegreeTwoSuppression.chain_ordered_positions
    {t : RibbonSuppressionTransport F H} (history : t.IsDegreeTwoSuppression)
    (hminF : ∀ v, 2 ≤ F.graph.degree v) (hminH : ∀ v, 3 ≤ H.graph.degree v)
    (f : H.orientation.StartFlag) :
    ∃ n : ℕ,
      ((fun x => F.map.r0 (F.map.r1 x))^[n]) (F.map.r0 (t.inclusion f.val)) =
        t.inclusion (H.map.r0 f.val) ∧
      (∀ i : ℕ, i < n →
        F.graph.degree (Quotient.mk F.map.vertexSetoid
          (((fun x => F.map.r0 (F.map.r1 x))^[i])
            (F.map.r0 (t.inclusion f.val)))) = 2) ∧
      Function.Injective (fun i : Fin (n + 1) =>
        ((fun x => F.map.r0 (F.map.r1 x))^[i.val]) (F.map.r0 (t.inclusion f.val))) := by
  have harc := t.chain_firstArrival history.isSuppression.firstReturnCompatible f
  obtain ⟨n, hend, havoid, hinj⟩ := harc.exists_ordered_segment
  refine ⟨n, hend, ?_, hinj⟩
  intro i hi
  let g := ((fun x => F.map.r0 (F.map.r1 x))^[i]) (F.map.r0 (t.inclusion f.val))
  have hlow := hminF (Quotient.mk F.map.vertexSetoid g)
  have hnot : ¬ 3 ≤ F.graph.degree (Quotient.mk F.map.vertexSetoid g) := by
    intro hhigh
    exact havoid i hi ((history.flag_range_iff hminF hminH g).mpr hhigh)
  change F.graph.degree (Quotient.mk F.map.vertexSetoid g) = 2
  omega

/-- Both incidence degree and boundary first-return data give one canonical
flag map, without assuming that the chosen suppression orders agree. -/
def reducedCoreFlagIso (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport F J) (ht : t.IsDegreeTwoSuppression)
    (hu : u.IsDegreeTwoSuppression) (hminF : ∀ v, 2 ≤ F.graph.degree v)
    (hminH : ∀ v, 3 ≤ H.graph.degree v) (hminJ : ∀ v, 3 ≤ J.graph.degree v) :
    FlagIso H.map J.map :=
  t.sameCarrierFlagIso u (ht.carrier_eq hu hminF hminH hminJ)
    ht.isSuppression hu.isSuppression

end RibbonSuppressionTransport

theorem FlagSuppressionReduction.sideTransport_with_degree_history
    {F H : FiniteOrientedRibbon} (red : FlagSuppressionReduction F H) :
    ∃ t : RibbonSuppressionTransport F H, t.IsDegreeTwoSuppression := by
  induction red with
  | refl F => exact ⟨RibbonSuppressionTransport.refl F, .refl F⟩
  | @step F H D E hcenter tail ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨(F.suppressionTransport D).trans t, .suppress F D E hcenter t ht⟩

end
end GinibreProducts.Ribbon
