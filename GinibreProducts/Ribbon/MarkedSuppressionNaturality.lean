import GinibreProducts.Ribbon.MarkedFlagSuppression
import GinibreProducts.Ribbon.ActualMarkedVertexMap

/-!
# Independence of the unmarked suppression order

Every completed partial reduction retains exactly the original flags at
high vertices and at marked vertices.  Equal literal flag carriers give
the same three-involution map by boundary first return.  The resulting
isomorphism also preserves every indexed marked corner flag.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace RibbonSuppressionTransport

variable {F H : FiniteOrientedRibbon}

/-- A suppression retains the whole original supporting vertex of each
surviving flag. -/
theorem flag_range_iff_vertex_range (t : RibbonSuppressionTransport F H) (f : F.Flag) :
    f ∈ Set.range t.inclusion ↔
      ∃ v : H.map.Vertex, t.vertexMap v = Quotient.mk F.map.vertexSetoid f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨Quotient.mk H.map.vertexSetoid g, rfl⟩
  · rintro ⟨v, hv⟩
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

/-- The same carrier characterization applies to any one actual history
with a compatible surviving mark witness. -/
theorem IsDegreeTwoSuppression.marked_flag_range_iff {s : ℕ}
    {t : RibbonSuppressionTransport F H} (history : t.IsDegreeTwoSuppression)
    (marksF : Fin s → F.Flag) (marksH : Fin s → H.Flag)
    (hmarks : ∀ j, t.inclusion (marksH j) = marksF j)
    (hmin : ∀ v : F.graph.Vertex, 2 ≤ F.graph.degree v)
    (htwo : ∀ v : H.graph.Vertex, H.graph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk H.map.vertexSetoid (marksH j) : H.map.Vertex) = v)
    (f : F.Flag) :
    f ∈ Set.range t.inclusion ↔
      3 ≤ F.graph.degree (Quotient.mk F.map.vertexSetoid f) ∨
        ∃ j : Fin s, (Quotient.mk F.map.vertexSetoid (marksF j) : F.map.Vertex) =
          Quotient.mk F.map.vertexSetoid f := by
  rw [t.flag_range_iff_vertex_range]
  constructor
  · rintro ⟨w, hw⟩
    have hd := (history.degree_eq w).trans (congrArg F.graph.degree hw)
    by_cases hdegree : H.graph.degree w = 2
    · right
      obtain ⟨j, hj⟩ := htwo w hdegree
      refine ⟨j, ?_⟩
      have h := congrArg t.vertexMap hj
      rw [t.vertexMap_mk, hmarks] at h
      exact h.trans hw
    · left
      have hv := hmin (Quotient.mk F.map.vertexSetoid f)
      omega
  · rintro (hhigh | ⟨j, hj⟩)
    · exact history.high_survives _ (by omega)
    · refine ⟨Quotient.mk H.map.vertexSetoid (marksH j), ?_⟩
      rw [t.vertexMap_mk, hmarks, hj]

end RibbonSuppressionTransport

namespace MarkedFlagSuppressionReduction

variable {s : ℕ} {B C D : FiniteOrientedRibbon}
    {marks : Fin s → B.Flag} {marksC : Fin s → C.Flag} {marksD : Fin s → D.Flag}

/-- Any two completed partial reductions of the same marked actual core
are isomorphic by their original flag occurrences, preserving all marks
and the prescribed face directions. -/
theorem order_independent
    (redC : MarkedFlagSuppressionReduction B marks C marksC)
    (redD : MarkedFlagSuppressionReduction B marks D marksD)
    (hmin : ∀ v : B.graph.Vertex, 2 ≤ B.graph.degree v)
    (htwoC : ∀ v : C.graph.Vertex, C.graph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk C.map.vertexSetoid (marksC j) : C.map.Vertex) = v)
    (htwoD : ∀ v : D.graph.Vertex, D.graph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk D.map.vertexSetoid (marksD j) : D.map.Vertex) = v) :
    ∃ e : FlagIso C.map D.map,
      (∀ j, e.equiv (marksC j) = marksD j) ∧
      (∀ f, D.orientation.endpoint (e.equiv f) = C.orientation.endpoint f) := by
  obtain ⟨t, ht, hmC, hvC⟩ := redC.vertex_range_iff hmin htwoC
  obtain ⟨u, hu, hmD, hvD⟩ := redD.vertex_range_iff hmin htwoD
  have hcarrier : Set.range t.inclusion = Set.range u.inclusion := by
    ext f
    exact (t.flag_range_iff_vertex_range f).trans
      ((hvC _).trans ((hvD _).symm.trans (u.flag_range_iff_vertex_range f).symm))
  refine ⟨t.sameCarrierFlagIso u hcarrier ht.isSuppression hu.isSuppression, ?_, ?_⟩
  · intro j
    apply u.inclusion.injective
    change u.inclusion (t.sameCarrierEquiv u hcarrier (marksC j)) = u.inclusion (marksD j)
    rw [t.sameCarrierEquiv_inclusion, hmC, hmD]
  · intro f
    exact t.sameCarrierEquiv_orientation u hcarrier f

/-- Standardizing the two actual outputs gives the same genuine retained
marked isomorphism class.  The label charts need not agree. -/
theorem standardClass_eq {E V : ℕ}
    (redC : MarkedFlagSuppressionReduction B marks C marksC)
    (redD : MarkedFlagSuppressionReduction B marks D marksD)
    (hmin : ∀ v : B.graph.Vertex, 2 ≤ B.graph.degree v)
    (htwoC : ∀ v : C.graph.Vertex, C.graph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk C.map.vertexSetoid (marksC j) : C.map.Vertex) = v)
    (htwoD : ∀ v : D.graph.Vertex, D.graph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk D.map.vertexSetoid (marksD j) : D.map.Vertex) = v)
    (A A' : ActualMapClass.RetainedMarkedMap E s V)
    (c : FlagIso C.map A.map) (c' : FlagIso D.map A'.map)
    (hc : ∀ j, c.equiv (marksC j) = A.marks j)
    (hc' : ∀ j, c'.equiv (marksD j) = A'.marks j) :
    Quotient.mk (ActualMapClass.retainedIsomorphismSetoid E s V) A =
      Quotient.mk (ActualMapClass.retainedIsomorphismSetoid E s V) A' := by
  obtain ⟨e, hm, _hO⟩ := redC.order_independent redD hmin htwoC htwoD
  apply Quotient.sound
  refine ⟨(c.symm.trans e).trans c', ?_⟩
  intro j
  change c'.equiv (e.equiv (c.equiv.symm (A.marks j))) = A'.marks j
  rw [← hc j, c.equiv.symm_apply_apply, hm j, hc' j]

end MarkedFlagSuppressionReduction
end
end GinibreProducts.Ribbon
