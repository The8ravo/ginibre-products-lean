import GinibreProducts.Ribbon.SuppressionHighCarrier

/-!
# Suppression that retains every marked corner

Only a degree-two vertex carrying none of the indexed marked flags may be
removed.  Thus the remaining degree-two vertices are genuine vertices of
the actual three-involution map.  Each mark retains its literal flag and
corner occurrence, its face, and its prescribed boundary direction.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace RibbonSuppressionTransport

theorem IsDegreeTwoSuppression.trans {F H J : FiniteOrientedRibbon}
    {t : RibbonSuppressionTransport F H} {u : RibbonSuppressionTransport H J}
    (ht : t.IsDegreeTwoSuppression) (hu : u.IsDegreeTwoSuppression) :
    (t.trans u).IsDegreeTwoSuppression := by
  induction ht with
  | refl F => exact hu
  | suppress F D E hcenter tail history ih =>
      exact .suppress F D E hcenter (tail.trans u) (ih hu)

end RibbonSuppressionTransport

/-- An actual flag splice is allowed only when all marked flags survive. -/
inductive MarkedFlagSuppressionReduction {s : ℕ} :
    (B : FiniteOrientedRibbon) → (Fin s → B.Flag) →
      (C : FiniteOrientedRibbon) → (Fin s → C.Flag) → Prop
  | refl (B : FiniteOrientedRibbon) (marks : Fin s → B.Flag) :
      MarkedFlagSuppressionReduction B marks B marks
  | step {B C : FiniteOrientedRibbon} {marks : Fin s → B.Flag}
      {marksC : Fin s → C.Flag}
      (D : B.map.LocalSuppressionData)
      (E : FiniteMultigraph.SuppressionData B.graph)
      (hcenter : ∀ f, D.center f ↔
        (Quotient.mk B.map.vertexSetoid f : B.map.Vertex) = E.center)
      (halive : ∀ j, ¬ D.center (marks j))
      (tail : MarkedFlagSuppressionReduction (B.suppress D)
        (fun j => ⟨marks j, halive j⟩) C marksC) :
      MarkedFlagSuppressionReduction B marks C marksC

namespace MarkedFlagSuppressionReduction

variable {s : ℕ} {B C : FiniteOrientedRibbon}
    {marks : Fin s → B.Flag} {marksC : Fin s → C.Flag}

/-- Forgetting the restriction on marks gives the original actual reduction. -/
theorem forget (red : MarkedFlagSuppressionReduction B marks C marksC) :
    FlagSuppressionReduction B C := by
  induction red with
  | refl B marks => exact .refl B
  | step D E hcenter halive tail ih => exact .step D E hcenter ih

/-- A single compatible witness retains the literal marked flags, all
surviving corner and strip moves, boundary directions, and actual faces. -/
theorem transport (red : MarkedFlagSuppressionReduction B marks C marksC) :
    ∃ t : RibbonSuppressionTransport B C,
      ∀ j, t.inclusion (marksC j) = marks j := by
  induction red with
  | refl B marks => exact ⟨RibbonSuppressionTransport.refl B, fun _ => rfl⟩
  | step D E hcenter halive tail ih =>
      obtain ⟨t, hmarks⟩ := ih
      refine ⟨(FiniteOrientedRibbon.suppressionTransport _ D).trans t, ?_⟩
      intro j
      exact congrArg Subtype.val (hmarks j)

/-- The incidence witnesses and the marked flags belong to the same
actual suppression transport. -/
theorem transport_with_degree_history
    (red : MarkedFlagSuppressionReduction B marks C marksC) :
    ∃ t : RibbonSuppressionTransport B C,
      t.IsDegreeTwoSuppression ∧ ∀ j, t.inclusion (marksC j) = marks j := by
  induction red with
  | refl B marks =>
      exact ⟨RibbonSuppressionTransport.refl B,
        RibbonSuppressionTransport.IsDegreeTwoSuppression.refl B, fun _ => rfl⟩
  | step D E hcenter halive tail ih =>
      obtain ⟨t, ht, hmarks⟩ := ih
      refine ⟨(FiniteOrientedRibbon.suppressionTransport _ D).trans t,
        .suppress _ D E hcenter t ht, ?_⟩
      intro j
      exact congrArg Subtype.val (hmarks j)

theorem mark_endpoint (red : MarkedFlagSuppressionReduction B marks C marksC)
    (j : Fin s) :
    C.orientation.endpoint (marksC j) = B.orientation.endpoint (marks j) := by
  obtain ⟨t, hm⟩ := red.transport
  rw [t.orientation, hm]

/-- Both flags of each marked corner survive, even if several marked
corners have the same supporting vertex. -/
theorem markedCorner_survives
    (red : MarkedFlagSuppressionReduction B marks C marksC) :
    ∃ inclusion : C.Flag ↪ B.Flag,
      (∀ j, inclusion (marksC j) = marks j) ∧
      (∀ j, inclusion (C.map.r1 (marksC j)) = B.map.r1 (marks j)) := by
  obtain ⟨t, hm⟩ := red.transport
  refine ⟨t.inclusion, hm, ?_⟩
  intro j
  rw [t.corner, hm]

theorem distinctMarks_result
    (red : MarkedFlagSuppressionReduction B marks C marksC)
    (hdistinct : ∀ i j : Fin s, i ≠ j →
      ¬ B.map.faceSetoid (marks i) (marks j)) :
    ∀ i j : Fin s, i ≠ j → ¬ C.map.faceSetoid (marksC i) (marksC j) := by
  obtain ⟨t, hm⟩ := red.transport
  intro i j hij hface
  apply hdistinct i j hij
  apply Quotient.exact
  apply t.faces.injective
  have hi := t.face_inclusion (marksC i)
  have hj := t.face_inclusion (marksC j)
  rw [hm] at hi hj
  exact hi.trans ((Quotient.sound hface).trans hj.symm)

theorem everyFaceMarked_result
    (red : MarkedFlagSuppressionReduction B marks C marksC)
    (hcover : ∀ f : B.Flag, ∃ j : Fin s, B.map.faceSetoid f (marks j)) :
    ∀ f : C.Flag, ∃ j : Fin s, C.map.faceSetoid f (marksC j) := by
  obtain ⟨t, hm⟩ := red.transport
  intro f
  obtain ⟨j, hj⟩ := hcover (t.inclusion f)
  refine ⟨j, Quotient.exact ?_⟩
  have h := congrArg t.faces (Quotient.sound hj)
  rw [t.face_inclusion] at h
  have hmj := t.face_inclusion (marksC j)
  rw [hm] at hmj
  exact h.trans hmj

/-- The retained supporting vertices are exactly the old high vertices
and the vertices carrying the indexed marked corners. -/
theorem vertex_range_iff
    (red : MarkedFlagSuppressionReduction B marks C marksC)
    (hmin : ∀ v : B.graph.Vertex, 2 ≤ B.graph.degree v)
    (htwo : ∀ v : C.graph.Vertex, C.graph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk C.map.vertexSetoid (marksC j) : C.map.Vertex) = v) :
    ∃ t : RibbonSuppressionTransport B C,
      t.IsDegreeTwoSuppression ∧
      (∀ j, t.inclusion (marksC j) = marks j) ∧
      (∀ v : B.graph.Vertex, (∃ w : C.graph.Vertex, t.vertexMap w = v) ↔
        3 ≤ B.graph.degree v ∨
          ∃ j : Fin s, (Quotient.mk B.map.vertexSetoid (marks j) : B.map.Vertex) = v) := by
  obtain ⟨t, ht, hm⟩ := red.transport_with_degree_history
  refine ⟨t, ht, hm, ?_⟩
  intro v
  constructor
  · rintro ⟨w, rfl⟩
    have hd := ht.degree_eq w
    by_cases hdegree : C.graph.degree w = 2
    · right
      obtain ⟨j, hj⟩ := htwo w hdegree
      refine ⟨j, ?_⟩
      have h := congrArg t.vertexMap hj
      rw [t.vertexMap_mk, hm] at h
      exact h
    · left
      have hv := hmin (t.vertexMap w)
      omega
  · rintro (hhigh | ⟨j, hj⟩)
    · exact ht.high_survives v (by omega)
    · refine ⟨Quotient.mk C.map.vertexSetoid (marksC j), ?_⟩
      rw [t.vertexMap_mk, hm, hj]

end MarkedFlagSuppressionReduction

namespace FiniteOrientedRibbon

/-- Repeated suppression removes only unmarked degree-two vertices.
The measure is the number of actual flags. -/
theorem exists_markPreserving_suppression {s : ℕ} (B : FiniteOrientedRibbon)
    (marks : Fin s → B.Flag)
    (hconn : B.graph.Connected)
    (hmin : ∀ v : B.graph.Vertex, 2 ≤ B.graph.degree v)
    (hpos : 0 < B.graph.defect) :
    ∃ (C : FiniteOrientedRibbon) (marksC : Fin s → C.Flag),
      MarkedFlagSuppressionReduction B marks C marksC ∧
      (∀ v : C.graph.Vertex, C.graph.degree v = 2 →
        ∃ j : Fin s, (Quotient.mk C.map.vertexSetoid (marksC j) : C.map.Vertex) = v) := by
  classical
  by_cases hmarked : ∀ v : B.graph.Vertex, B.graph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk B.map.vertexSetoid (marks j) : B.map.Vertex) = v
  · exact ⟨B, marks, .refl B marks, hmarked⟩
  · have hex : ∃ v : B.graph.Vertex, B.graph.degree v = 2 ∧
        ∀ j : Fin s, (Quotient.mk B.map.vertexSetoid (marks j) : B.map.Vertex) ≠ v := by
      by_contra hn
      apply hmarked
      intro v hv
      by_contra hnone
      apply hn
      exact ⟨v, hv, fun j hj => hnone ⟨j, hj⟩⟩
    obtain ⟨v, hv, hunmarked⟩ := hex
    have hhigh := B.graph.exists_degree_ge_three_of_minDegree_two_of_defect_pos hmin hpos
    obtain ⟨D, hD, E, hE, _hiso, hconnD, hdef, _hface, _hsystem⟩ :=
      B.map.exists_degreeTwo_flagSuppression v hv hconn hhigh
    have hcenter : ∀ f, D.center f ↔
        (Quotient.mk B.map.vertexSetoid f : B.map.Vertex) = E.center := by
      intro f
      rw [hE]
      exact hD f
    have halive : ∀ j, ¬ D.center (marks j) := by
      intro j hj
      exact hunmarked j ((hD _).mp hj)
    have hminD : ∀ w : (B.suppress D).graph.Vertex,
        2 ≤ (B.suppress D).graph.degree w := by
      intro w
      change 2 ≤ D.map.toMultigraph.degree w
      rw [D.map_degree E hcenter]
      exact hmin _
    have hposD : 0 < (B.suppress D).graph.defect := by
      change 0 < D.map.toMultigraph.defect
      rw [hdef]
      exact hpos
    obtain ⟨C, marksC, red, hmarkedC⟩ := exists_markPreserving_suppression
      (B.suppress D) (fun j => ⟨marks j, halive j⟩) hconnD hminD hposD
    exact ⟨C, marksC, .step D E hcenter halive red, hmarkedC⟩
termination_by Fintype.card B.Flag
decreasing_by
  obtain ⟨f, hf⟩ := Quotient.exists_rep v
  have hremoved : D.center f := (hD f).mpr hf
  exact Fintype.card_subtype_lt (not_not.mpr hremoved)

/-- The partially suppressed actual map retains minimum degree two,
connectivity, every actual face, defect, and the exact marked corners. -/
theorem exists_markPreserving_suppression_with_faces {s : ℕ}
    (B : FiniteOrientedRibbon) (marks : Fin s → B.Flag)
    (hconn : B.graph.Connected)
    (hmin : ∀ v : B.graph.Vertex, 2 ≤ B.graph.degree v)
    (hpos : 0 < B.graph.defect)
    (hflags : B.map.system.IsConnected) :
    ∃ (C : FiniteOrientedRibbon) (marksC : Fin s → C.Flag),
      MarkedFlagSuppressionReduction B marks C marksC ∧
      C.graph.Connected ∧ C.map.system.IsConnected ∧
      (∀ v : C.graph.Vertex, 2 ≤ C.graph.degree v) ∧
      (∀ v : C.graph.Vertex, C.graph.degree v = 2 →
        ∃ j : Fin s, (Quotient.mk C.map.vertexSetoid (marksC j) : C.map.Vertex) = v) ∧
      C.graph.defect = B.graph.defect ∧
      Nonempty (B.map.Face ≃ C.map.Face) := by
  obtain ⟨C, marksC, red, hmarked⟩ :=
    B.exists_markPreserving_suppression marks hconn hmin hpos
  exact ⟨C, marksC, red, red.forget.connected_result hconn,
    red.forget.system_connected_result hflags, red.forget.minDegree_two_result hmin,
    hmarked, red.forget.defect_eq, red.forget.face_equiv⟩

/-- The retained model admits further ordinary suppression to the old
minimum-degree-three model, with all actual face quotients preserved. -/
theorem exists_further_fullSuppression (C : FiniteOrientedRibbon)
    (hconn : C.graph.Connected)
    (hmin : ∀ v : C.graph.Vertex, 2 ≤ C.graph.degree v)
    (hpos : 0 < C.graph.defect) :
    ∃ R : FiniteOrientedRibbon, FlagSuppressionReduction C R ∧
      R.graph.Connected ∧ (∀ v : R.graph.Vertex, 3 ≤ R.graph.degree v) :=
  C.exists_suppression_to_minDegree_three hconn hmin hpos

end FiniteOrientedRibbon
end
end GinibreProducts.Ribbon
