import GinibreProducts.Ribbon.PruningTransport
import GinibreProducts.Ribbon.FlagSuppressionGraph

/-!
Finite suppression by actual three-involution ribbon splices.  Each step
retains its local flag data and its matching incidence splice.  The face
quotient equivalences compose along the reduction.  Face directions are
retained without assuming an orientation of the surface, a canonical order
of suppression, or a reconstruction theorem.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

namespace FlagMap.LocalSuppressionData

variable {α : Type} {M : FlagMap α} (D : M.LocalSuppressionData)

/-- The face equivalence is induced by literal inclusion on every surviving flag. -/
@[simp] theorem faceEquiv_mk_alive (f : D.Alive) :
    D.faceEquiv (Quotient.mk M.faceSetoid f.val) =
      Quotient.mk D.map.faceSetoid f := by
  change Quotient.mk D.map.faceSetoid (D.retract f.val) = _
  rw [D.retract_alive]

/-- Prescribed face directions restrict to surviving flags.  A spliced
side crosses three old face moves, so it still reverses endpoint roles. -/
noncomputable def suppressedOrientation (O : FaceOrientation M) :
    FaceOrientation D.map where
  endpoint f := O.endpoint f.val
  along f := by
    classical
    change O.endpoint (D.raw0 f.val) = !(O.endpoint f.val)
    by_cases hc : D.center (M.r0 f.val)
    · rw [D.raw0_of_center f.val hc]
      simp only [O.along, O.corner, Bool.not_not]
    · rw [D.raw0_of_not_center f.val hc]
      exact O.along f.val
  corner f := by
    change O.endpoint (M.r1 f.val) = !(O.endpoint f.val)
    exact O.corner f.val

/-- The oriented occurrences after suppression are literal surviving
oriented occurrences of the old face circuits. -/
noncomputable def startFlagEmbedding (O : FaceOrientation M) :
    (D.suppressedOrientation O).StartFlag ↪ O.StartFlag where
  toFun f := ⟨f.val.val, f.property⟩
  inj' := by
    intro f g h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : O.StartFlag => x.val) h

/-- A boundary step through the removed vertex skips exactly its old
oriented occurrence. This identifies the actual circuit order. -/
theorem boundaryStep_embedding_of_center (O : FaceOrientation M)
    (f : (D.suppressedOrientation O).StartFlag)
    (hc : D.center (M.r0 f.val.val)) :
    D.startFlagEmbedding O ((D.suppressedOrientation O).boundaryStep f) =
      O.boundaryStep (O.boundaryStep (D.startFlagEmbedding O f)) := by
  apply Subtype.ext
  change M.r1 (D.raw0 f.val.val) =
    M.r1 (M.r0 (M.r1 (M.r0 f.val.val)))
  rw [D.raw0_of_center _ hc]

/-- A boundary step outside the removed vertex is retained literally. -/
theorem boundaryStep_embedding_of_not_center (O : FaceOrientation M)
    (f : (D.suppressedOrientation O).StartFlag)
    (hc : ¬ D.center (M.r0 f.val.val)) :
    D.startFlagEmbedding O ((D.suppressedOrientation O).boundaryStep f) =
      O.boundaryStep (D.startFlagEmbedding O f) := by
  apply Subtype.ext
  change M.r1 (D.raw0 f.val.val) = M.r1 (M.r0 f.val.val)
  rw [D.raw0_of_not_center _ hc]

end FlagMap.LocalSuppressionData

namespace FiniteOrientedRibbon

variable (B : FiniteOrientedRibbon)

/-- The result of the actual local flag splice.  The surviving flags retain
both their endpoint roles and the full three-involution map. -/
noncomputable def suppress (D : B.map.LocalSuppressionData) : FiniteOrientedRibbon where
  Flag := D.Alive
  flagFintype := D.aliveFintype
  map := D.map
  orientation := D.suppressedOrientation B.orientation

end FiniteOrientedRibbon
/-- A finite sequence of actual flag splices.  The incidence witness records
that the removed orbit is one degree-two vertex; it is not used to replace
the flag map by an abstract graph. -/
inductive FlagSuppressionReduction : FiniteOrientedRibbon → FiniteOrientedRibbon → Prop
  | refl (B : FiniteOrientedRibbon) : FlagSuppressionReduction B B
  | step {B C : FiniteOrientedRibbon}
      (D : B.map.LocalSuppressionData)
      (E : FiniteMultigraph.SuppressionData B.graph)
      (hcenter : ∀ f, D.center f ↔
        (Quotient.mk B.map.vertexSetoid f : B.map.Vertex) = E.center)
      (tail : FlagSuppressionReduction (B.suppress D) C) :
      FlagSuppressionReduction B C

namespace FlagSuppressionReduction

variable {A B C : FiniteOrientedRibbon}

theorem trans (first : FlagSuppressionReduction A B)
    (last : FlagSuppressionReduction B C) : FlagSuppressionReduction A C := by
  induction first with
  | refl A => exact last
  | step D E hcenter tail ih => exact .step D E hcenter (ih last)

/-- The edge-minus-vertex defect is preserved by the actual flag reduction. -/
theorem defect_eq (red : FlagSuppressionReduction B C) :
    C.graph.defect = B.graph.defect := by
  induction red with
  | refl B => rfl
  | step D E hcenter tail ih => exact ih.trans (D.map_defect E hcenter)

/-- The reduction preserves connectivity of the incidence graph. -/
theorem connected_result (red : FlagSuppressionReduction B C)
    (hconn : B.graph.Connected) : C.graph.Connected := by
  induction red with
  | refl B => exact hconn
  | step D E hcenter tail ih => exact ih (D.map_connected E hcenter hconn)

/-- Connectivity under all three flag moves is preserved as well. -/
theorem system_connected_result (red : FlagSuppressionReduction B C)
    (hconn : B.map.system.IsConnected) : C.map.system.IsConnected := by
  induction red with
  | refl B => exact hconn
  | step D E hcenter tail ih => exact ih (D.map_system_connected hconn)

/-- Surviving vertices retain their degrees, so minimum degree two persists. -/
theorem minDegree_two_result (red : FlagSuppressionReduction B C)
    (hmin : ∀ v : B.graph.Vertex, 2 ≤ B.graph.degree v) :
    ∀ v : C.graph.Vertex, 2 ≤ C.graph.degree v := by
  induction red with
  | refl B => exact hmin
  | step D E hcenter tail ih =>
      apply ih
      intro w
      change 2 ≤ D.map.toMultigraph.degree w
      rw [D.map_degree E hcenter]
      exact hmin _

/-- Surviving flags are actual original flags.  Their corner and strip
moves and their prescribed endpoint roles are retained. -/
theorem survivingFlag_embedding (red : FlagSuppressionReduction B C) :
    ∃ inclusion : C.Flag ↪ B.Flag,
      (∀ f, C.orientation.endpoint f = B.orientation.endpoint (inclusion f)) ∧
      (∀ f, inclusion (C.map.r1 f) = B.map.r1 (inclusion f)) ∧
      (∀ f, inclusion (C.map.r2 f) = B.map.r2 (inclusion f)) := by
  induction red with
  | refl B =>
      exact ⟨Function.Embedding.refl _, (fun _ => rfl),
        (fun _ => rfl), (fun _ => rfl)⟩
  | step D E hcenter tail ih =>
      obtain ⟨inclusion, horientation, hcorner, hstrip⟩ := ih
      refine ⟨⟨fun f => (inclusion f).val,
        fun f g h => inclusion.injective (Subtype.ext h)⟩, ?_, ?_, ?_⟩
      · intro f
        exact horientation f
      · intro f
        exact congrArg Subtype.val (hcorner f)
      · intro f
        exact congrArg Subtype.val (hstrip f)

/-- This is an equivalence of the actual face quotients, not only equality
of their cardinalities.  It is kept in `Nonempty` because reduction is a
proposition rather than chosen suppression data. -/
theorem face_equiv (red : FlagSuppressionReduction B C) :
    Nonempty (B.map.Face ≃ C.map.Face) := by
  induction red with
  | refl B => exact ⟨Equiv.refl _⟩
  | step D E hcenter tail ih =>
      rcases ih with ⟨e⟩
      exact ⟨D.faceEquiv.trans e⟩

/-- The surviving inclusion and the face equivalence are a single compatible
witness, preserving each actual surviving face occurrence. -/
theorem survivingFlag_embedding_with_faces (red : FlagSuppressionReduction B C) :
    ∃ inclusion : C.Flag ↪ B.Flag, ∃ faces : B.map.Face ≃ C.map.Face,
      (∀ f, C.orientation.endpoint f = B.orientation.endpoint (inclusion f)) ∧
      (∀ f, inclusion (C.map.r1 f) = B.map.r1 (inclusion f)) ∧
      (∀ f, inclusion (C.map.r2 f) = B.map.r2 (inclusion f)) ∧
      (∀ f, faces (Quotient.mk B.map.faceSetoid (inclusion f)) =
        Quotient.mk C.map.faceSetoid f) := by
  induction red with
  | refl B =>
      exact ⟨Function.Embedding.refl _, Equiv.refl _,
        (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), (fun _ => rfl)⟩
  | step D E hcenter tail ih =>
      obtain ⟨inclusion, faces, horientation, hcorner, hstrip, hface⟩ := ih
      refine ⟨⟨fun f => (inclusion f).val,
        fun f g h => inclusion.injective (Subtype.ext h)⟩,
        D.faceEquiv.trans faces, ?_, ?_, ?_, ?_⟩
      · intro f
        exact horientation f
      · intro f
        exact congrArg Subtype.val (hcorner f)
      · intro f
        exact congrArg Subtype.val (hstrip f)
      · intro f
        change faces (D.faceEquiv (Quotient.mk _ (inclusion f).val)) = _
        rw [D.faceEquiv_mk_alive]
        exact hface f

theorem card_face_eq (red : FlagSuppressionReduction B C) :
    Nat.card C.map.Face = Nat.card B.map.Face := by
  obtain ⟨e⟩ := red.face_equiv
  exact (Nat.card_congr e).symm

/-- One edge and one vertex disappear at each step. -/
theorem edgeVertex_balance (red : FlagSuppressionReduction B C) :
    C.graph.edgeCount + Fintype.card B.graph.Vertex =
      B.graph.edgeCount + Fintype.card C.graph.Vertex := by
  have h := red.defect_eq
  change (C.graph.edgeCount : ℤ) - (Fintype.card C.graph.Vertex : ℤ) =
    (B.graph.edgeCount : ℤ) - (Fintype.card B.graph.Vertex : ℤ) at h
  omega

end FlagSuppressionReduction

namespace FiniteOrientedRibbon

/-- Repeated actual degree-two flag splices terminate at minimum degree
three in the connected positive-defect sector. -/
theorem exists_suppression_to_minDegree_three (B : FiniteOrientedRibbon)
    (hconn : B.graph.Connected)
    (hmin : ∀ v : B.graph.Vertex, 2 ≤ B.graph.degree v)
    (hpos : 0 < B.graph.defect) :
    ∃ C : FiniteOrientedRibbon, FlagSuppressionReduction B C ∧
      C.graph.Connected ∧ (∀ v : C.graph.Vertex, 3 ≤ C.graph.degree v) := by
  classical
  by_cases hthree : ∀ v : B.graph.Vertex, 3 ≤ B.graph.degree v
  · exact ⟨B, .refl B, hconn, hthree⟩
  · have hexact : ∃ v : B.graph.Vertex, B.graph.degree v = 2 := by
      by_contra hn
      apply hthree
      intro v
      have hne : B.graph.degree v ≠ 2 := fun hv => hn ⟨v, hv⟩
      have hv := hmin v
      omega
    obtain ⟨v, hv⟩ := hexact
    have hhigh := B.graph.exists_degree_ge_three_of_minDegree_two_of_defect_pos hmin hpos
    obtain ⟨D, hD, E, hE, _hiso, hconnD, hdef, _hface, _hsystem⟩ :=
      B.map.exists_degreeTwo_flagSuppression v hv hconn hhigh
    have hcenter : ∀ f, D.center f ↔
        (Quotient.mk B.map.vertexSetoid f : B.map.Vertex) = E.center := by
      intro f
      rw [hE]
      exact hD f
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
    obtain ⟨C, red, hconnC, hminC⟩ := exists_suppression_to_minDegree_three
      (B.suppress D) hconnD hminD hposD
    exact ⟨C, .step D E hcenter red, hconnC, hminC⟩
termination_by Fintype.card B.graph.Vertex
decreasing_by
  have hvcard := D.map_card_vertex_add_one E hcenter
  change Fintype.card D.map.toMultigraph.Vertex < Fintype.card B.map.toMultigraph.Vertex
  omega

/-- The final actual map retains its faces, defect, and full flag
connectivity, and its incidence counts satisfy the reduced-core bounds. -/
theorem exists_suppression_to_minDegree_three_with_faces (B : FiniteOrientedRibbon)
    (hconn : B.graph.Connected)
    (hmin : ∀ v : B.graph.Vertex, 2 ≤ B.graph.degree v)
    (hpos : 0 < B.graph.defect)
    (hflags : B.map.system.IsConnected) :
    ∃ C : FiniteOrientedRibbon, FlagSuppressionReduction B C ∧
      C.graph.Connected ∧ C.map.system.IsConnected ∧
      (∀ v : C.graph.Vertex, 3 ≤ C.graph.degree v) ∧
      C.graph.defect = B.graph.defect ∧
      Nonempty (B.map.Face ≃ C.map.Face) ∧
      (Fintype.card C.graph.Vertex : ℤ) ≤ 2 * B.graph.defect ∧
      (C.graph.edgeCount : ℤ) ≤ 3 * B.graph.defect := by
  obtain ⟨C, red, hconnC, hminC⟩ :=
    B.exists_suppression_to_minDegree_three hconn hmin hpos
  have hdef := red.defect_eq
  let data := C.graph.reducedDegreeData hminC
  have hdata : data.defect = B.graph.defect := hdef
  have hv := data.vertex_le_two_defect
  have he := data.edge_le_three_defect
  rw [hdata] at hv he
  exact ⟨C, red, hconnC, red.system_connected_result hflags, hminC,
    hdef, red.face_equiv, hv, he⟩

/-- The equivalent edge-count hypothesis is convenient at the incidence
core produced by pruning. -/
theorem exists_suppression_of_edgeCount_gt_vertexCard (B : FiniteOrientedRibbon)
    (hconn : B.graph.Connected)
    (hmin : ∀ v : B.graph.Vertex, 2 ≤ B.graph.degree v)
    (hmore : Fintype.card B.graph.Vertex < B.graph.edgeCount)
    (hflags : B.map.system.IsConnected) :
    ∃ C : FiniteOrientedRibbon, FlagSuppressionReduction B C ∧
      C.graph.Connected ∧ C.map.system.IsConnected ∧
      (∀ v : C.graph.Vertex, 3 ≤ C.graph.degree v) ∧
      C.graph.defect = B.graph.defect ∧
      Nonempty (B.map.Face ≃ C.map.Face) ∧
      (Fintype.card C.graph.Vertex : ℤ) ≤ 2 * B.graph.defect ∧
      (C.graph.edgeCount : ℤ) ≤ 3 * B.graph.defect := by
  have hpos : 0 < B.graph.defect := by
    unfold FiniteMultigraph.defect
    omega
  exact B.exists_suppression_to_minDegree_three_with_faces hconn hmin hpos hflags

end FiniteOrientedRibbon
end GinibreProducts.Ribbon
