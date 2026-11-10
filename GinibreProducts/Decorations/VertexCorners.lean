import GinibreProducts.Ribbon.VertexPresentation

/-! Actual retained-corner occurrences and cyclic incidence fibers of a
signed vertex presentation. Both darts of every loop remain distinct. -/

set_option autoImplicit false
namespace GinibreProducts.Ribbon.VertexPresentation.Data
noncomputable section

variable {Dart : Type*} (P : VertexPresentation.Data Dart)

/-- A retained corner is the pair `(d,true), (rotation d,false)`. -/
def cornerDart (f : P.Flag) : Dart :=
  if f.2 then f.1 else P.rotation.symm f.1

@[simp] theorem cornerDart_true (d : Dart) : P.cornerDart (d, true) = d := rfl
@[simp] theorem cornerDart_false (d : Dart) :
    P.cornerDart (d, false) = P.rotation.symm d := rfl

@[simp] theorem cornerDart_cornerMove (f : P.Flag) :
    P.cornerDart (P.cornerMove f) = P.cornerDart f := by
  rcases f with ⟨d, b⟩
  cases b <;> simp [cornerDart]

/-- The actual retained-corner occurrences, without collapsing visits to
one vertex, are in bijection with the darts in their cyclic vertex order. -/
def cornerEquiv : (P.flagMap).Corner ≃ Dart where
  toFun := Quotient.lift P.cornerDart (by
    intro f g h
    change f = g ∨ P.cornerMove f = g at h
    rcases h with rfl | rfl
    · rfl
    · exact (P.cornerDart_cornerMove f).symm)
  invFun d := Quotient.mk (P.flagMap).cornerSetoid (d, true)
  left_inv c := by
    refine Quotient.inductionOn c ?_
    rintro ⟨d, b⟩
    cases b
    · apply Quotient.sound
      exact Or.inr (by simp [flagMap])
    · rfl
  right_inv d := rfl

@[simp] theorem cornerEquiv_true (d : Dart) :
    P.cornerEquiv (Quotient.mk (P.flagMap).cornerSetoid (d, true)) = d := rfl

@[simp] theorem cornerEquiv_false (d : Dart) :
    P.cornerEquiv (Quotient.mk (P.flagMap).cornerSetoid (d, false)) =
      P.rotation.symm d := rfl

/-- The vertex class of a dart is an actual rotation orbit. -/
def dartVertex (d : Dart) : P.RotationOrbit := Quotient.mk P.rotationSetoid d

@[simp] theorem dartVertex_rotation (d : Dart) :
    P.dartVertex (P.rotation d) = P.dartVertex d := by
  symm
  apply Quotient.sound
  exact Relation.EqvGen.rel d (P.rotation d) rfl

@[simp] theorem dartVertex_rotation_symm (d : Dart) :
    P.dartVertex (P.rotation.symm d) = P.dartVertex d := by
  have h := P.dartVertex_rotation (P.rotation.symm d)
  simpa using h.symm

/-- Actual incidences at one retained vertex, including both ports of a loop. -/
abbrev DartsAt (v : P.RotationOrbit) := {d : Dart // P.dartVertex d = v}

/-- The inherited cyclic vertex permutation on its actual incidence fiber. -/
def vertexRotation (v : P.RotationOrbit) : Equiv.Perm (P.DartsAt v) :=
  P.rotation.subtypeEquiv fun d => by rw [P.dartVertex_rotation]

@[simp] theorem vertexRotation_val (v : P.RotationOrbit) (d : P.DartsAt v) :
    (P.vertexRotation v d).val = P.rotation d := rfl

end

noncomputable section
attribute [local instance] Classical.propDecidable

variable {Dart : Type} [Fintype Dart] (P : VertexPresentation.Data Dart)

/-- The half-edge equivalence restricts to the darts at each actual vertex. -/
theorem card_dartsAt_eq_degree (v : P.RotationOrbit) :
    Fintype.card (P.DartsAt v) =
      (P.flagMap).toMultigraph.degree (P.vertexEquiv.symm v) := by
  classical
  let e : {h : (P.flagMap).toMultigraph.Dart //
      (P.flagMap).toMultigraph.vertex h = P.vertexEquiv.symm v} ≃ P.DartsAt v :=
    P.halfedgeEquiv.subtypeEquiv fun h => by
      change (P.flagMap).halfedgeVertex h = P.vertexEquiv.symm v ↔
        Quotient.mk P.rotationSetoid (P.halfedgeEquiv h) = v
      rw [← P.vertexEquiv_halfedgeVertex, Equiv.apply_eq_iff_eq_symm_apply]
  rw [← Fintype.card_congr e, Fintype.card_subtype]
  rfl

end
end GinibreProducts.Ribbon.VertexPresentation.Data

