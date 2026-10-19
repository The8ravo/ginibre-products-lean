import GinibreProducts.Decorations.VertexDegrees

/-!
Pointwise rotation facts for the actual cyclic incidence fiber at a vertex.
The fiber is one generated rotation orbit.  A two-step return therefore
allows at most two incidences; a fixed point allows only one incidence.
These statements apply separately to the degree-two and degree-three
vertices of a retained marked graph.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.VertexPresentation.Data
noncomputable section
attribute [local instance] Classical.propDecidable

variable {Dart : Type*} [Fintype Dart] (P : VertexPresentation.Data Dart)

omit [Fintype Dart] in
private theorem rotation_orbit_subset_pair (d e : Dart)
    (htwo : P.rotation (P.rotation d) = d)
    (h : P.rotationSetoid d e) : e = d ∨ e = P.rotation d := by
  have hstep (a b : Dart) (hab : P.rotation a = b) :
      (a = d ∨ a = P.rotation d) ↔ (b = d ∨ b = P.rotation d) := by
    constructor
    · rintro (rfl | ha)
      · exact Or.inr hab.symm
      · subst a
        exact Or.inl (hab.symm.trans htwo)
    · rintro (hb | hb)
      · right
        apply P.rotation.injective
        calc
          P.rotation a = b := hab
          _ = d := hb
          _ = P.rotation (P.rotation d) := htwo.symm
      · left
        apply P.rotation.injective
        exact hab.trans hb
  have hclass : ∀ a b : Dart,
      Relation.EqvGen (fun x y => P.rotation x = y) a b →
        ((a = d ∨ a = P.rotation d) ↔ (b = d ∨ b = P.rotation d)) := by
    intro a b hab
    induction hab with
    | rel a b hab => exact hstep a b hab
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  change Relation.EqvGen (fun x y => P.rotation x = y) d e at h
  exact (hclass d e h).mp (Or.inl rfl)

private theorem vertexRotation_univ_subset_pair (v : P.RotationOrbit)
    (d : P.DartsAt v) (htwo : P.vertexRotation v (P.vertexRotation v d) = d) :
    (Finset.univ : Finset (P.DartsAt v)) ⊆ {d, P.vertexRotation v d} := by
  intro e _
  have horbit : P.rotationSetoid d.val e.val :=
    Quotient.exact (d.property.trans e.property.symm)
  have hreturn : P.rotation (P.rotation d.val) = d.val :=
    congrArg Subtype.val htwo
  rcases P.rotation_orbit_subset_pair d.val e.val hreturn horbit with he | he
  · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext he))
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext he)))

/-- A cyclic incidence fiber with at least two actual incidences has no
rotation fixed point.  In particular, this covers degrees two and three. -/
theorem vertexRotation_ne_of_card_two_or_three (v : P.RotationOrbit)
    (hcard : 2 ≤ Fintype.card (P.DartsAt v)) (d : P.DartsAt v) :
    P.vertexRotation v d ≠ d := by
  intro hfixed
  have htwo : P.vertexRotation v (P.vertexRotation v d) = d := by
    rw [hfixed, hfixed]
  have hsub := P.vertexRotation_univ_subset_pair v d htwo
  have hle := Finset.card_le_card hsub
  rw [hfixed] at hle
  simp only [Finset.card_univ, Finset.insert_eq_of_mem (Finset.mem_singleton_self d),
    Finset.card_singleton] at hle
  omega

/-- A cyclic incidence fiber of degree three cannot return after two
rotation steps.  Both incidences of a loop remain separate in the fiber. -/
theorem vertexRotation_sq_ne_of_card_three (v : P.RotationOrbit)
    (hcard : Fintype.card (P.DartsAt v) = 3) (d : P.DartsAt v) :
    P.vertexRotation v (P.vertexRotation v d) ≠ d := by
  intro htwo
  have hsub := P.vertexRotation_univ_subset_pair v d htwo
  have hle := Finset.card_le_card hsub
  have hpair : ({d, P.vertexRotation v d} : Finset (P.DartsAt v)).card ≤ 2 := by
    exact Finset.card_le_two
  rw [Finset.card_univ, hcard] at hle
  omega

end
end GinibreProducts.Ribbon.VertexPresentation.Data
