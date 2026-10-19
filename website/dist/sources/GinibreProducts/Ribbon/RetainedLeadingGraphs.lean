import GinibreProducts.Ribbon.ActualMarkedVertexRange
import Mathlib.Data.Fintype.EquivFin

/-! The leading edge count detects distinct marked bivalent vertices. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

namespace MarkedVertexDegreeData

theorem bivalentCount_eq_marks_iff {Vertex : Type*} [Fintype Vertex]
    (D : MarkedVertexDegreeData Vertex) {s : ℕ} (marks : Fin s → Vertex)
    (hmark : ∀ v, D.degree v = 2 → ∃ j, marks j = v) :
    D.bivalentCount = s ↔
      (∀ j, D.degree (marks j) = 2) ∧ Function.Injective marks := by
  classical
  let B := {v : Vertex // D.degree v = 2}
  have hcard : Fintype.card B = D.bivalentCount := by
    simp [B, bivalentCount, Fintype.card_subtype]
  constructor
  · intro hb
    let f : B → Fin s := fun v => Classical.choose (hmark v.val v.property)
    have hf : ∀ v : B, marks (f v) = v.val := fun v =>
      Classical.choose_spec (hmark v.val v.property)
    have hinj : Function.Injective f := by
      intro v w he
      apply Subtype.ext
      exact (hf v).symm.trans ((congrArg marks he).trans (hf w))
    have hsurj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, by rw [hcard, hb, Fintype.card_fin]⟩).2
    constructor
    · intro j
      obtain ⟨v, hv⟩ := hsurj j
      rw [← hv, hf v]
      exact v.property
    · intro i j hij
      obtain ⟨v, hv⟩ := hsurj i
      obtain ⟨w, hw⟩ := hsurj j
      have hval : v.val = w.val := by rw [← hf v, ← hf w, hv, hw, hij]
      have hvw : v = w := Subtype.ext hval
      rw [← hv, ← hw, hvw]
  · rintro ⟨htwo, hinj⟩
    let g : Fin s → B := fun j => ⟨marks j, htwo j⟩
    have hg : Function.Bijective g := by
      constructor
      · intro i j he
        exact hinj (congrArg Subtype.val he)
      · intro v
        obtain ⟨j, hj⟩ := hmark v.val v.property
        exact ⟨j, Subtype.ext hj⟩
    have hc := Fintype.card_congr (Equiv.ofBijective g hg)
    rw [Fintype.card_fin, hcard] at hc
    exact hc.symm

end MarkedVertexDegreeData

namespace ActualMapClass.RetainedMarkedMap

variable {E s V h : ℕ} (A : RetainedMarkedMap E s V)

/-- Saturating the edge bound forces one distinct bivalent vertex for
each face mark and degree three at every other vertex, and conversely. -/
theorem edge_eq_leading_iff (hdefect : V + h = E) :
    E = 3 * h + s ↔
      (∀ j, A.map.toMultigraph.degree (A.markVertex j) = 2) ∧
        Function.Injective A.markVertex ∧
        (∀ v, 3 ≤ A.map.toMultigraph.degree v → A.map.toMultigraph.degree v = 3) := by
  have hsupport := A.degreeData.bivalentCount_eq_marks_iff A.markVertex A.degreeTwoMarked
  change A.bivalentCount = s ↔
    (∀ j, A.map.toMultigraph.degree (A.markVertex j) = 2) ∧
      Function.Injective A.markVertex at hsupport
  have hb := A.bivalentCount_le_marks
  constructor
  · intro hlead
    have hbs : A.bivalentCount = s := by
      have hbound := A.edge_le_three_defect_add_bivalent
      omega
    have hm := hsupport.mp hbs
    exact ⟨hm.1, hm.2, (A.trivalent_higher_iff hdefect).mpr (by omega)⟩
  · rintro ⟨htwo, hinj, hthree⟩
    have hbs := hsupport.mpr ⟨htwo, hinj⟩
    have hcount := (A.trivalent_higher_iff hdefect).mp hthree
    omega

theorem vertex_eq_leading_of_edge_eq (hdefect : V + h = E)
    (hlead : E = 3 * h + s) : V = 2 * h + s := by
  omega

end ActualMapClass.RetainedMarkedMap
end GinibreProducts.Ribbon
