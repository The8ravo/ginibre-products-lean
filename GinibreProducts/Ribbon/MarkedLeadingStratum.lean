import GinibreProducts.Ribbon.RetainedLeadingGraphs
import GinibreProducts.Ribbon.MarkedVertexClassInvariants

/-!
The leading stratum of actual retained marked maps and their isomorphism
classes.  At defect `h`, the actual edge bound is `E ≤ 3h + s`.  Equality
means that there are exactly `s` bivalent vertices and every other vertex
is trivalent.  The indexed face marks then give a bijection from the actual
faces to the bivalent vertices, preserving their marked corner supports.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.ActualMapClass

namespace RetainedMarkedMap

variable {E s V h : ℕ} (A : RetainedMarkedMap E s V)

/-- Trivalence at every actual vertex whose degree is at least three. -/
def HigherTrivalent : Prop :=
  ∀ v, 3 ≤ A.map.toMultigraph.degree v → A.map.toMultigraph.degree v = 3

theorem marks_bivalent_and_distinct_of_bivalentCount_eq_marks
    (hb : A.bivalentCount = s) :
    (∀ j, A.map.toMultigraph.degree (A.markVertex j) = 2) ∧
      Function.Injective A.markVertex := by
  exact (A.degreeData.bivalentCount_eq_marks_iff A.markVertex A.degreeTwoMarked).mp hb

/-- Every face mark supports a different actual bivalent vertex. -/
noncomputable def markBivalentEquiv (hb : A.bivalentCount = s) :
    Fin s ≃ {v : A.map.toMultigraph.Vertex // A.map.toMultigraph.degree v = 2} := by
  classical
  let hm := A.marks_bivalent_and_distinct_of_bivalentCount_eq_marks hb
  refine Equiv.ofBijective (fun j => ⟨A.markVertex j, hm.1 j⟩) ⟨?_, ?_⟩
  · intro i j hij
    exact hm.2 (congrArg Subtype.val hij)
  · intro v
    obtain ⟨j, hj⟩ := A.degreeTwoMarked v.val v.property
    exact ⟨j, Subtype.ext hj⟩

@[simp] theorem markBivalentEquiv_val (hb : A.bivalentCount = s) (j : Fin s) :
    (A.markBivalentEquiv hb j).val = A.markVertex j := rfl

/-- The bijection uses the indexed mark of each actual face. -/
noncomputable def faceBivalentEquiv (hb : A.bivalentCount = s) :
    A.map.Face ≃ {v : A.map.toMultigraph.Vertex // A.map.toMultigraph.degree v = 2} :=
  A.markedFaceEquiv.symm.trans (A.markBivalentEquiv hb)

@[simp] theorem faceBivalentEquiv_mark (hb : A.bivalentCount = s) (j : Fin s) :
    (A.faceBivalentEquiv hb
      (Quotient.mk A.map.faceSetoid (A.marks j))).val = A.markVertex j := by
  change (A.markBivalentEquiv hb
    (A.markedFaceEquiv.symm (A.markedFaceEquiv j))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem higher_vertex_unmarked_of_bivalentCount_eq_marks
    (hb : A.bivalentCount = s) (v : A.map.toMultigraph.Vertex)
    (hv : 3 ≤ A.map.toMultigraph.degree v) : ∀ j, A.markVertex j ≠ v := by
  intro j hj
  have hm := (A.marks_bivalent_and_distinct_of_bivalentCount_eq_marks hb).1 j
  rw [hj] at hm
  omega

/-- The leading equality stated by actual vertex counts and degrees. -/
theorem edge_eq_leading_iff_bivalentCount (hdefect : V + h = E) :
    E = 3 * h + s ↔ A.bivalentCount = s ∧ A.HigherTrivalent := by
  have hsupport := A.degreeData.bivalentCount_eq_marks_iff A.markVertex A.degreeTwoMarked
  change A.bivalentCount = s ↔
    (∀ j, A.map.toMultigraph.degree (A.markVertex j) = 2) ∧
      Function.Injective A.markVertex at hsupport
  rw [A.edge_eq_leading_iff hdefect]
  constructor
  · rintro ⟨htwo, hinj, hthree⟩
    exact ⟨hsupport.mpr ⟨htwo, hinj⟩, hthree⟩
  · rintro ⟨hb, hthree⟩
    have hm := hsupport.mp hb
    exact ⟨hm.1, hm.2, hthree⟩

omit A in
theorem higherTrivalent_iff_of_flagIso {A B : RetainedMarkedMap E s V}
    (e : FlagIso A.map B.map) : A.HigherTrivalent ↔ B.HigherTrivalent := by
  have hmap : ∀ {C D : RetainedMarkedMap E s V} (f : FlagIso C.map D.map),
      C.HigherTrivalent → D.HigherTrivalent := by
    intro C D f hC w hw
    have hw' : 3 ≤ C.map.toMultigraph.degree (f.vertexEquiv.symm w) := by
      rw [f.degree_eq]
      simpa only [Equiv.apply_symm_apply] using hw
    have hv := hC (f.vertexEquiv.symm w) hw'
    rw [f.degree_eq] at hv
    simpa only [Equiv.apply_symm_apply] using hv
  exact ⟨hmap e, hmap e.symm⟩

end RetainedMarkedMap

/-- An intrinsic degree predicate, lifted using actual flag isomorphisms. -/
def retainedClassHigherTrivalent {E s V : ℕ} : RetainedClasses E s V → Prop :=
  Quotient.lift RetainedMarkedMap.HigherTrivalent (by
    intro A B h
    obtain ⟨e, _⟩ := h
    exact propext (RetainedMarkedMap.higherTrivalent_iff_of_flagIso e))

@[simp] theorem retainedClassHigherTrivalent_mk {E s V : ℕ}
    (A : RetainedMarkedMap E s V) :
    retainedClassHigherTrivalent (Quotient.mk (retainedIsomorphismSetoid E s V) A) ↔
      A.HigherTrivalent := Iff.rfl

/-- The refined edge bound holds on the actual isomorphism-class carrier. -/
theorem retainedClass_edge_le_leading {E s V h : ℕ} (q : RetainedClasses E s V)
    (hdefect : V + h = E) : E ≤ 3 * h + s := by
  have he := retainedClass_edge_le_three_defect_add_bivalent q
  have hb := retainedClassBivalentCount_le_marks q
  omega

/-- The actual leading classes have all `s` marked bivalent vertices and
trivalence at every other actual vertex. -/
theorem retainedClass_edge_eq_leading_iff {E s V h : ℕ}
    (q : RetainedClasses E s V) (hdefect : V + h = E) :
    E = 3 * h + s ↔
      retainedClassBivalentCount q = s ∧ retainedClassHigherTrivalent q := by
  refine Quotient.inductionOn q ?_
  intro A
  exact A.edge_eq_leading_iff_bivalentCount hdefect

/-- The predicate in the quotient criterion means literal trivalence in
each representative's actual incidence graph. -/
theorem retainedClassHigherTrivalent_iff_forall_representatives {E s V : ℕ}
    (q : RetainedClasses E s V) :
    retainedClassHigherTrivalent q ↔
      ∀ A : RetainedMarkedMap E s V,
        Quotient.mk (retainedIsomorphismSetoid E s V) A = q →
          ∀ v, 3 ≤ A.map.toMultigraph.degree v → A.map.toMultigraph.degree v = 3 := by
  constructor
  · intro hq A hA
    rw [← hA] at hq
    exact hq
  · refine Quotient.inductionOn q ?_
    intro A hA
    exact hA A rfl

end GinibreProducts.Ribbon.ActualMapClass
