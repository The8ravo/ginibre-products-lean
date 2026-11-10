import GinibreProducts.Decorations.EndpointGraphCriticalMass
import GinibreProducts.Ribbon.EndpointColorChoices
import GinibreProducts.Ribbon.RetainedTracePresentation
import GinibreProducts.Ribbon.RetainedLeadingGraphs

/-! The critical color sum over valid edge states on a retained diagram. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section

open Ribbon.EdgeSubdivisionColors
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The edge state Boolean is increasing when true, whereas the decreasing
and increasing rows of the critical matrix are numbered zero and one. -/
def outwardSignIndex : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

variable {Dart : Type} [Fintype Dart] (P : Ribbon.VertexPresentation.Data Dart)
  [Fintype P.RotationOrbit]

local instance assignmentDartsFintype (v : P.RotationOrbit) : Fintype (P.DartsAt v) := by
  classical exact Subtype.fintype _

private theorem criticalWeight_zero_of_forbidden {K : ℕ}
    (mark : (v : P.RotationOrbit) → Option (P.DartsAt v))
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool)
    (h : ¬ ∀ a, edgeSignAllowed (colors (P.dartVertex a)) (sign a)) :
    retainedEndpointCriticalWeight P K mark colors (fun a => outwardSignIndex (sign a)) = 0 := by
  classical
  obtain ⟨a, ha⟩ := not_forall.mp h
  have ha' : endpointCriticalMass K (colors (P.dartVertex a)).val
      (outwardSignIndex (sign a)) = 0 := by
    have hlt := (colors (P.dartVertex a)).isLt
    cases hs : sign a with
    | false =>
      have hbad : ¬ 0 < (colors (P.dartVertex a)).val := by
        simpa [edgeSignAllowed, hs] using ha
      have hcolor : (colors (P.dartVertex a)).val = 0 := by
        omega
      rw [hcolor]
      change endpointCriticalMass K 0 0 = 0
      exact endpointCriticalMass_forbidden_decreasing K
    | true =>
      have hbad : ¬ (colors (P.dartVertex a)).val < K := by
        simpa [edgeSignAllowed, hs] using ha
      have hcolor : (colors (P.dartVertex a)).val = K := by
        omega
      rw [hcolor]
      change endpointCriticalMass K K 1 = 0
      exact endpointCriticalMass_forbidden_increasing K
  rw [retainedEndpointCriticalWeight_eq_darts,
    Finset.prod_eq_zero (Finset.mem_univ a) ha', zero_mul, zero_mul]

/-- The leading mass can be summed over exactly the endpoint assignments of
the reconstruction theorem. Signs unavailable at a boundary color have
zero mass in the matrix formulation. -/
theorem retained_endpoint_assignment_color_sum {K : ℕ} (hK : 0 < K)
    (mark : (v : P.RotationOrbit) → Option (P.DartsAt v))
    (hcard : ∀ v, Fintype.card (P.DartsAt v) = if (mark v).isSome then 2 else 3) :
    (∑ A : EndpointAssignment P K,
      retainedEndpointCriticalWeight P K mark A.colors
        (fun a => outwardSignIndex (A.state a).2)) =
      (((K : ℝ) + 1) ^ 2 / 2) ^ Fintype.card P.RotationOrbit := by
  classical
  rw [← retained_endpoint_color_sum P hK mark hcard]
  calc
    _ = ∑ A : (Σ colors : P.RotationOrbit → Fin (K + 1),
          ∀ a : Dart, {b : Bool // edgeSignAllowed (colors (P.dartVertex a)) b}),
          retainedEndpointCriticalWeight P K mark A.1
            (fun a => outwardSignIndex (A.2 a).val) := by
      apply Fintype.sum_equiv (EndpointAssignment.equivColorsSigns P K)
      intro A
      simp only [EndpointAssignment.equivColorsSigns_colors,
        EndpointAssignment.equivColorsSigns_sign]
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr
      · ext colors
        simp only [Finset.mem_univ]
      intro colors _
      rw [sum_allowed_edgeSigns_eq (fun a => colors (P.dartVertex a))
        (fun sign => retainedEndpointCriticalWeight P K mark colors
          (fun a => outwardSignIndex (sign a)))
        (criticalWeight_zero_of_forbidden P mark colors)]
      exact Fintype.sum_equiv (Equiv.piCongrRight fun _ : Dart => outwardSignIndex) _ _
        (fun _ => rfl)

/-- Place the labeled marks in their vertex fibers. The product formula uses
injectivity of their supporting vertices. -/
def endpointMarkAt {Label : Type*} (marks : Label → Dart) (v : P.RotationOrbit) :
    Option (P.DartsAt v) := by
  classical
  exact if h : ∃ j, P.dartVertex (marks j) = v then
    some ⟨marks (Classical.choose h), Classical.choose_spec h⟩ else none

open Ribbon.CornerFactors

/-- The marked local factors multiply once per original label. -/
theorem retainedEndpointCriticalWeight_eq_indexed_marks {Label : Type*} [Fintype Label]
    (K : ℕ) (marks : Label → Dart)
    (hinj : Function.Injective (fun j => P.dartVertex (marks j)))
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Fin 2) :
    retainedEndpointCriticalWeight P K (endpointMarkAt P marks) colors sign =
      (∏ a, endpointCriticalMass K (colors (P.dartVertex a)).val (sign a)) *
      (∏ a, sideFactor K (rho K) (tau K)
        (signedCorner (colors (P.dartVertex a)).val (sign a) (sign (P.rotation a)))) *
      ∏ j, (exposed K (signedCorner (colors (P.dartVertex (marks j))).val
        (sign (marks j)) (sign (P.rotation (marks j)))) : ℝ) := by
  classical
  let slot (a : Dart) : ℝ := exposed K
    (signedCorner (colors (P.dartVertex a)).val (sign a) (sign (P.rotation a)))
  rw [retainedEndpointCriticalWeight_eq_darts]
  apply congrArg (fun x : ℝ =>
    ((∏ a, endpointCriticalMass K (colors (P.dartVertex a)).val (sign a)) *
      (∏ a, sideFactor K (rho K) (tau K)
        (signedCorner (colors (P.dartVertex a)).val (sign a) (sign (P.rotation a))))) * x)
  change _ = ∏ j, slot (marks j)
  rw [← Fintype.prod_fiberwise (fun j => P.dartVertex (marks j))]
  apply Finset.prod_congr rfl
  intro v _
  by_cases hv : ∃ j, P.dartVertex (marks j) = v
  · let j : {j : Label // P.dartVertex (marks j) = v} :=
      ⟨Classical.choose hv, Classical.choose_spec hv⟩
    have hsingle (b : {j : Label // P.dartVertex (marks j) = v}) : b = j :=
      Subtype.ext (hinj (b.property.trans j.property.symm))
    have hp : (∏ b : {j : Label // P.dartVertex (marks j) = v}, slot (marks b.val)) =
        slot (marks j.val) := by
      apply Finset.prod_eq_single j
      · intro b _ h
        exact False.elim (h (hsingle b))
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [hp]
    simp only [endpointMarkAt, dif_pos hv, slot, j.property]
    rfl
  · letI : IsEmpty {j : Label // P.dartVertex (marks j) = v} := ⟨fun j => hv ⟨j, j.property⟩⟩
    simp only [endpointMarkAt, dif_neg hv, Finset.univ_eq_empty, Finset.prod_empty]

/-- A typical diagram's endpoint mass with the marks indexed by face. -/
theorem retained_endpoint_assignment_indexed_color_sum {K : ℕ} {Label : Type*} [Fintype Label]
    (hK : 0 < K) (marks : Label → Dart)
    (hinj : Function.Injective (fun j => P.dartVertex (marks j)))
    (hcard : ∀ v, Fintype.card (P.DartsAt v) =
      if ∃ j, P.dartVertex (marks j) = v then 2 else 3) :
    (∑ A : EndpointAssignment P K,
      let c := fun a => (A.colors (P.dartVertex a)).val
      let sign := fun a => outwardSignIndex (A.state a).2
      (∏ a, endpointCriticalMass K (c a) (sign a)) *
      (∏ a, sideFactor K (rho K) (tau K)
        (signedCorner (c a) (sign a) (sign (P.rotation a)))) *
      ∏ j, (exposed K (signedCorner (c (marks j))
        (sign (marks j)) (sign (P.rotation (marks j)))) : ℝ)) =
      (((K : ℝ) + 1) ^ 2 / 2) ^ Fintype.card P.RotationOrbit := by
  classical
  have hd (v : P.RotationOrbit) : Fintype.card (P.DartsAt v) =
      if (endpointMarkAt P marks v).isSome then 2 else 3 := by
    by_cases h : ∃ j, P.dartVertex (marks j) = v <;> simpa [endpointMarkAt, h] using hcard v
  rw [← retained_endpoint_assignment_color_sum P hK (endpointMarkAt P marks) hd]
  apply Finset.sum_congr rfl
  intro A _
  exact (retainedEndpointCriticalWeight_eq_indexed_marks P K marks hinj A.colors
    (fun a => outwardSignIndex (A.state a).2)).symm

omit [Fintype Dart] [Fintype P.RotationOrbit] in
/-- The flag corner has the same weight in the boundary and rotation orders. -/
theorem signedCorner_eq_flagCorner {K : ℕ} (A : EndpointAssignment P K)
    (f : P.Flag) :
    signedCorner (A.colors (P.dartVertex (P.cornerDart f))).val
      (outwardSignIndex (A.state (P.cornerDart f)).2)
      (outwardSignIndex (A.state (P.rotation (P.cornerDart f))).2) =
      fromOutward (A.colors (P.dartVertex f.1)).val
        (!(A.state (P.flagMap.r1 f).1).2) (!(A.state f.1).2) := by
  have hsign (c : ℕ) (i j : Bool) :
      signedCorner c (outwardSignIndex i) (outwardSignIndex j) = fromOutward c (!i) (!j) := by
    cases i <;> cases j <;> rfl
  have hsymm (c : ℕ) (i j : Bool) : fromOutward c i j = fromOutward c j i := by
    cases i <;> cases j <;> rfl
  rcases f with ⟨a, b⟩
  cases b
  · simp [Ribbon.VertexPresentation.Data.flagMap, hsign]
  · simpa [Ribbon.VertexPresentation.Data.flagMap, hsign] using
      hsymm (A.colors (P.dartVertex a)).val (!(A.state a).2) (!(A.state (P.rotation a)).2)

open Ribbon.ActualMapClass Ribbon.RetainedTracePacket

/-- The dart whose cyclic successor forms the original labeled corner. -/
def retainedMarkedEndpointDart {s h : ℕ} (q : RetainedMapIndex s h) (j : Fin s) :=
  (presentation q).cornerDart (markedPresentationMarks q j)

private theorem retainedMarkedEndpointDart_support {s h : ℕ}
    (q : RetainedMapIndex s h) (j : Fin s) :
    (presentation q).dartVertex (retainedMarkedEndpointDart q j) =
      (presentation q).vertexEquiv
        ((presentationChart q).vertexEquiv ((representative q).markVertex j)) := by
  have hm : (presentationChart q).vertexEquiv ((representative q).markVertex j) =
      Quotient.mk (presentation q).flagMap.vertexSetoid (markedPresentationMarks q j) :=
    (presentationChart q).vertexEquiv_mk _
  rw [hm]
  rcases hf : markedPresentationMarks q j with ⟨a, b⟩
  cases b
  · simp only [retainedMarkedEndpointDart, hf,
      Ribbon.VertexPresentation.Data.cornerDart_false,
      Ribbon.VertexPresentation.Data.vertexEquiv_mk]
    exact (presentation q).dartVertex_rotation_symm a
  · simp [retainedMarkedEndpointDart, hf, Ribbon.VertexPresentation.Data.dartVertex]

/-- Typicality gives precisely the supports and degrees for the cyclic
endpoint color sum. The labeled marks are retained throughout. -/
theorem retainedMarkedEndpointDart_typical {s h : ℕ} (q : RetainedMapIndex s h)
    (htyp : q.1.val = 3 * h + s) :
    let P := presentation q
    letI : Fintype (representative q).map.Halfedge := (representative q).map.toMultigraph.dartFintype
    Function.Injective (fun j => P.dartVertex (retainedMarkedEndpointDart q j)) ∧
      ∀ v : P.RotationOrbit, Fintype.card (P.DartsAt v) =
        if ∃ j, P.dartVertex (retainedMarkedEndpointDart q j) = v then 2 else 3 := by
  let Q := presentation q
  letI : Fintype (representative q).map.Halfedge := (representative q).map.toMultigraph.dartFintype
  let e := (presentationChart q).vertexEquiv.trans Q.vertexEquiv
  have hr := (Finset.mem_Icc.mp q.1.property).1
  have hdefect : q.1.val - h + h = q.1.val := by omega
  obtain ⟨htwo, hinj, hthree⟩ := ((representative q).edge_eq_leading_iff hdefect).mp htyp
  have hmark (j : Fin s) : Q.dartVertex (retainedMarkedEndpointDart q j) =
      e ((representative q).markVertex j) := retainedMarkedEndpointDart_support q j
  have hdeg (v : (representative q).map.Vertex) :
      Fintype.card (Q.DartsAt (e v)) = (representative q).map.toMultigraph.degree v := by
    rw [Q.card_dartsAt_eq_degree]
    change Q.flagMap.toMultigraph.degree
      (Q.vertexEquiv.symm (Q.vertexEquiv ((presentationChart q).vertexEquiv v))) = _
    rw [Equiv.symm_apply_apply, ← (presentationChart q).degree_eq v]
  constructor
  · intro i j hij
    apply hinj
    apply e.injective
    simpa only [← hmark] using hij
  · intro v
    obtain ⟨v, rfl⟩ := e.surjective v
    rw [hdeg]
    by_cases hm : ∃ j, Q.dartVertex (retainedMarkedEndpointDart q j) = e v
    · obtain ⟨j, hj⟩ := hm
      have hv : (representative q).markVertex j = v := e.injective ((hmark j).symm.trans hj)
      rw [if_pos ⟨j, hj⟩, ← hv]
      exact htwo j
    · have hv (j : Fin s) : (representative q).markVertex j ≠ v := by
        intro h
        exact hm ⟨j, (hmark j).trans (congrArg e h)⟩
      rw [if_neg hm]
      exact hthree v ((representative q).unmarked_minDegree_three v hv)

/-- Sum the actual edge endpoint factors, all oriented retained corners, and
the slot counts at the labeled marks. The edge factor uses any coefficient
normalization with the stated endpoint critical value. -/
theorem retained_endpoint_critical_factors_sum {K s h : ℕ} (hK : 0 < K)
    (q : RetainedMapIndex s h) (htyp : q.1.val = 3 * h + s)
    (sideRows : (presentation q).Pair × Bool ≃ (markedPresentationOrientation q).StartFlag)
    (mass : EdgeState K → ℝ)
    (hMass : ∀ a, mass a = endpointCriticalMass K a.sourceColor.val (outwardSignIndex a.2)) :
    let P := presentation q
    letI : Fintype (representative q).map.Halfedge := (representative q).map.toMultigraph.dartFintype
    letI : Fintype P.RotationOrbit := Fintype.ofFinite _
    letI : Fintype P.Pair := Fintype.ofFinite _
    (∑ A : EndpointAssignment P K,
      let C := fun (f : P.Flag) => fromOutward (A.colors (P.dartVertex f.1)).val
        (!(A.state (P.flagMap.r1 f).1).2) (!(A.state f.1).2)
      (∏ e : P.Pair, mass (A.state (P.pairEndpoint e false)) *
        mass (A.state (P.pairEndpoint e true))) *
      (∏ p : P.Pair × Bool, sideFactor K (rho K) (tau K) (C (sideRows p).val)) *
      ∏ j, (exposed K (C (markedPresentationMarks q j)) : ℝ)) =
      (((K : ℝ) + 1) ^ 2 / 2) ^ (2 * h + s) := by
  classical
  let Q := presentation q
  letI : Fintype (representative q).map.Halfedge := (representative q).map.toMultigraph.dartFintype
  letI : Fintype Q.RotationOrbit := Fintype.ofFinite _
  letI : Fintype Q.Pair := Fintype.ofFinite _
  obtain ⟨hmarks, hcard⟩ := retainedMarkedEndpointDart_typical q htyp
  have hV : Fintype.card Q.RotationOrbit = 2 * h + s := by
    rw [← Nat.card_eq_fintype_card, presentation_rotation_natCard, htyp]
    omega
  have hbase := retained_endpoint_assignment_indexed_color_sum Q hK
    (retainedMarkedEndpointDart q) hmarks (by
      intro v
      by_cases hv : ∃ j, (presentation q).dartVertex (retainedMarkedEndpointDart q j) = v
      · simpa only [Q, if_pos hv] using hcard v
      · simpa only [Q, if_neg hv] using hcard v)
  rw [← hV, ← hbase]
  apply Finset.sum_congr rfl
  intro A _
  let C := fun (f : Q.Flag) => fromOutward (A.colors (Q.dartVertex f.1)).val
    (!(A.state (Q.flagMap.r1 f).1).2) (!(A.state f.1).2)
  let c := fun a => (A.colors (Q.dartVertex a)).val
  let sign := fun a => outwardSignIndex (A.state a).2
  have hendpoint : (∏ e : Q.Pair, mass (A.state (Q.pairEndpoint e false)) *
        mass (A.state (Q.pairEndpoint e true))) =
      ∏ a, endpointCriticalMass K (c a) (sign a) := by
    calc
      _ = ∏ p : Q.Pair × Bool, mass (A.state (Q.pairEndpoint p.1 p.2)) := by
        rw [Fintype.prod_prod_type]
        apply Finset.prod_congr rfl
        intro e _
        rw [Fintype.prod_bool, mul_comm]
      _ = _ := by
        apply Fintype.prod_equiv Q.pairEndpointEquiv
        intro p
        change mass (A.state (Q.pairEndpoint p.1 p.2)) =
          endpointCriticalMass K (c (Q.pairEndpoint p.1 p.2)) (sign (Q.pairEndpoint p.1 p.2))
        simp only [hMass, A.source_eq, c, sign, Q]
  have hcorner : (∏ p : Q.Pair × Bool, sideFactor K (rho K) (tau K) (C (sideRows p).val)) =
      ∏ a, sideFactor K (rho K) (tau K) (signedCorner (c a) (sign a) (sign (Q.rotation a))) := by
    let e := sideRows.trans
      ((markedPresentationOrientation q).cornerStartEquiv.symm.trans Q.cornerEquiv)
    apply Fintype.prod_equiv e
    intro p
    change sideFactor K (rho K) (tau K) (C (sideRows p).val) =
      sideFactor K (rho K) (tau K) (signedCorner (c (Q.cornerDart (sideRows p).val))
        (sign (Q.cornerDart (sideRows p).val)) (sign (Q.rotation (Q.cornerDart (sideRows p).val))))
    exact congrArg (sideFactor K (rho K) (tau K))
      (signedCorner_eq_flagCorner Q A (sideRows p).val).symm
  have hslots : (∏ j, (exposed K (C (markedPresentationMarks q j)) : ℝ)) =
      ∏ j, (exposed K (signedCorner (c (retainedMarkedEndpointDart q j))
        (sign (retainedMarkedEndpointDart q j))
        (sign (Q.rotation (retainedMarkedEndpointDart q j)))) : ℝ) := by
    apply Finset.prod_congr rfl
    intro j _
    exact congrArg (fun b : Corner => (exposed K b : ℝ))
      (signedCorner_eq_flagCorner Q A (markedPresentationMarks q j)).symm
  change _ * _ * _ = _
  rw [hendpoint, hcorner, hslots]

end
end GinibreProducts.Decorations
