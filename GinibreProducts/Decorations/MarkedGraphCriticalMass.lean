import GinibreProducts.Decorations.BivalentLocalCoordinates
import GinibreProducts.Decorations.VertexFactorization
import GinibreProducts.Ribbon.VertexRotationDegree

/-!
# Critical mass of leading retained marked graphs

The decoration carrier consists of the actual vertex colors and the actual
end chains at every dart of a signed ribbon presentation. A marked corner
is a specified dart in its actual cyclic vertex-incidence fibre. Loops keep
both incidences. The mass factorization is proved by the existing explicit
global-to-vertex decoration equivalence, not supplied as an assumption.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section
attribute [local instance] Classical.propDecidable
open Ribbon.CornerFactors

variable {Dart : Type*} (P : Ribbon.VertexPresentation.Data Dart)
    [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.flagMap.Corner]

/-- Each leading marked vertex has one prescribed actual corner; other
vertices have no mark. The corner is retained as its cyclic dart position. -/
abbrev VertexCornerMarks := (v : P.RotationOrbit) → Option (P.DartsAt v)

def retainedVertexMarkMultiplier {K : ℕ} (markAt : VertexCornerMarks P)
    (δ : RetainedDecoration P K) (v : P.RotationOrbit) : ℝ :=
  match markAt v with
  | none => 1
  | some a => (exposed K (retainedCorner (δ.1 v).val
      (retainedDecorationSign P δ a.val)
      (retainedDecorationSign P δ (P.rotation a.val))) : ℝ)

/-- The actual retained-graph weight multiplied by one local tree-slot
factor at each prescribed marked corner. -/
def markedRetainedGraphWeight {K : ℕ} (markAt : VertexCornerMarks P)
    (δ : RetainedDecoration P K) : ℝ :=
  retainedGraphWeight P δ * ∏ v, retainedVertexMarkMultiplier P markAt δ v

def markedRetainedGraphMass (K : ℕ) (markAt : VertexCornerMarks P) : ℝ :=
  ∑ δ : RetainedDecoration P K, markedRetainedGraphWeight P markAt δ

/-- The multiplier belongs to this actual corner orbit, not merely to its
supporting vertex. -/
def retainedMarkedCornerSlotMultiplier {K : ℕ} (δ : RetainedDecoration P K)
    (q : P.flagMap.Corner) : ℝ :=
  let d := P.cornerEquiv q
  (exposed K (retainedCorner (δ.1 (P.dartVertex d)).val
    (retainedDecorationSign P δ d)
    (retainedDecorationSign P δ (P.rotation d))) : ℝ)

/-- Prescribed labelled corners induce optional corner positions at their
actual supporting vertices. Injectivity is needed only for the product
identity below, where each leading marked vertex carries one mark. -/
def vertexCornerMarksOfIndexedCorners {J : Type*} (marks : J → P.flagMap.Corner) :
    VertexCornerMarks P := fun v =>
  if h : ∃ j, P.dartVertex (P.cornerEquiv (marks j)) = v then
    some ⟨P.cornerEquiv (marks (Classical.choose h)), Classical.choose_spec h⟩
  else none

/-- The vertex-local multiplier product is exactly the product over the
original labelled marked corners when their supporting vertices differ. -/
theorem markedRetainedGraphWeight_eq_indexedCorners {J : Type*} [Fintype J]
    (marks : J → P.flagMap.Corner)
    (hinj : Function.Injective (fun j => P.dartVertex (P.cornerEquiv (marks j))))
    {K : ℕ} (δ : RetainedDecoration P K) :
    markedRetainedGraphWeight P (vertexCornerMarksOfIndexedCorners P marks) δ =
      retainedGraphWeight P δ * ∏ j, retainedMarkedCornerSlotMultiplier P δ (marks j) := by
  apply congrArg (fun x : ℝ => retainedGraphWeight P δ * x)
  calc
    (∏ v, retainedVertexMarkMultiplier P (vertexCornerMarksOfIndexedCorners P marks) δ v) =
        ∏ v, ∏ j : {j : J // P.dartVertex (P.cornerEquiv (marks j)) = v},
          retainedMarkedCornerSlotMultiplier P δ (marks j.val) := by
      apply Finset.prod_congr rfl
      intro v _
      by_cases h : ∃ j, P.dartVertex (P.cornerEquiv (marks j)) = v
      · let b : {j : J // P.dartVertex (P.cornerEquiv (marks j)) = v} :=
          ⟨Classical.choose h, Classical.choose_spec h⟩
        have hunique (j : {j : J // P.dartVertex (P.cornerEquiv (marks j)) = v}) : j = b :=
          Subtype.ext (hinj (j.property.trans b.property.symm))
        have hprod : (∏ j : {j : J // P.dartVertex (P.cornerEquiv (marks j)) = v},
            retainedMarkedCornerSlotMultiplier P δ (marks j.val)) =
              retainedMarkedCornerSlotMultiplier P δ (marks b.val) := by
          apply Finset.prod_eq_single b
          · intro j _ hj
            exact False.elim (hj (hunique j))
          · intro hb
            exact False.elim (hb (Finset.mem_univ b))
        rw [hprod]
        simp only [retainedVertexMarkMultiplier, vertexCornerMarksOfIndexedCorners,
          dif_pos h, retainedMarkedCornerSlotMultiplier]
        change (exposed K (retainedCorner (δ.1 v).val _ _) : ℝ) =
          (exposed K (retainedCorner (δ.1 (P.dartVertex (P.cornerEquiv (marks b.val)))).val _ _) : ℝ)
        rw [b.property]
      · haveI : IsEmpty {j : J // P.dartVertex (P.cornerEquiv (marks j)) = v} :=
          ⟨fun j => h ⟨j.val, j.property⟩⟩
        simp only [retainedVertexMarkMultiplier, vertexCornerMarksOfIndexedCorners,
          dif_neg h, Finset.univ_eq_empty, Finset.prod_empty]
    _ = _ := Fintype.prod_fiberwise
      (fun j => P.dartVertex (P.cornerEquiv (marks j)))
      (fun j => retainedMarkedCornerSlotMultiplier P δ (marks j))

def markedVertexDecorationWeight (K : ℕ) (markAt : VertexCornerMarks P)
    (v : P.RotationOrbit) (δ : LocalDecoration K (P.DartsAt v)) : ℝ :=
  match markAt v with
  | none => localDecorationWeight K (P.vertexRotation v) δ
  | some a => pointedLocalDecorationWeight K (P.vertexRotation v) a δ

theorem markedRetainedGraphWeight_eq_prod_vertex {K : ℕ}
    (markAt : VertexCornerMarks P) (δ : RetainedDecoration P K) :
    markedRetainedGraphWeight P markAt δ =
      ∏ v, markedVertexDecorationWeight P K markAt v (retainedVertexEquiv P K δ v) := by
  rw [markedRetainedGraphWeight, retainedGraphWeight_eq_prod_vertex,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  cases hmark : markAt v with
  | none => simp only [retainedVertexMarkMultiplier, markedVertexDecorationWeight, hmark,
      mul_one]
  | some a =>
      simp only [retainedVertexMarkMultiplier, markedVertexDecorationWeight, hmark,
        pointedLocalDecorationWeight]
      rw [retainedVertexEquiv_sign P δ v a,
        retainedVertexEquiv_sign P δ v (P.vertexRotation v a)]
      rfl

/-- Summing independent genuine colors and end records factors over the
actual vertex fibres, including the local marked-corner multiplier. -/
theorem markedRetainedGraphMass_eq_prod_vertex (K : ℕ)
    (markAt : VertexCornerMarks P) :
    markedRetainedGraphMass P K markAt =
      ∏ v, ∑ δ : LocalDecoration K (P.DartsAt v),
        markedVertexDecorationWeight P K markAt v δ := by
  let W : VertexDecoration P K → ℝ := fun η =>
    ∏ v, markedVertexDecorationWeight P K markAt v (η v)
  calc
    markedRetainedGraphMass P K markAt =
        ∑ δ : RetainedDecoration P K, W (retainedVertexEquiv P K δ) := by
      unfold markedRetainedGraphMass
      apply Finset.sum_congr rfl
      intro δ _
      exact markedRetainedGraphWeight_eq_prod_vertex P markAt δ
    _ = ∑ η : VertexDecoration P K, W η := (retainedVertexEquiv P K).sum_comp W
    _ = _ := by
      exact (Fintype.prod_sum (fun (v : P.RotationOrbit)
        (δ : LocalDecoration K (P.DartsAt v)) =>
          markedVertexDecorationWeight P K markAt v δ)).symm

private theorem finite_sum_congr_instances {A : Type*} (I J : Fintype A)
    (f g : A → ℝ) (h : ∀ a, f a = g a) :
    @Finset.sum A ℝ _ (@Finset.univ A I) f =
      @Finset.sum A ℝ _ (@Finset.univ A J) g := by
  apply Finset.sum_congr
  · ext a
    simp only [Finset.mem_univ]
  · intro a _
    exact h a

/- A graph with one marked corner at each bivalent vertex and no marked
corner at any trivalent vertex has the same universal mass at every
actual vertex. The assumptions concern its real cyclic incidence fibres. -/
set_option maxHeartbeats 1200000 in
private theorem markedRetainedGraphMass_leading_of_rotations {K : ℕ} (hK : 0 < K)
    (markAt : VertexCornerMarks P)
    (hcard : ∀ v, Fintype.card (P.DartsAt v) = if (markAt v).isSome then 2 else 3)
    (hfix : ∀ v (a : P.DartsAt v), P.vertexRotation v a ≠ a)
    (htwo : ∀ v, markAt v = none → ∀ a : P.DartsAt v,
      P.vertexRotation v (P.vertexRotation v a) ≠ a) :
    markedRetainedGraphMass P K markAt =
      (((K : ℝ) + 1) ^ 2 / 2) ^ Fintype.card P.RotationOrbit := by
  rw [markedRetainedGraphMass_eq_prod_vertex]
  calc
    (∏ v, ∑ δ : LocalDecoration K (P.DartsAt v),
      markedVertexDecorationWeight P K markAt v δ) =
        ∏ _v : P.RotationOrbit, ((K : ℝ) + 1) ^ 2 / 2 := by
      apply Finset.prod_congr rfl
      intro v _
      cases hmark : markAt v with
      | none =>
          have h := localDecorationMass_trivalent hK
            (by simpa [hmark] using hcard v) (P.vertexRotation v) (hfix v) (htwo v hmark)
          unfold localDecorationMass at h
          refine Eq.trans ?_ h
          apply finite_sum_congr_instances
          intro δ
          simp only [markedVertexDecorationWeight, hmark]
      | some a =>
          have h := pointedLocalDecorationMass_bivalent hK
            (by simpa [hmark] using hcard v) (P.vertexRotation v) (hfix v) a
          refine Eq.trans ?_ h
          apply finite_sum_congr_instances
          intro δ
          simp only [markedVertexDecorationWeight, hmark]
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ]

/-- The literal decoration mass of a leading retained marked graph. The
only graph hypothesis counts its actual incidences: two at each marked
vertex and three at every unmarked vertex. Cyclic-order restrictions are
derived from the actual vertex orbits. -/
theorem markedRetainedGraphMass_leading {K : ℕ} (hK : 0 < K)
    (markAt : VertexCornerMarks P)
    (hcard : ∀ v, Fintype.card (P.DartsAt v) = if (markAt v).isSome then 2 else 3) :
    markedRetainedGraphMass P K markAt =
      (((K : ℝ) + 1) ^ 2 / 2) ^ Fintype.card P.RotationOrbit := by
  apply markedRetainedGraphMass_leading_of_rotations P hK markAt hcard
  · intro v a
    apply P.vertexRotation_ne_of_card_two_or_three v ?_ a
    rw [hcard v]
    split_ifs <;> decide
  · intro v hm a
    apply P.vertexRotation_sq_ne_of_card_three v _ a
    simpa [hm] using hcard v

end
end GinibreProducts.Decorations
