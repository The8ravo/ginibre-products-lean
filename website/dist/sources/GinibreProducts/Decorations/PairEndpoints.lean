import GinibreProducts.Ribbon.VertexPresentation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# The two actual incidences of every paired edge

Choosing a representative of each partner orbit gives two coordinates for
that orbit: the representative and its partner.  The partner has no fixed
points, so these coordinates are distinct and enumerate all original darts.
This remains true for a loop, whose incidences may have the same vertex but
are distinct darts.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.VertexPresentation.Data

noncomputable section

variable {Dart : Type*} (P : VertexPresentation.Data Dart)

/-- The actual partner-orbit containing a dart. -/
def pairOfDart (d : Dart) : P.Pair := Quotient.mk P.pairSetoid d

/-- A representative chosen from the actual partner-orbit quotient. -/
def pairRep (e : P.Pair) : Dart := Quotient.out e

@[simp] theorem pairOfDart_pairRep (e : P.Pair) :
    P.pairOfDart (P.pairRep e) = e := Quotient.out_eq e

@[simp] theorem pairOfDart_partner (d : Dart) :
    P.pairOfDart (P.partner d) = P.pairOfDart d := by
  apply Quotient.sound
  exact Or.inr (P.partner_involutive d)

/-- The Boolean distinguishes the two actual darts of an edge. -/
def pairEndpoint (e : P.Pair) (b : Bool) : Dart :=
  if b then P.partner (P.pairRep e) else P.pairRep e

@[simp] theorem pairEndpoint_false (e : P.Pair) :
    P.pairEndpoint e false = P.pairRep e := rfl

@[simp] theorem pairEndpoint_true (e : P.Pair) :
    P.pairEndpoint e true = P.partner (P.pairRep e) := rfl

@[simp] theorem pairOfDart_pairEndpoint (e : P.Pair) (b : Bool) :
    P.pairOfDart (P.pairEndpoint e b) = e := by
  cases b <;> simp

/-- Passing to the partner exchanges the endpoint coordinate. -/
@[simp] theorem partner_pairEndpoint (e : P.Pair) (b : Bool) :
    P.partner (P.pairEndpoint e b) = P.pairEndpoint e (!b) := by
  cases b <;> first | rfl | exact P.partner_involutive _

theorem pairEndpoint_false_ne_true (e : P.Pair) :
    P.pairEndpoint e false ≠ P.pairEndpoint e true := by
  exact fun h => P.partner_free (P.pairRep e) h.symm

/-- Different endpoint coordinates cannot represent one original dart. -/
theorem pairEndpoint_injective :
    Function.Injective (fun z : P.Pair × Bool => P.pairEndpoint z.1 z.2) := by
  rintro ⟨e, a⟩ ⟨f, b⟩ h
  have hef : e = f := by
    simpa only [pairOfDart_pairEndpoint] using congrArg P.pairOfDart h
  subst f
  cases a <;> cases b <;> try rfl
  · exact (P.pairEndpoint_false_ne_true e h).elim
  · exact (P.pairEndpoint_false_ne_true e h.symm).elim

/-- Every dart equals the representative or its partner, as follows from
the defining relation of its quotient class. -/
theorem pairEndpoint_surjective :
    Function.Surjective (fun z : P.Pair × Bool => P.pairEndpoint z.1 z.2) := by
  intro d
  rcases Quotient.exact (P.pairOfDart_pairRep (P.pairOfDart d)) with h | h
  · exact ⟨(P.pairOfDart d, false), h⟩
  · exact ⟨(P.pairOfDart d, true), h⟩

/-- The edge and its Boolean endpoint enumerate the original darts,
without an orientation or a chosen-representative hypothesis. -/
def pairEndpointEquiv : P.Pair × Bool ≃ Dart :=
  Equiv.ofBijective (fun z => P.pairEndpoint z.1 z.2)
    ⟨P.pairEndpoint_injective, P.pairEndpoint_surjective⟩

@[simp] theorem pairEndpointEquiv_apply (e : P.Pair) (b : Bool) :
    P.pairEndpointEquiv (e, b) = P.pairEndpoint e b := rfl

@[simp] theorem pairEndpointEquiv_symm_fst (d : Dart) :
    (P.pairEndpointEquiv.symm d).1 = P.pairOfDart d := by
  have h := congrArg P.pairOfDart (P.pairEndpointEquiv.apply_symm_apply d)
  change P.pairOfDart (P.pairEndpoint _ _) = _ at h
  simpa only [pairOfDart_pairEndpoint] using h

theorem card_dart_eq_two_mul_pair [Fintype Dart] [Fintype P.Pair] :
    Fintype.card Dart = 2 * Fintype.card P.Pair := by
  rw [← Fintype.card_congr P.pairEndpointEquiv]
  simp [Nat.mul_comm]

/-- A product over actual dart incidences is exactly the product of the
two endpoint factors over actual partner-orbit edges. -/
@[to_additive]
theorem prod_darts_eq_prod_pair_endpoints {M : Type*} [CommMonoid M]
    [Fintype Dart] [Fintype P.Pair] (f : Dart → M) :
    (∏ d : Dart, f d) =
      ∏ e : P.Pair, f (P.pairEndpoint e false) * f (P.pairEndpoint e true) := by
  rw [← P.pairEndpointEquiv.prod_comp f, Fintype.prod_prod_type]
  simp only [pairEndpointEquiv_apply, Fintype.prod_bool, mul_comm]

end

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
    · simp)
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
  simpa using (P.dartVertex_rotation (P.rotation.symm d)).symm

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
