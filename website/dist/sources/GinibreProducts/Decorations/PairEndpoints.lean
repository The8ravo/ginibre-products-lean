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
  cases b with
  | false => rfl
  | true => exact P.partner_involutive (P.pairRep e)

theorem pairEndpoint_false_ne_true (e : P.Pair) :
    P.pairEndpoint e false ≠ P.pairEndpoint e true := by
  intro h
  exact P.partner_free (P.pairRep e) h.symm

/-- Different endpoint coordinates cannot represent one original dart. -/
theorem pairEndpoint_injective :
    Function.Injective (fun z : P.Pair × Bool => P.pairEndpoint z.1 z.2) := by
  rintro ⟨e, a⟩ ⟨f, b⟩ h
  have hef : e = f := by
    simpa only [pairOfDart_pairEndpoint] using congrArg P.pairOfDart h
  subst f
  cases a <;> cases b
  · rfl
  · exact False.elim (P.pairEndpoint_false_ne_true e h)
  · exact False.elim (P.pairEndpoint_false_ne_true e h.symm)
  · rfl

/-- Every dart equals the representative or its partner, as follows from
the defining relation of its quotient class. -/
theorem pairEndpoint_surjective :
    Function.Surjective (fun z : P.Pair × Bool => P.pairEndpoint z.1 z.2) := by
  intro d
  have hrel : P.pairSetoid (P.pairRep (P.pairOfDart d)) d :=
    Quotient.exact (P.pairOfDart_pairRep (P.pairOfDart d))
  change P.pairRep (P.pairOfDart d) = d ∨
    P.partner (P.pairRep (P.pairOfDart d)) = d at hrel
  rcases hrel with h | h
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
  calc
    _ = P.pairOfDart
        (P.pairEndpoint (P.pairEndpointEquiv.symm d).1
          (P.pairEndpointEquiv.symm d).2) :=
      (P.pairOfDart_pairEndpoint _ _).symm
    _ = P.pairOfDart d :=
      congrArg P.pairOfDart (P.pairEndpointEquiv.apply_symm_apply d)

theorem card_dart_eq_two_mul_pair [Fintype Dart] [Fintype P.Pair] :
    Fintype.card Dart = 2 * Fintype.card P.Pair := by
  calc
    _ = Fintype.card (P.Pair × Bool) :=
      (Fintype.card_congr P.pairEndpointEquiv).symm
    _ = _ := by simp [Nat.mul_comm]

/-- A product over actual dart incidences is exactly the product of the
two endpoint factors over actual partner-orbit edges. -/
theorem prod_darts_eq_prod_pair_endpoints {M : Type*} [CommMonoid M]
    [Fintype Dart] [Fintype P.Pair] (f : Dart → M) :
    (∏ d : Dart, f d) =
      ∏ e : P.Pair, f (P.pairEndpoint e false) * f (P.pairEndpoint e true) := by
  calc
    _ = ∏ z : P.Pair × Bool, f (P.pairEndpoint z.1 z.2) :=
      (P.pairEndpointEquiv.prod_comp f).symm
    _ = _ := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro e _
      rw [Fintype.prod_bool, mul_comm]

theorem sum_darts_eq_sum_pair_endpoints {M : Type*} [AddCommMonoid M]
    [Fintype Dart] [Fintype P.Pair] (f : Dart → M) :
    (∑ d : Dart, f d) =
      ∑ e : P.Pair, (f (P.pairEndpoint e false) + f (P.pairEndpoint e true)) := by
  calc
    _ = ∑ z : P.Pair × Bool, f (P.pairEndpoint z.1 z.2) :=
      (P.pairEndpointEquiv.sum_comp f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro e _
      rw [Fintype.sum_bool, add_comm]

end
end GinibreProducts.Ribbon.VertexPresentation.Data
