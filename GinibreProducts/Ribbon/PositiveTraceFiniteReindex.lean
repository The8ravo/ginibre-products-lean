import Mathlib.Data.Finite.Prod
import Mathlib.Data.Sigma.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Finite graded reindexing with unrestricted middle chains

A middle-chain carrier need not be finite.  The independent graded
fibres are collected first; their finiteness then proves finiteness of
the full constrained source and its exact product cardinality.
-/

set_option autoImplicit false
open scoped BigOperators

universe u v w z a b c d

namespace GinibreProducts.Ribbon.PositiveTraceFiniteReindex
noncomputable section

variable {I : Type u} (M : I → Type v) (T : ∀ i, M i → Type w)

/-- Reindex whole middle choices and their fibres one edge at a time. -/
def sigmaPiEquiv :
    (Σ m : (∀ i, M i), ∀ i, T i (m i)) ≃ (∀ i, Σ x : M i, T i x) where
  toFun q i := ⟨q.1 i, q.2 i⟩
  invFun q := ⟨fun i => (q i).1, fun i => (q i).2⟩
  left_inv q := by cases q; rfl
  right_inv q := funext fun i => Sigma.eta (q i)

@[simp] theorem sigmaPiEquiv_apply_fst
    (q : Σ m : (∀ i, M i), ∀ i, T i (m i)) (i : I) :
    (sigmaPiEquiv M T q i).1 = q.1 i := rfl

@[simp] theorem sigmaPiEquiv_symm_fst (q : ∀ i, Σ x : M i, T i x) :
    ((sigmaPiEquiv M T).symm q).1 = fun i => (q i).1 := rfl

@[simp] theorem sigmaPiEquiv_decode_encode
    (q : Σ m : (∀ i, M i), ∀ i, T i (m i)) :
    (sigmaPiEquiv M T).symm (sigmaPiEquiv M T q) = q :=
  (sigmaPiEquiv M T).symm_apply_apply q

@[simp] theorem sigmaPiEquiv_encode_decode (q : ∀ i, Σ x : M i, T i x) :
    sigmaPiEquiv M T ((sigmaPiEquiv M T).symm q) = q :=
  (sigmaPiEquiv M T).apply_symm_apply q

/-- Literal marks remain independent and are carried unchanged. -/
def sigmaMarksPiEquiv (H : Type z) :
    (Σ m : (∀ i, M i), H × (∀ i, T i (m i))) ≃
      H × (∀ i, Σ x : M i, T i x) where
  toFun q := (q.2.1, fun i => ⟨q.1 i, q.2.2 i⟩)
  invFun q := ⟨fun i => (q.2 i).1, q.1, fun i => (q.2 i).2⟩
  left_inv q := by rcases q with ⟨m, marks, fibres⟩; rfl
  right_inv q := Prod.ext rfl (funext fun i => Sigma.eta (q.2 i))

@[simp] theorem sigmaMarksPiEquiv_marks (H : Type z)
    (q : Σ m : (∀ i, M i), H × (∀ i, T i (m i))) :
    (sigmaMarksPiEquiv M T H q).1 = q.2.1 := rfl

@[simp] theorem sigmaMarksPiEquiv_decode_encode (H : Type z)
    (q : Σ m : (∀ i, M i), H × (∀ i, T i (m i))) :
    (sigmaMarksPiEquiv M T H).symm (sigmaMarksPiEquiv M T H q) = q :=
  (sigmaMarksPiEquiv M T H).symm_apply_apply q

@[simp] theorem sigmaMarksPiEquiv_encode_decode (H : Type z)
    (q : H × (∀ i, Σ x : M i, T i x)) :
    sigmaMarksPiEquiv M T H ((sigmaMarksPiEquiv M T H).symm q) = q :=
  (sigmaMarksPiEquiv M T H).apply_symm_apply q

/-- Only the actual graded edge fibres are assumed finite. -/
theorem finite_sigmaPi [Finite I] [∀ i, Finite (Σ x : M i, T i x)] :
    Finite (Σ m : (∀ i, M i), ∀ i, T i (m i)) :=
  Finite.of_equiv (∀ i, Σ x : M i, T i x) (sigmaPiEquiv M T).symm

theorem finite_sigmaMarksPi (H : Type z) [Finite I] [Finite H]
    [∀ i, Finite (Σ x : M i, T i x)] :
    Finite (Σ m : (∀ i, M i), H × (∀ i, T i (m i))) :=
  Finite.of_equiv (H × (∀ i, Σ x : M i, T i x)) (sigmaMarksPiEquiv M T H).symm

/-- The cardinal identity itself also holds for unrestricted edge fibres. -/
theorem card_sigmaPi [Fintype I] :
    Nat.card (Σ m : (∀ i, M i), ∀ i, T i (m i)) =
      ∏ i, Nat.card (Σ x : M i, T i x) := by
  rw [Nat.card_congr (sigmaPiEquiv M T), Nat.card_pi]

theorem card_sigmaMarksPi (H : Type z) [Fintype I] :
    Nat.card (Σ m : (∀ i, M i), H × (∀ i, T i (m i))) =
      Nat.card H * ∏ i, Nat.card (Σ x : M i, T i x) := by
  rw [Nat.card_congr (sigmaMarksPiEquiv M T H), Nat.card_prod, Nat.card_pi]

section FibreCardinality

variable {A : Type a} {B : Type b} (e : A ≃ B)
    (X : A → Type c) (Y : B → Type d)
    [∀ x, Finite (X x)] [∀ y, Finite (Y y)]
    (hcard : ∀ x, Nat.card (X x) = Nat.card (Y (e x)))

/-- A generic finite-fibre helper. Concrete callers must prove `hcard`
from their actual local enumeration. -/
def fibreEquivOfCardEq (x : A) : X x ≃ Y (e x) :=
  (Finite.equivFinOfCardEq (hcard x)).trans (Finite.equivFin (Y (e x))).symm

/-- Reindex the base and its genuinely equinumerous finite fibres. -/
def sigmaEquivOfCardEq : (Σ x, X x) ≃ (Σ y, Y y) :=
  Equiv.sigmaCongr e (fibreEquivOfCardEq e X Y hcard)

@[simp] theorem sigmaEquivOfCardEq_fst (q : Σ x, X x) :
    (sigmaEquivOfCardEq e X Y hcard q).1 = e q.1 := rfl

@[simp] theorem sigmaEquivOfCardEq_symm_fst (q : Σ y, Y y) :
    ((sigmaEquivOfCardEq e X Y hcard).symm q).1 = e.symm q.1 := rfl

@[simp] theorem sigmaEquivOfCardEq_decode_encode (q : Σ x, X x) :
    (sigmaEquivOfCardEq e X Y hcard).symm (sigmaEquivOfCardEq e X Y hcard q) = q :=
  (sigmaEquivOfCardEq e X Y hcard).symm_apply_apply q

@[simp] theorem sigmaEquivOfCardEq_encode_decode (q : Σ y, Y y) :
    sigmaEquivOfCardEq e X Y hcard ((sigmaEquivOfCardEq e X Y hcard).symm q) = q :=
  (sigmaEquivOfCardEq e X Y hcard).apply_symm_apply q

end FibreCardinality
end
end GinibreProducts.Ribbon.PositiveTraceFiniteReindex
