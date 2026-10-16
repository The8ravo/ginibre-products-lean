import GinibreProducts.Pairings.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Lean.Elab.Tactic.Omega

/-!
# Cardinal bounds for labelled pairings

The underlying permutation of a pairing is a fixed-point-free involution.
We first identify its two-element orbits with the smaller endpoint of each
pair.  This gives the exact number of pairs without a quotient-cardinality
assumption.
-/

set_option autoImplicit false

namespace GinibreProducts
namespace Tails

/-- The smaller endpoint of a pair in a perfect matching. -/
def EdgeRepresentative {n : ℕ} (M : PerfectMatching n) :=
  {x : Fin n // x < M.partner x}

noncomputable instance edgeRepresentativeFintype {n : ℕ}
    (M : PerfectMatching n) : Fintype (EdgeRepresentative M) := by
  haveI : Finite (EdgeRepresentative M) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite _

private theorem partner_lt_of_not_lt {n : ℕ} (M : PerfectMatching n)
    (x : Fin n) (h : ¬ x < M.partner x) : M.partner x < x := by
  exact lt_of_le_of_ne (le_of_not_gt h) (M.partner_ne x)

/-- Each pair contributes exactly two endpoints. -/
noncomputable def edgeRepresentativeBoolEquiv {n : ℕ} (M : PerfectMatching n) :
    EdgeRepresentative M × Bool ≃ Fin n where
  toFun eb := if eb.2 then M.partner eb.1.val else eb.1.val
  invFun x :=
    if h : x < M.partner x then (⟨x, h⟩, false)
    else (⟨M.partner x, by
      simpa only [M.partner_partner] using partner_lt_of_not_lt M x h⟩, true)
  left_inv := by
    rintro ⟨⟨x, hx⟩, b⟩
    cases b
    · simp [hx]
    · have h' : ¬ M.partner x < x := lt_asymm hx
      simp [M.partner_partner, hx, h']
  right_inv := by
    intro x
    by_cases h : x < M.partner x
    · simp [h]
    · simp [h, M.partner_partner]

/-- The number of unordered pairs in a pairing of `2E` labels is `E`. -/
theorem card_edgeRepresentative (E : ℕ) (M : PerfectMatching (E * 2)) :
    Fintype.card (EdgeRepresentative M) = E := by
  have h := Fintype.card_congr (edgeRepresentativeBoolEquiv M)
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  omega

/-- The canonical list of adjacent pairs, indexed by `Fin E × Bool`. -/
def standardPairChart (E : ℕ) : Fin E × Bool ≃ Fin (E * 2) :=
  (Equiv.prodCongr (Equiv.refl (Fin E)) finTwoEquiv.symm).trans finProdFinEquiv

/-- A canonical enumeration of the edges of each matching. -/
noncomputable def edgeOrder (E : ℕ) (M : PerfectMatching (E * 2)) :
    Fin E ≃ EdgeRepresentative M :=
  (Fintype.equivOfCardEq (show
      Fintype.card (EdgeRepresentative M) = Fintype.card (Fin E) by
        simpa only [Fintype.card_fin] using card_edgeRepresentative E M)).symm

/-- A matching is a list of `E` ordered pairs, each ordered by its smaller endpoint. -/
noncomputable def matchingChart (E : ℕ) (M : PerfectMatching (E * 2)) :
    Fin E × Bool ≃ Fin (E * 2) :=
  (Equiv.prodCongr (edgeOrder E M) (Equiv.refl Bool)).trans
    (edgeRepresentativeBoolEquiv M)

private theorem matchingChart_partner (E : ℕ) (M : PerfectMatching (E * 2))
    (p : Fin E × Bool) :
    M.partner (matchingChart E M p) = matchingChart E M (p.1, !p.2) := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [matchingChart, edgeRepresentativeBoolEquiv,
    PerfectMatching.partner_partner]

/-- Reordering the `E` matched pairs gives `E!` distinct permutations for
each perfect matching. -/
noncomputable def pairingMatchingPermutation (E : ℕ)
    (M : PerfectMatching (E * 2)) (τ : Equiv.Perm (Fin E)) :
    Equiv.Perm (Fin (E * 2)) :=
  (standardPairChart E).symm.trans
    ((Equiv.prodCongr τ (Equiv.refl Bool)).trans (matchingChart E M))

private def standardPartner (E : ℕ) (x : Fin (E * 2)) : Fin (E * 2) :=
  standardPairChart E
    (((standardPairChart E).symm x).1, !((standardPairChart E).symm x).2)

private theorem pairingMatchingPermutation_partner (E : ℕ)
    (M : PerfectMatching (E * 2)) (τ : Equiv.Perm (Fin E))
    (x : Fin (E * 2)) :
    M.partner (pairingMatchingPermutation E M τ x) =
      pairingMatchingPermutation E M τ (standardPartner E x) := by
  obtain ⟨⟨i, b⟩, rfl⟩ := (standardPairChart E).surjective x
  cases b <;> simp [pairingMatchingPermutation, standardPartner,
    matchingChart_partner]

/-- A matching together with a permutation of its `E` pairs determines a
distinct permutation of the `2E` labels. -/
theorem pairingMatchingPermutation_injective (E : ℕ) :
    Function.Injective (fun p : PerfectMatching (E * 2) × Equiv.Perm (Fin E) =>
      pairingMatchingPermutation E p.1 p.2) := by
  rintro ⟨M, τ⟩ ⟨M', τ'⟩ h
  change pairingMatchingPermutation E M τ = pairingMatchingPermutation E M' τ' at h
  have hpartner : ∀ x : Fin (E * 2), M.partner x = M'.partner x := by
    intro x
    obtain ⟨y, rfl⟩ := (pairingMatchingPermutation E M τ).surjective x
    calc
      M.partner (pairingMatchingPermutation E M τ y) =
          pairingMatchingPermutation E M τ (standardPartner E y) :=
            pairingMatchingPermutation_partner E M τ y
      _ = pairingMatchingPermutation E M' τ' (standardPartner E y) := by rw [h]
      _ = M'.partner (pairingMatchingPermutation E M' τ' y) :=
            (pairingMatchingPermutation_partner E M' τ' y).symm
      _ = M'.partner (pairingMatchingPermutation E M τ y) := by rw [h]
  have hM : M = M' := by
    apply Subtype.ext
    apply Equiv.ext
    exact hpartner
  subst M'
  have hτ : τ = τ' := by
    apply Equiv.ext
    intro i
    have hv := congrArg (fun σ : Equiv.Perm (Fin (E * 2)) =>
      σ (standardPairChart E (i, false))) h
    have hv' : matchingChart E M (τ i, false) =
        matchingChart E M (τ' i, false) := by
      simpa [pairingMatchingPermutation] using hv
    exact congrArg Prod.fst ((matchingChart E M).injective hv')
  exact Prod.ext rfl hτ

/-- The number of pairings on `2E` labels is at most `(2E)! / E!`, stated
without natural-number division. -/
theorem card_perfectMatching_mul_factorial_le_factorial (E : ℕ) :
    Fintype.card (PerfectMatching (2 * E)) * E.factorial ≤
      (2 * E).factorial := by
  have h := Fintype.card_le_of_injective
    (fun p : PerfectMatching (E * 2) × Equiv.Perm (Fin E) =>
      pairingMatchingPermutation E p.1 p.2)
    (pairingMatchingPermutation_injective E)
  simpa [Fintype.card_prod, Fintype.card_perm, Nat.mul_comm] using h

end Tails
end GinibreProducts

