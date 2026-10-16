import GinibreProducts.Tails.MatchingRow

/-!
# Transitivity of finite perfect matchings under relabelling

Every perfect matching on a finite set of `2p` slots admits a chart by
`Fin p × Bool`: the Boolean coordinate selects one endpoint of a matched
pair.  Charts for two matchings give a relabelling that carries one matching
to the other.  Consequently the alternating-cycle row polynomial is
independent of the reference matching.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Tails
noncomputable section

open Probability
open Probability.WickMatching
open Polynomial

variable {S T : Type*}

/-- Relabelling both matchings preserves the complete matching row. -/
theorem matchingRowPolynomial_congr (p : ℕ) [Fintype S] [Fintype T]
    (e : S ≃ T) (η : Probability.PerfectMatching S) :
    matchingRowPolynomial p (transportMatching e η) =
      matchingRowPolynomial p η := by
  classical
  unfold matchingRowPolynomial
  symm
  refine Fintype.sum_equiv (perfectMatchingCongr e)
    (fun π : Probability.PerfectMatching S =>
      (X : ℝ[X]) ^ (p - alternatingCycleCount η π))
    (fun π : Probability.PerfectMatching T =>
      (X : ℝ[X]) ^
        (p - alternatingCycleCount (transportMatching e η) π)) ?_
  intro π
  change (X : ℝ[X]) ^ (p - alternatingCycleCount η π) =
    (X : ℝ[X]) ^
      (p - alternatingCycleCount (transportMatching e η)
        (transportMatching e π))
  rw [alternatingCycleCount_congr]

/-- A finite set of `2p` slots, viewed as `p` pairs of two labels. -/
private noncomputable def slotFinEquiv [Fintype S] (p : ℕ)
    (hcard : Fintype.card S = 2 * p) : S ≃ Fin (p * 2) :=
  Fintype.equivOfCardEq (by simp [hcard, Nat.mul_comm])

/-- Choose the smaller endpoint of each pair of a matching on `p * 2`
ordered slots. -/
private def PairRepresentative (p : ℕ)
    (M : Probability.PerfectMatching (Fin (p * 2))) :=
  {x : Fin (p * 2) // x < M.partner x}

private noncomputable instance pairRepresentativeFintype (p : ℕ)
    (M : Probability.PerfectMatching (Fin (p * 2))) :
    Fintype (PairRepresentative p M) := by
  haveI : Finite (PairRepresentative p M) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite _

private theorem matchingPartnerPartner (p : ℕ)
    (M : Probability.PerfectMatching (Fin (p * 2))) (x : Fin (p * 2)) :
    M.partner (M.partner x) = x := M.involutive x

private theorem partner_lt_of_not_lt (p : ℕ)
    (M : Probability.PerfectMatching (Fin (p * 2)))
    (x : Fin (p * 2)) (h : ¬ x < M.partner x) :
    M.partner x < x := by
  exact lt_of_le_of_ne (le_of_not_gt h) (M.no_fixed x)

/-- Each matched pair contributes exactly two endpoints. -/
private noncomputable def pairRepresentativeBoolEquiv (p : ℕ)
    (M : Probability.PerfectMatching (Fin (p * 2))) :
    PairRepresentative p M × Bool ≃ Fin (p * 2) where
  toFun eb := if eb.2 then M.partner eb.1.val else eb.1.val
  invFun x :=
    if h : x < M.partner x then (⟨x, h⟩, false)
    else (⟨M.partner x, by
      simpa only [matchingPartnerPartner] using partner_lt_of_not_lt p M x h⟩, true)
  left_inv := by
    rintro ⟨⟨x, hx⟩, b⟩
    cases b
    · simp [hx]
    · have h' : ¬ M.partner x < x := lt_asymm hx
      simp [matchingPartnerPartner, hx, h']
  right_inv := by
    intro x
    by_cases h : x < M.partner x
    · simp [h]
    · simp [h, matchingPartnerPartner]

private theorem card_pairRepresentative (p : ℕ)
    (M : Probability.PerfectMatching (Fin (p * 2))) :
    Fintype.card (PairRepresentative p M) = p := by
  have h := Fintype.card_congr (pairRepresentativeBoolEquiv p M)
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  omega

private noncomputable def pairOrder (p : ℕ)
    (M : Probability.PerfectMatching (Fin (p * 2))) :
    Fin p ≃ PairRepresentative p M :=
  (Fintype.equivOfCardEq (show
    Fintype.card (PairRepresentative p M) = Fintype.card (Fin p) by
      simpa only [Fintype.card_fin] using card_pairRepresentative p M)).symm

/-- A pair chart of a Wick matching, with endpoint encoded by `Bool`. -/
private noncomputable def finMatchingChart (p : ℕ)
    (M : Probability.PerfectMatching (Fin (p * 2))) :
    Fin p × Bool ≃ Fin (p * 2) :=
  (Equiv.prodCongr (pairOrder p M) (Equiv.refl Bool)).trans
    (pairRepresentativeBoolEquiv p M)

private theorem finMatchingChart_partner (p : ℕ)
    (M : Probability.PerfectMatching (Fin (p * 2)))
    (q : Fin p × Bool) :
    M.partner (finMatchingChart p M q) =
      finMatchingChart p M (q.1, !q.2) := by
  rcases q with ⟨i, b⟩
  cases b <;> simp [finMatchingChart, pairRepresentativeBoolEquiv,
    matchingPartnerPartner]

/-- A chart of the pairs of any finite Wick matching. -/
private noncomputable def wickMatchingChart [Fintype S] (p : ℕ)
    (hcard : Fintype.card S = 2 * p)
    (η : Probability.PerfectMatching S) : Fin p × Bool ≃ S :=
  (finMatchingChart p
    (transportMatching (slotFinEquiv p hcard) η)).trans
    (slotFinEquiv p hcard).symm

private theorem wickMatchingChart_partner [Fintype S] (p : ℕ)
    (hcard : Fintype.card S = 2 * p)
    (η : Probability.PerfectMatching S) (q : Fin p × Bool) :
    η.partner (wickMatchingChart p hcard η q) =
      wickMatchingChart p hcard η (q.1, !q.2) := by
  let e := slotFinEquiv p hcard
  let M := transportMatching e η
  have hchart := finMatchingChart_partner p M q
  have htransport :
      (transportMatching e η).partner (finMatchingChart p M q) =
        finMatchingChart p M (q.1, !q.2) := hchart
  apply e.injective
  change e (η.partner (e.symm (finMatchingChart p M q))) =
    e (e.symm (finMatchingChart p M (q.1, !q.2)))
  simpa [transportMatching] using htransport

/-- Any two perfect matchings with the same `2p` slots are conjugate by
the explicit relabelling obtained from their pair charts. -/
private noncomputable def matchingReferenceEquiv [Fintype S] [Fintype T]
    (p : ℕ) (hS : Fintype.card S = 2 * p)
    (hT : Fintype.card T = 2 * p)
    (η : Probability.PerfectMatching S)
    (ξ : Probability.PerfectMatching T) : S ≃ T :=
  (wickMatchingChart p hS η).symm.trans (wickMatchingChart p hT ξ)

theorem matchingReferenceEquiv_transport [Fintype S] [Fintype T]
    (p : ℕ) (hS : Fintype.card S = 2 * p)
    (hT : Fintype.card T = 2 * p)
    (η : Probability.PerfectMatching S)
    (ξ : Probability.PerfectMatching T) :
    transportMatching (matchingReferenceEquiv p hS hT η ξ) η = ξ := by
  let cS := wickMatchingChart p hS η
  let cT := wickMatchingChart p hT ξ
  let e := matchingReferenceEquiv p hS hT η ξ
  apply perfectMatching_ext
  intro y
  obtain ⟨q, rfl⟩ := cT.surjective y
  have hpre : e.symm (cT q) = cS q := by
    simp [e, cS, cT, matchingReferenceEquiv]
  have himage (r : Fin p × Bool) : e (cS r) = cT r := by
    simp [e, cS, cT, matchingReferenceEquiv]
  change e (η.partner (e.symm (cT q))) = ξ.partner (cT q)
  rw [hpre, wickMatchingChart_partner p hS η,
    himage, wickMatchingChart_partner p hT ξ]

/-- The actual row for any reference matching on `2p` slots is the product
`∏_{j=0}^{p-1} (1 + 2jX)`. -/
theorem matchingRowPolynomial_eq_matchingPolynomial [Fintype S]
    (p : ℕ) (η : Probability.PerfectMatching S)
    (hcard : Fintype.card S = 2 * p) :
    matchingRowPolynomial p η = matchingPolynomial p := by
  let ξ := canonicalReferenceMatching p
  let e : S ≃ CanonicalPairSlots p :=
    matchingReferenceEquiv p hcard (card_canonicalPairSlots p) η ξ
  have he : transportMatching e η = ξ :=
    matchingReferenceEquiv_transport p hcard (card_canonicalPairSlots p) η ξ
  calc
    matchingRowPolynomial p η =
        matchingRowPolynomial p (transportMatching e η) :=
      (matchingRowPolynomial_congr p e η).symm
    _ = canonicalMatchingRowPolynomial p := by
      rw [he]
      rfl
    _ = matchingPolynomial p :=
      canonicalMatchingRowPolynomial_eq_matchingPolynomial p

end
end GinibreProducts.Tails
