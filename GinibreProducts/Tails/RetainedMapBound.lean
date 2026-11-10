import GinibreProducts.Tails.SignedMapEnumeration
import GinibreProducts.Tails.VertexCycles
import GinibreProducts.Tails.MatchingInsertion
import GinibreProducts.Ribbon.ActualMarkedVertexRange

/-! Counting the diagram classes with their marked bivalent vertices retained. -/

set_option autoImplicit false

namespace GinibreProducts.Tails

open RelabelAction Ribbon Ribbon.ActualMapClass
open Ribbon.VertexPresentation

private theorem card_matchings_mul_factorial_le (E : ℕ) :
    Fintype.card (Probability.PerfectMatching (Fin (2 * E))) * E.factorial ≤
      (2 * E).factorial := by
  induction E with
  | zero =>
    have h : Subsingleton (Probability.PerfectMatching (Fin 0)) :=
      ⟨fun _ _ => Probability.WickMatching.perfectMatching_ext fun i => Fin.elim0 i⟩
    simpa only [Nat.mul_zero, Nat.factorial_zero, Nat.mul_one] using
      (Fintype.card_le_one_iff_subsingleton.mpr h)
  | succ E ih =>
    rw [show 2 * (E + 1) = 2 * E + 2 by omega, card_matchings_add_two,
      Nat.factorial_succ E]
    calc
      _ = (Fintype.card (Probability.PerfectMatching (Fin (2 * E))) * E.factorial) *
          ((2 * E + 1) * (E + 1)) := by ac_rfl
      _ ≤ (2 * E).factorial * ((2 * E + 1) * (2 * E + 2)) :=
        Nat.mul_le_mul ih (Nat.mul_le_mul_left _ (by omega))
      _ = (2 * E + 2).factorial := by
        rw [Nat.factorial_succ (2 * E + 1), Nat.factorial_succ (2 * E)]
        ring

private noncomputable def matchingPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun σ => Function.Involutive σ ∧ ∀ i, σ i ≠ i

private theorem matchingPerms_card_le (n : ℕ) :
    (matchingPerms n).card ≤ Fintype.card (Probability.PerfectMatching (Fin n)) := by
  classical
  let encode (p : matchingPerms n) : Probability.PerfectMatching (Fin n) :=
    ⟨p.1, (Finset.mem_filter.mp p.2).2.1, (Finset.mem_filter.mp p.2).2.2⟩
  have he : Function.Injective encode := by
    intro p q hpq
    exact Subtype.ext (Equiv.ext fun i =>
      congrArg (fun M : Probability.PerfectMatching (Fin n) => M.partner i) hpq)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective encode he

private def connectedWithVertexCount (E s V : ℕ) :
    InvariantPredicate (Fin (2 * E)) s where
  valid M := M.presentation.IsConnected ∧ Nat.card M.presentation.RotationOrbit = V
  relabel_valid p M h :=
    ⟨relabelPresentation_connected p M.presentation h.1,
      (rotationOrbit_card_relabel p M.presentation).trans h.2⟩

section

variable {E s V : ℕ} (A : RetainedMarkedMap E s V)

private noncomputable def dartChart : A.map.Halfedge ≃ Fin (2 * E) :=
  Finite.equivFinOfCardEq A.halfedgeCount

private noncomputable def labeledPresentation : VertexPresentation.Data (Fin (2 * E)) :=
  transportPresentation (dartChart A) A.map.vertexPresentation

private noncomputable def flagIso : FlagIso A.map (labeledPresentation A).flagMap :=
  A.map.vertexPresentationIso.trans (transportIso (dartChart A) A.map.vertexPresentation)

private noncomputable def labeledMap : RestrictedData (connectedWithVertexCount E s V) :=
  ⟨⟨labeledPresentation A, fun j => (flagIso A).equiv (A.marks j)⟩,
    ⟨(labeledPresentation A).isConnected_iff_flagMap.mpr ((flagIso A).isConnected_map A.connected),
      ((labeledPresentation A).card_vertex.symm.trans
        (Nat.card_congr (flagIso A).vertexEquiv).symm).trans A.vertexCount⟩⟩

end

private def transportIsoTo {D : Type*} (p : Equiv.Perm D) (P Q : VertexPresentation.Data D)
    (h : transportPresentation p P = Q) : FlagIso P.flagMap Q.flagMap where
  equiv := flagChart p
  map0 := h ▸ (transportIso p P).map0
  map1 := h ▸ (transportIso p P).map1
  map2 := h ▸ (transportIso p P).map2

private theorem retainedCard_le_signedCard {E s V : ℕ} :
    Nat.card (RetainedClasses E s V) ≤ Nat.card (SignedMapClasses (connectedWithVertexCount E s V)) := by
  classical
  let encode (q : RetainedClasses E s V) : SignedMapClasses (connectedWithVertexCount E s V) :=
    Quotient.mk _ (labeledMap q.out)
  apply Nat.card_le_card_of_injective encode
  intro q r hqr
  change Quotient.mk _ (labeledMap q.out) = Quotient.mk _ (labeledMap r.out) at hqr
  have horbit := Quotient.exact hqr
  change labeledMap q.out ∈ MulAction.orbit (Equiv.Perm (Fin (2 * E))) (labeledMap r.out) at horbit
  obtain ⟨p, hp⟩ := MulAction.mem_orbit_iff.mp horbit
  have hmap : relabel p (labeledMap r.out).val = (labeledMap q.out).val :=
    congrArg Subtype.val hp
  have hIso : r.out.Isomorphic q.out := by
    have hpresentation : transportPresentation p (labeledPresentation r.out) =
        labeledPresentation q.out := congrArg MarkedData.presentation hmap
    let e := transportIsoTo p (labeledPresentation r.out) (labeledPresentation q.out) hpresentation
    refine ⟨(flagIso r.out).trans (e.trans (flagIso q.out).symm), fun j => ?_⟩
    change (flagIso q.out).equiv.symm (flagChart p ((flagIso r.out).equiv (r.out.marks j))) =
      q.out.marks j
    rw [show flagChart p ((flagIso r.out).equiv (r.out.marks j)) =
        (flagIso q.out).equiv (q.out.marks j) from
        congrArg (fun M : MarkedData (Fin (2 * E)) s => M.marks j) hmap,
      Equiv.symm_apply_apply]
  calc
    q = Quotient.mk _ q.out := (Quotient.out_eq q).symm
    _ = Quotient.mk _ r.out := Quotient.sound (r.out.isomorphic_symm hIso)
    _ = r := Quotient.out_eq r

/-- The map enumeration applies with the original marked corners and all their
supporting vertices retained. The only requirements in the ambient orbit count
are connectedness, the vertex count, and a specified mark. -/
theorem card_retainedClasses_le (E s V h : ℕ)
    (hs : 0 < s) (hE : 0 < E) (hEV : V + h = E) :
    Nat.card (RetainedClasses E s V) ≤ (64 * 4 ^ s) ^ E * E ^ (h + s) := by
  classical
  refine retainedCard_le_signedCard.trans (card_signedMapClasses_le
    (connectedWithVertexCount E s V) (rotationSet (2 * E) V) (matchingPerms (2 * E))
    hs hE hEV (fun _ h => h.1) ?_ ?_ (rotationSet_two_mul_bound E V) ?_)
  · intro M
    rw [mem_rotationSet]
    exact M.2.2
  · intro M
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      M.1.presentation.partner_involutive, M.1.presentation.partner_free⟩
  · exact (Nat.mul_le_mul_right _ (matchingPerms_card_le _)).trans
      (card_matchings_mul_factorial_le E)

/-- Summing over the possible edge counts costs only a factor exponential in
the defect, with a constant that depends on the number of indexed marks. -/
theorem card_retainedMapIndex_le (s : ℕ) (hs : 0 < s) :
    ∃ C : ℕ, ∀ h : ℕ, 0 < h →
      Nat.card (RetainedMapIndex s h) ≤ (C * h) ^ h := by
  let A := 64 * 4 ^ s
  let D := 3 + s
  have hA : 1 ≤ A := Nat.succ_le_iff.mpr (by dsimp [A]; positivity)
  have hD : 1 ≤ D := by dsimp [D]; omega
  refine ⟨A ^ D * D * (D * 2) ^ (s + 1), ?_⟩
  intro h hh
  have hmax : 3 * h + s ≤ D * h := by
    dsimp [D]
    rw [add_mul]
    exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left s hh) _
  have hcard : (Finset.Icc (h + 1) (3 * h + s)).card ≤ D * h := by
    rw [Nat.card_Icc]
    omega
  rw [card_retainedMapIndex]
  calc
    _ ≤ ∑ E ∈ Finset.Icc (h + 1) (3 * h + s), A ^ (D * h) * (D * h) ^ (h + s) := by
      apply Finset.sum_le_sum
      intro E hE
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hE
      exact (card_retainedClasses_le E s (E - h) h hs (by omega) (by omega)).trans
        (Nat.mul_le_mul (pow_le_pow_right' hA (hu.trans hmax))
          (pow_le_pow_left' (hu.trans hmax) _))
    _ ≤ (D * h) * (A ^ (D * h) * (D * h) ^ (h + s)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ hcard
    _ = (A ^ D * D * h) ^ h * (D * h) ^ (s + 1) := by
      simp only [pow_mul, pow_add, pow_succ, mul_pow]
      ring
    _ ≤ (A ^ D * D * h) ^ h * ((D * 2) ^ (s + 1)) ^ h := by
      have hDh : D * h ≤ (D * 2) ^ h := by
        rw [mul_pow]
        apply Nat.mul_le_mul _ (Nat.lt_two_pow_self.le)
        simpa only [pow_one] using (pow_le_pow_right' hD hh)
      apply Nat.mul_le_mul_left
      have hcomm : ((D * 2) ^ (s + 1)) ^ h = ((D * 2) ^ h) ^ (s + 1) := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm (s + 1) h]
      rw [hcomm]
      exact pow_le_pow_left' hDh _
    _ = _ := by
      rw [← mul_pow]
      congr 1
      ring

end GinibreProducts.Tails
