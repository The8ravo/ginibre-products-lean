import GinibreProducts.Ribbon.EdgeSubdivisionOrder
import GinibreProducts.Ribbon.EdgeSubdivisionLevels
import GinibreProducts.Ribbon.SuppressionSideNaturality
import GinibreProducts.Ribbon.MarkedFlagIsoUniqueness

/-! Recover colored subdivision coordinates from the endpoint chart. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

open ColorChain SignedPairing
attribute [local instance] Classical.propDecidable

private theorem iterate_conjugate {α β : Type*} (e : α ≃ β)
    (p : α → α) (q : β → β) (he : ∀ x, e (p x) = q (e x))
    (x : α) (m : ℕ) : e ((p^[m]) x) = (q^[m]) (e x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', he, ih, Function.iterate_succ_apply']

private theorem first_conjugate {α β : Type*} (e : α ≃ β)
    (p : α → α) (q : β → β) (he : ∀ x, e (p x) = q (e x))
    (U : Set α) (V : Set β) (hset : ∀ x, x ∈ U ↔ e x ∈ V)
    {x : α} {m : ℕ} (h : FirstReturn.IsFirst p U x m) :
    FirstReturn.IsFirst q V (e x) m := by
  refine ⟨h.pos, ?_, ?_⟩
  · rw [← iterate_conjugate e p q he]
    exact (hset _).mp h.hit
  · intro i hi him hin
    apply h.avoid i hi him
    apply (hset _).mpr
    rw [iterate_conjugate e p q he]
    exact hin

namespace EdgeSubdivisionColors.Plan

variable {Dart : Type} {Q : VertexPresentation.Data Dart} {K : ℕ}

private theorem normalized_sideLength (D : Plan Q K) (O : FaceOrientation Q.flagMap)
    (f : Q.Flag) : D.sideLength O (O.normalizedStart f) = D.dartLength f.1 := by
  change D.dartLength
    (InvolutionPairColoring.start Q.flagMap.r0 O.endpoint f).1 = _
  cases hb : O.endpoint f with
  | false => rw [InvolutionPairColoring.start_of_false _ _ hb]
  | true =>
    rw [InvolutionPairColoring.start_of_true _ _ hb]
    exact D.dartLength_partner f.1

private theorem normalized_sideHeight (D : Plan Q K) (O : FaceOrientation Q.flagMap)
    (f : Q.Flag) (i : ℕ) (hi : i ≤ D.dartLength f.1) :
    D.sideHeight O (O.normalizedStart f)
      (if O.endpoint f then D.dartLength f.1 - i else i) = D.dartHeight f.1 i := by
  change D.dartHeight
    (InvolutionPairColoring.start Q.flagMap.r0 O.endpoint f).1
    (if O.endpoint f then D.dartLength f.1 - i else i) = _
  cases hb : O.endpoint f with
  | false =>
    rw [InvolutionPairColoring.start_of_false _ _ hb]
    rfl
  | true =>
    rw [InvolutionPairColoring.start_of_true _ _ hb]
    change D.dartHeight (Q.partner f.1) (D.dartLength f.1 - i) = _
    rw [D.dartHeight_partner f.1 _ (Nat.sub_le _ _)]
    congr 1
    omega

private theorem ext_of_dart_data (D E : Plan Q K)
    (hc : D.colors = E.colors) (hL : D.length = E.length)
    (hh : ∀ d i, i ≤ D.dartLength d → D.dartHeight d i = E.dartHeight d i) : D = E := by
  cases D with
  | mk c L hp w hz ht =>
    cases E with
    | mk c' L' hp' w' hz' ht' =>
      cases hc
      cases hL
      have hw : w = w' := by
        funext e
        apply Subtype.ext
        funext i
        apply Fin.ext
        have hi : i.val ≤ L e := by have := i.isLt; omega
        have he := hh (Q.pairEndpoint e false) i.val (by
          simpa only [dartLength, Q.pairOfDart_pairEndpoint] using hi)
        simp only [dartHeight, endpointBit_pairEndpoint, Bool.false_eq_true, if_false,
          baseHeight] at he
        rw [Q.pairOfDart_pairEndpoint] at he
        simpa only [Word.extend, Nat.min_eq_left hi] using he
      cases hw
      rfl

variable [Fintype Dart]

/-- A full endpoint-labelled subdivision chart fixes every literal segment
coordinate. This uses positive first return, including singleton circuits. -/
theorem coordinates_of_endpointIso (D E : Plan Q K) (O : FaceOrientation Q.flagMap)
    (S : RawEndpointColoring Q.flagMap)
    (I : FlagIso (D.subdivision O S).map (E.subdivision O S).map)
    (hO : ∀ f, (E.subdivision O S).orientation.endpoint (I.equiv f) =
      (D.subdivision O S).orientation.endpoint f)
    (hend : ∀ f, I.equiv (D.endpointEmbedding O S f) = E.endpointEmbedding O S f) :
    ∃ hL : ∀ a, D.sideLength O a = E.sideLength O a,
      ∀ a (i : Fin (D.sideLength O a)) b,
        I.equiv (⟨a, i⟩, b) = (⟨a, Fin.cast (hL a) i⟩, b) := by
  let p := edgeSubdivisionNext (D.sideLength O) (D.sidePositive O) O.boundaryStep
  let q := edgeSubdivisionNext (E.sideLength O) (E.sidePositive O) O.boundaryStep
  let e : EdgeSubdivisionSlots (D.sideLength O) ≃ EdgeSubdivisionSlots (E.sideLength O) :=
    ((O.startPairing S).edgeSubdivisionPairing (D.sideLength O) (D.pairLength O S)
      (D.sigma O)).startFlagEquiv p |>.trans
        ((I.orientedStartEquiv (D.subdivision O S).orientation
          (E.subdivision O S).orientation hO).trans
            (((O.startPairing S).edgeSubdivisionPairing (E.sideLength O) (E.pairLength O S)
              (E.sigma O)).startFlagEquiv q).symm)
  have hflag (x : EdgeSubdivisionSlots (D.sideLength O)) :
      I.equiv (x, false) = (e x, false) := by
    apply Prod.ext
    · rfl
    · exact hO (x, false)
  have hnext (x : EdgeSubdivisionSlots (D.sideLength O)) : e (p x) = q (e x) := by
    have h : I.equiv (p x, false) = (q (e x), false) := by
      change I.equiv ((D.subdivision O S).map.r1 ((D.subdivision O S).map.r0 (x, false))) = _
      rw [I.map1, I.map0, hflag]
      rfl
    exact (congrArg Prod.fst (hflag (p x))).symm.trans (congrArg Prod.fst h)
  have hfirst (a : O.StartFlag) :
      e (edgeSubdivisionFirst (D.sideLength O) (D.sidePositive O) a) =
        edgeSubdivisionFirst (E.sideLength O) (E.sidePositive O) a := by
    let c := O.literalStartPairingFlagIso S
    have h := hend (c.equiv.symm (a, false))
    change I.equiv (edgeSubdivisionFlagEmbedding (D.sideLength O) (D.sidePositive O)
      (c.equiv (c.equiv.symm (a, false)))) =
      edgeSubdivisionFlagEmbedding (E.sideLength O) (E.sidePositive O)
        (c.equiv (c.equiv.symm (a, false))) at h
    rw [c.equiv.apply_symm_apply] at h
    exact (congrArg Prod.fst (hflag _)).symm.trans (congrArg Prod.fst h)
  have hset (x : EdgeSubdivisionSlots (D.sideLength O)) :
      x ∈ Set.range (edgeSubdivisionFirstEmbedding (D.sideLength O) (D.sidePositive O)) ↔
      e x ∈ Set.range (edgeSubdivisionFirstEmbedding (E.sideLength O) (E.sidePositive O)) := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, (hfirst a).symm⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, e.injective ((hfirst a).trans ha)⟩
  have hL (a : O.StartFlag) : D.sideLength O a = E.sideLength O a := by
    have h := first_conjugate e p q hnext _ _ hset
      (edgeSubdivision_firstReturn (D.sideLength O) (D.sidePositive O) O.boundaryStep a)
    rw [hfirst] at h
    exact h.unique
      (edgeSubdivision_firstReturn (E.sideLength O) (E.sidePositive O) O.boundaryStep a)
  have hcoord (a : O.StartFlag) (i : Fin (D.sideLength O a)) :
      e ⟨a, i⟩ = ⟨a, Fin.cast (hL a) i⟩ := by
    have hi : i.val < E.sideLength O a := by rw [← hL a]; exact i.isLt
    have h := iterate_conjugate e p q hnext
      (edgeSubdivisionFirst (D.sideLength O) (D.sidePositive O) a) i.val
    rw [edgeSubdivisionNext_iterate_lt (D.sideLength O) (D.sidePositive O)
      O.boundaryStep a i.val i.isLt, hfirst,
      edgeSubdivisionNext_iterate_lt (E.sideLength O) (E.sidePositive O)
        O.boundaryStep a i.val hi] at h
    exact h
  refine ⟨hL, ?_⟩
  intro a i b
  cases b with
  | false => exact (hflag _).trans (congrArg (fun x => (x, false)) (hcoord a i))
  | true =>
    have h := I.map0 (⟨a, i⟩, false)
    change I.equiv (⟨a, i⟩, true) = (E.subdivision O S).map.r0 (I.equiv (⟨a, i⟩, false)) at h
    rw [hflag, hcoord] at h
    exact h

/-- All actual unit heights and vertex colors are determined by the full
endpoint chart and the preserved quotient vertex levels. -/
theorem eq_of_endpointIso_levels (D E : Plan Q K) (O : FaceOrientation Q.flagMap)
    (S : RawEndpointColoring Q.flagMap)
    (I : FlagIso (D.subdivision O S).map (E.subdivision O S).map)
    (hO : ∀ f, (E.subdivision O S).orientation.endpoint (I.equiv f) =
      (D.subdivision O S).orientation.endpoint f)
    (hend : ∀ f, I.equiv (D.endpointEmbedding O S f) = E.endpointEmbedding O S f)
    (hlevel : ∀ f, (D.levelData O S).flagLevel f = (E.levelData O S).flagLevel (I.equiv f)) :
    D = E := by
  obtain ⟨hL, hcoord⟩ := D.coordinates_of_endpointIso E O S I hO hend
  have hc : D.colors = E.colors := by
    funext v
    induction v using Quotient.inductionOn with
    | h d =>
      have h := hlevel (D.endpointEmbedding O S (d, false))
      change (D.levelData O S).level (Quotient.mk _ _) =
        (E.levelData O S).level (Quotient.mk _ _) at h
      rw [hend, D.levelData_endpoint O S, E.levelData_endpoint O S] at h
      exact h
  have hdL (d : Dart) : D.dartLength d = E.dartLength d := by
    have h := hL (O.normalizedStart (d, false))
    simpa only [normalized_sideLength] using h
  have hlength : D.length = E.length := by
    funext a
    simpa only [dartLength, Q.pairOfDart_pairEndpoint] using hdL (Q.pairEndpoint a false)
  have hs (a : O.StartFlag) (i : ℕ) (hi : i ≤ D.sideLength O a) :
      D.sideHeight O a i = E.sideHeight O a i := by
    by_cases hlt : i < D.sideLength O a
    · have h := congrArg Fin.val (hlevel (⟨a, ⟨i, hlt⟩⟩, false))
      rw [hcoord] at h
      exact h
    · have he : i = D.sideLength O a := by omega
      subst i
      let j : Fin (D.sideLength O a) := ⟨D.sideLength O a - 1, by have := D.sidePositive O a; omega⟩
      have h := congrArg Fin.val (hlevel (⟨a, j⟩, true))
      rw [hcoord] at h
      change D.sideHeight O a (D.sideLength O a - 1 + 1) =
        E.sideHeight O a (D.sideLength O a - 1 + 1) at h
      rwa [Nat.sub_add_cancel (D.sidePositive O a)] at h
  apply ext_of_dart_data D E hc hlength
  intro d i hi
  let f : Q.Flag := (d, false)
  let j := if O.endpoint f then D.dartLength d - i else i
  have hj : j ≤ D.sideLength O (O.normalizedStart f) := by
    rw [normalized_sideLength]
    dsimp only [j, f]
    split_ifs <;> omega
  have h := hs (O.normalizedStart f) j hj
  have hD := normalized_sideHeight D O f i hi
  have hE := normalized_sideHeight E O f i (by rw [← hdL d]; exact hi)
  rw [← hdL d] at hE
  exact hD.symm.trans (h.trans hE)

def subdivisionFlagCongr (O : FaceOrientation Q.flagMap) (S : RawEndpointColoring Q.flagMap)
    {D E : Plan Q K} (h : D = E) : (D.subdivision O S).Flag ≃ (E.subdivision O S).Flag := by
  subst E
  exact Equiv.refl _

theorem equiv_eq_subdivisionFlagCongr (D E : Plan Q K) (h : D = E)
    (O : FaceOrientation Q.flagMap) (S : RawEndpointColoring Q.flagMap)
    (I : FlagIso (D.subdivision O S).map (E.subdivision O S).map)
    (hend : ∀ f, I.equiv (D.endpointEmbedding O S f) = E.endpointEmbedding O S f)
    (hc : (D.subdivision O S).map.system.IsConnected) (f : Q.Flag) :
    I.equiv = subdivisionFlagCongr O S h := by
  subst E
  exact congrArg FlagIso.equiv
    (FlagIso.eq_of_apply_eq_of_connected hc I (FlagIso.refl _)
      (D.endpointEmbedding O S f) (hend f))

end EdgeSubdivisionColors.Plan

end
end GinibreProducts.Ribbon
