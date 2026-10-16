import GinibreProducts.Ribbon.TracePositiveClassFibre
import GinibreProducts.Ribbon.MarkedFlagIsoUniqueness

/-!
# Unique presentation charts on the original matching fibres

An original matching over an actual marked class has a unique chart to
the selected representative. Adding that chart therefore changes no
cardinality and introduces no automorphism factor.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.TracePositiveClassFibre
noncomputable section

attribute [local instance] Classical.propDecidable

def representative {s h : ℕ} (q : ClassIndex s h) :
    ActualMapClass.MarkedMap q.1.val s (q.1.val - h) :=
  Tails.ActualMapProjection.ofPresentation
    (Tails.ActualMapSurjection.presentationRepresentative q.2)

variable {s K h : ℕ} {n : Fin s → ℕ}
    (hs : 0 < s) (hK : 0 < K) (hn : ∀ j, 0 < n j) (hh : 0 < h)

/-- A chart preserves the moved original raw flag at each trace index. -/
abbrev CoreChart (A : Matching K n h) (q : ClassIndex s h) :=
  FlagIso.MarkedIso (reduction hs hK hn hh A).reduced.map (representative q).map
    ((reduction hs hK hn hh A).mark hK hn) (representative q).marks

theorem coreChart_subsingleton (A : Matching K n h) (q : ClassIndex s h) :
    Subsingleton (CoreChart hs hK hn hh A q) :=
  FlagIso.markedIso_subsingleton
    ((reduction hs hK hn hh A).reduced.map.system_connected_of_toMultigraph_connected
      (reduction hs hK hn hh A).connected)
    hs _ _

theorem classIndex_eq_iff_coreChart (A : Matching K n h) (q : ClassIndex s h) :
    classIndex hs hK hn hh A = q ↔
      (reduction hs hK hn hh A).edgeCount = q.1.val ∧
        Nonempty (CoreChart hs hK hn hh A q) := by
  constructor
  · intro hq
    subst q
    obtain ⟨e, he⟩ := standardMap_chart hs hK hn hh A
    have hclass :
        (Quotient.mk (ActualMapClass.isomorphismSetoid
          (reduction hs hK hn hh A).edgeCount s
          ((reduction hs hK hn hh A).edgeCount - h))
          (standardMap hs hK hn hh A) :
          ActualMapClass.Classes (reduction hs hK hn hh A).edgeCount s
            ((reduction hs hK hn hh A).edgeCount - h)) =
        Quotient.mk _ (representative (classIndex hs hK hn hh A)) :=
      (Tails.ActualMapSurjection.presentationRepresentative_spec
        (classIndex hs hK hn hh A).2).symm
    let d := ActualMapClass.chartFromClassEq hclass
    refine ⟨rfl, ⟨⟨e.trans d.val, ?_⟩⟩⟩
    intro j
    change d.val.equiv (e.equiv ((reduction hs hK hn hh A).mark hK hn j)) = _
    rw [he j]
    exact d.property j
  · rintro ⟨hE, ⟨e⟩⟩
    rcases q with ⟨⟨E, hErange⟩, q⟩
    change (reduction hs hK hn hh A).edgeCount = E at hE
    subst E
    obtain ⟨d, hd⟩ := standardMap_chart hs hK hn hh A
    have hiso : ActualMapClass.Isomorphic (standardMap hs hK hn hh A)
        (representative ⟨⟨(reduction hs hK hn hh A).edgeCount, hErange⟩, q⟩) := by
      refine ⟨d.symm.trans e.val, ?_⟩
      intro j
      change e.val.equiv (d.equiv.symm ((standardMap hs hK hn hh A).marks j)) = _
      have hj : d.equiv.symm ((standardMap hs hK hn hh A).marks j) =
          (reduction hs hK hn hh A).mark hK hn j := by
        rw [← hd j, Equiv.symm_apply_apply]
      rw [hj]
      exact e.property j
    have hclass :
        (Quotient.mk _ (standardMap hs hK hn hh A) :
          ActualMapClass.Classes (reduction hs hK hn hh A).edgeCount s
            ((reduction hs hK hn hh A).edgeCount - h)) = q :=
      (Quotient.sound hiso).trans
        (Tails.ActualMapSurjection.presentationRepresentative_spec q)
    exact congrArg
      (fun z : ActualMapClass.Classes (reduction hs hK hn hh A).edgeCount s
          ((reduction hs hK hn hh A).edgeCount - h) =>
        (⟨⟨(reduction hs hK hn hh A).edgeCount, hErange⟩, z⟩ : ClassIndex s h)) hclass

/-- The representative chart is data, but rigidity gives exactly one
such datum for each original matching in this class. -/
structure PresentedMatching (q : ClassIndex s h) where
  original : Matching K n h
  edge_count : (reduction hs hK hn hh original).edgeCount = q.1.val
  chart : CoreChart hs hK hn hh original q

theorem PresentedMatching.ext {q : ClassIndex s h}
    (A B : PresentedMatching hs hK hn hh q) (heq : A.original = B.original) : A = B := by
  cases A with
  | mk a ha ca =>
    cases B with
    | mk b hb cb =>
      cases heq
      have hc : ca = cb := (coreChart_subsingleton hs hK hn hh a q).elim _ _
      cases hc
      rfl

instance (q : ClassIndex s h) : Finite (PresentedMatching hs hK hn hh q) :=
  Finite.of_injective PresentedMatching.original
    (fun _ _ h => PresentedMatching.ext hs hK hn hh _ _ h)

instance (q : ClassIndex s h) : Fintype (PresentedMatching hs hK hn hh q) :=
  Fintype.ofFinite _

/-- Both inverse maps retain the exact original matching. -/
def presentedMatchingEquiv (q : ClassIndex s h) :
    Fibre hs hK hn hh q ≃ PresentedMatching hs hK hn hh q where
  toFun A :=
    let hA := (classIndex_eq_iff_coreChart hs hK hn hh A.val q).mp A.property
    ⟨A.val, hA.1, Classical.choice hA.2⟩
  invFun A := ⟨A.original,
    (classIndex_eq_iff_coreChart hs hK hn hh A.original q).mpr
      ⟨A.edge_count, ⟨A.chart⟩⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv A := PresentedMatching.ext hs hK hn hh _ A rfl

theorem card_fibre_eq_card_presented (q : ClassIndex s h) :
    Nat.card (Fibre hs hK hn hh q) =
      Nat.card (PresentedMatching hs hK hn hh q) :=
  Nat.card_congr (presentedMatchingEquiv hs hK hn hh q)

end
end GinibreProducts.Ribbon.TracePositiveClassFibre
