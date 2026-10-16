import GinibreProducts.Ribbon.SuppressionSideOwner

/-!
# Original side ownership under actual suppression comparisons

The original and terminal charts commute with the same surviving flag
inclusions. Their canonical first-arrival owners therefore commute as well.
The quotient conclusion uses the actual side transports of those histories.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace FlagIso

variable {α β : Type*} {M : FlagMap α} {N : FlagMap β}

/-- A role-preserving chart acts on the actual start occurrences. -/
def orientedStartEquiv (e : FlagIso M N) (O : FaceOrientation M) (Q : FaceOrientation N)
    (hO : ∀ f, Q.endpoint (e.equiv f) = O.endpoint f) : O.StartFlag ≃ Q.StartFlag where
  toFun f := ⟨e.equiv f.val, (hO f.val).trans f.property⟩
  invFun f := ⟨e.equiv.symm f.val, by
    rw [← hO (e.equiv.symm f.val), e.equiv.apply_symm_apply]
    exact f.property⟩
  left_inv f := Subtype.ext (e.equiv.symm_apply_apply f.val)
  right_inv f := Subtype.ext (e.equiv.apply_symm_apply f.val)

theorem orientedStartEquiv_boundaryStep (e : FlagIso M N)
    (O : FaceOrientation M) (Q : FaceOrientation N)
    (hO : ∀ f, Q.endpoint (e.equiv f) = O.endpoint f) (f : O.StartFlag) :
    e.orientedStartEquiv O Q hO (O.boundaryStep f) =
      Q.boundaryStep (e.orientedStartEquiv O Q hO f) := by
  apply Subtype.ext
  change e.equiv (M.r1 (M.r0 f.val)) = N.r1 (N.r0 (e.equiv f.val))
  rw [e.map1, e.map0]

/-- Following-side ownership is natural on the actual corner occurrences. -/
theorem sideEquiv_cornerFollowingSide (e : FlagIso M N)
    (O : FaceOrientation M) (Q : FaceOrientation N)
    (hO : ∀ f, Q.endpoint (e.equiv f) = O.endpoint f) (c : M.Corner) :
    e.sideEquiv (O.cornerFollowingSideEquiv c) =
      Q.cornerFollowingSideEquiv (e.cornerEquiv c) := by
  induction c using Quotient.inductionOn with
  | h f =>
    change Quotient.mk N.sideSetoid
        (e.equiv (InvolutionPairColoring.start M.r1 O.endpoint f)) =
      Quotient.mk N.sideSetoid
        (InvolutionPairColoring.start N.r1 Q.endpoint (e.equiv f))
    unfold InvolutionPairColoring.start
    rw [hO f]
    cases O.endpoint f <;> simp [e.map1]

end FlagIso

namespace FirstReturn.Arrival

/-- An actual conjugating chart transports every skipped original step. -/
theorem map_conjugate {α β : Type*} {p : α → α} {q : β → β}
    {A : Set α} {B : Set β} (e : α ≃ β)
    (hstep : ∀ x, e (p x) = q (e x))
    (hset : ∀ x, x ∈ A ↔ e x ∈ B) {x y : α} (h : Arrival p A x y) :
    Arrival q B (e x) (e y) := by
  induction h with
  | here x hx => exact .here (e x) ((hset x).mp hx)
  | advance x hx tail ih =>
    apply Arrival.advance (e x) (fun hin => hx ((hset x).mpr hin))
    rw [← hstep x]
    exact ih

end FirstReturn.Arrival

namespace RibbonSuppressionTransport

variable {F G H J : FiniteOrientedRibbon}

/-- Endpoint preservation of the terminal comparison follows from the
original chart and the commuting actual surviving flag inclusions. -/
theorem endpoint_naturality_of_inclusion (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport G J) (e : FlagIso F.map G.map)
    (d : FlagIso H.map J.map)
    (hO : ∀ f, G.orientation.endpoint (e.equiv f) = F.orientation.endpoint f)
    (hinc : ∀ f, e.equiv (t.inclusion f) = u.inclusion (d.equiv f)) (f : H.Flag) :
    J.orientation.endpoint (d.equiv f) = H.orientation.endpoint f := by
  calc
    J.orientation.endpoint (d.equiv f) = G.orientation.endpoint (u.inclusion (d.equiv f)) :=
      u.orientation (d.equiv f)
    _ = G.orientation.endpoint (e.equiv (t.inclusion f)) := congrArg _ (hinc f).symm
    _ = F.orientation.endpoint (t.inclusion f) := hO (t.inclusion f)
    _ = H.orientation.endpoint f := (t.orientation f).symm

/-- Canonical ordered-chain ownership is independent of the comparison chart. -/
theorem sideOwner_naturality (t : RibbonSuppressionTransport F H)
    (u : RibbonSuppressionTransport G J) (ht : t.EveryStartArrives)
    (hu : u.EveryStartArrives) (e : FlagIso F.map G.map) (d : FlagIso H.map J.map)
    (hO : ∀ f, G.orientation.endpoint (e.equiv f) = F.orientation.endpoint f)
    (hinc : ∀ f, e.equiv (t.inclusion f) = u.inclusion (d.equiv f))
    (f : F.orientation.StartFlag) :
    d.equiv (t.sideOwner ht f).val =
      (u.sideOwner hu (e.orientedStartEquiv F.orientation G.orientation hO f)).val := by
  let E := e.orientedStartEquiv F.orientation G.orientation hO
  let hD := t.endpoint_naturality_of_inclusion u e d hO hinc
  let D := d.orientedStartEquiv H.orientation J.orientation hD
  have hstart (g : H.orientation.StartFlag) :
      E (t.startFlagEmbedding g) = u.startFlagEmbedding (D g) := by
    apply Subtype.ext
    exact hinc g.val
  have hset (x : F.orientation.StartFlag) :
      x ∈ Set.range t.startFlagEmbedding ↔ E x ∈ Set.range u.startFlagEmbedding := by
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨D g, (hstart g).symm⟩
    · rintro ⟨g, hg⟩
      refine ⟨D.symm g, E.injective ?_⟩
      rw [hstart, D.apply_symm_apply, hg]
  have hE (x : F.orientation.StartFlag) :
      E (F.orientation.boundaryStep x) = G.orientation.boundaryStep (E x) :=
    e.orientedStartEquiv_boundaryStep F.orientation G.orientation hO x
  have hDstep (x : H.orientation.StartFlag) :
      D (H.orientation.boundaryStep x) = J.orientation.boundaryStep (D x) :=
    d.orientedStartEquiv_boundaryStep H.orientation J.orientation hD x
  have ha := (t.sideOwner_eq_iff ht f (t.sideOwner ht f)).mp rfl
  have hb := ha.map_conjugate E hE hset
  rw [hE, hstart, hDstep] at hb
  have heq : u.sideOwner hu (E f) = D (t.sideOwner ht f) :=
    (u.sideOwner_eq_iff hu (E f) (D (t.sideOwner ht f))).mpr hb
  exact (congrArg Subtype.val heq).symm

/-- The literal quotient side transports of two actual histories commute
with their original and terminal charts. No side-count or owner premise is supplied. -/
theorem IsSuppression.sides_naturality
    {t : RibbonSuppressionTransport F H} {u : RibbonSuppressionTransport G J}
    (ht : t.IsSuppression) (hu : u.IsSuppression)
    (e : FlagIso F.map G.map) (d : FlagIso H.map J.map)
    (hO : ∀ f, G.orientation.endpoint (e.equiv f) = F.orientation.endpoint f)
    (hinc : ∀ f, e.equiv (t.inclusion f) = u.inclusion (d.equiv f)) (s : F.map.Side) :
    d.sideEquiv (t.sides s) = u.sides (e.sideEquiv s) := by
  obtain ⟨f, rfl⟩ := F.orientation.sideStartEquiv.symm.surjective s
  let f' := e.orientedStartEquiv F.orientation G.orientation hO f
  change d.sideEquiv (t.sides (Quotient.mk F.map.sideSetoid f.val)) =
    u.sides (Quotient.mk G.map.sideSetoid f'.val)
  rw [ht.sides_eq_sideOwner ht.everyStartArrives f,
    hu.sides_eq_sideOwner hu.everyStartArrives f']
  exact congrArg (Quotient.mk J.map.sideSetoid)
    (t.sideOwner_naturality u ht.everyStartArrives hu.everyStartArrives e d hO hinc f)

end RibbonSuppressionTransport
end
end GinibreProducts.Ribbon
