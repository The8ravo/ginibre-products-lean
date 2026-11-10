import GinibreProducts.Ribbon.PruningCornerArrival
import GinibreProducts.Ribbon.AttachedTreeFlagMap
import GinibreProducts.Ribbon.PruningCorners
import GinibreProducts.Ribbon.SuppressionSideNaturality

/-!
# Actual contracted corners under charts of two original ribbons

Original and retained charts commute with the literal surviving flag
inclusions. The actual first retained arrivals then commute as well, so the
entire corner contraction and its following-side owner are natural. No
minimum-degree, independently chosen owner, or boundary-word identity is
assumed.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonPruningTransport
noncomputable section

variable {F G H J : FiniteOrientedRibbon}

theorem endpoint_naturality_of_inclusion (t : RibbonPruningTransport F H)
    (u : RibbonPruningTransport G J) (e : FlagIso F.map G.map)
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

theorem corners_naturality_of_contractsDeletedSides
    (t : RibbonPruningTransport F H) (u : RibbonPruningTransport G J)
    (hSidesT : t.ContractsDeletedSides) (hSidesU : u.ContractsDeletedSides)
    (e : FlagIso F.map G.map) (d : FlagIso H.map J.map)
    (hO : ∀ f, G.orientation.endpoint (e.equiv f) = F.orientation.endpoint f)
    (hinc : ∀ f, e.equiv (t.inclusion f) = u.inclusion (d.equiv f)) (c : F.map.Corner) :
    d.cornerEquiv (t.corners c) = u.corners (e.cornerEquiv c) := by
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
  let f := F.orientation.cornerStartEquiv c
  have hfc : (Quotient.mk F.map.cornerSetoid f.val : F.map.Corner) = c :=
    F.orientation.cornerStartEquiv.symm_apply_apply c
  rw [← hfc]
  obtain ⟨g, harr, hcorner⟩ := t.corner_arrival_representation hSidesT f
  have harrU := harr.map_conjugate E hE hset
  rw [hstart] at harrU
  have huCorner := (u.corners_eq_of_arrival hSidesU harrU).trans (u.corner_inclusion (D g).val)
  rw [hcorner]
  change (Quotient.mk J.map.cornerSetoid (d.equiv g.val) : J.map.Corner) =
    u.corners (Quotient.mk G.map.cornerSetoid (e.equiv f.val))
  exact huCorner.symm

theorem IsLeafPruning.corners_naturality
    {t : RibbonPruningTransport F H} {u : RibbonPruningTransport G J}
    (ht : t.IsLeafPruning) (hu : u.IsLeafPruning)
    (e : FlagIso F.map G.map) (d : FlagIso H.map J.map)
    (hO : ∀ f, G.orientation.endpoint (e.equiv f) = F.orientation.endpoint f)
    (hinc : ∀ f, e.equiv (t.inclusion f) = u.inclusion (d.equiv f)) (c : F.map.Corner) :
    d.cornerEquiv (t.corners c) = u.corners (e.cornerEquiv c) :=
  t.corners_naturality_of_contractsDeletedSides u ht.contractsDeletedSides hu.contractsDeletedSides
    e d hO hinc c

theorem IsLeafPruning.assignedSide_naturality
    {t : RibbonPruningTransport F H} {u : RibbonPruningTransport G J}
    (ht : t.IsLeafPruning) (hu : u.IsLeafPruning)
    (e : FlagIso F.map G.map) (d : FlagIso H.map J.map)
    (hO : ∀ f, G.orientation.endpoint (e.equiv f) = F.orientation.endpoint f)
    (hinc : ∀ f, e.equiv (t.inclusion f) = u.inclusion (d.equiv f)) (c : F.map.Corner) :
    d.sideEquiv (t.assignedSide c) = u.assignedSide (e.cornerEquiv c) := by
  change d.sideEquiv (H.orientation.cornerFollowingSideEquiv (t.corners c)) =
    J.orientation.cornerFollowingSideEquiv (u.corners (e.cornerEquiv c))
  rw [d.sideEquiv_cornerFollowingSide H.orientation J.orientation
    (t.endpoint_naturality_of_inclusion u e d hO hinc)]
  rw [ht.corners_naturality hu e d hO hinc]

theorem IsLeafPruning.faces_naturality
    {t : RibbonPruningTransport F H} {u : RibbonPruningTransport G J}
    (ht : t.IsLeafPruning) (hu : u.IsLeafPruning)
    (e : FlagIso F.map G.map) (d : FlagIso H.map J.map)
    (hO : ∀ f, G.orientation.endpoint (e.equiv f) = F.orientation.endpoint f)
    (hinc : ∀ f, e.equiv (t.inclusion f) = u.inclusion (d.equiv f)) (r : F.map.Face) :
    d.faceEquiv (t.faces r) = u.faces (e.faceEquiv r) := by
  induction r using Quotient.inductionOn with
  | h f =>
      let c : F.map.Corner := Quotient.mk F.map.cornerSetoid f
      calc
        d.faceEquiv (t.faces (Quotient.mk F.map.faceSetoid f)) =
            d.faceEquiv (H.map.cornerFace (t.corners c)) :=
          congrArg d.faceEquiv (t.corner_face c)
        _ = J.map.cornerFace (d.cornerEquiv (t.corners c)) := d.cornerFace_compat _
        _ = J.map.cornerFace (u.corners (e.cornerEquiv c)) :=
          congrArg J.map.cornerFace (ht.corners_naturality hu e d hO hinc c)
        _ = u.faces (G.map.cornerFace (e.cornerEquiv c)) := (u.corner_face _).symm
        _ = u.faces (e.faceEquiv (F.map.cornerFace c)) :=
          congrArg u.faces (e.cornerFace_compat c).symm

end
end GinibreProducts.Ribbon.RibbonPruningTransport
