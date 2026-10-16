import GinibreProducts.Ribbon.PruningFirstReturn
import GinibreProducts.Ribbon.PruningCornerComponents
import GinibreProducts.Ribbon.FaceCircuits
import GinibreProducts.Ribbon.FirstArrival

/-!
# Original corners reach their retained occurrences

Every original oriented face contains a retained occurrence.  Before the
first retained occurrence, the actual deleted-side contraction equations
keep the transported corner constant.  These are the geometric inputs to
canonical first-arrival ownership.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.RibbonPruningTransport
noncomputable section

variable {F H : FiniteOrientedRibbon} (t : RibbonPruningTransport F H)

theorem corners_boundaryStep_of_deleted (hSides : t.ContractsDeletedSides)
    (f : F.orientation.StartFlag) (hf : ¬ ∃ g, t.inclusion g = f.val) :
    t.corners (Quotient.mk F.map.cornerSetoid f.val) =
      t.corners (Quotient.mk F.map.cornerSetoid (F.orientation.boundaryStep f).val) :=
  (hSides f.val hf).trans
    (congrArg t.corners (Quotient.sound (Or.inr rfl)))

/-- Face naturality supplies a retained hit on the original literal circuit.
No unproved assertion that a color period equals this circuit is used. -/
theorem exists_boundary_hit (f : F.orientation.StartFlag) :
    ∃ n : ℕ, (F.orientation.boundaryStep^[n]) f ∈ Set.range t.startFlagEmbedding := by
  let c : H.map.Corner := t.corners (Quotient.mk F.map.cornerSetoid f.val)
  let g : H.orientation.StartFlag := H.orientation.cornerStartEquiv c
  have hgc : (Quotient.mk H.map.cornerSetoid g.val : H.map.Corner) = c :=
    H.orientation.cornerStartEquiv.symm_apply_apply c
  have hface : F.map.faceSetoid f.val (t.inclusion g.val) := by
    apply Quotient.exact
    apply t.faces.injective
    calc
      t.faces (Quotient.mk F.map.faceSetoid f.val) = H.map.cornerFace c :=
        t.corner_face (Quotient.mk F.map.cornerSetoid f.val)
      _ = Quotient.mk H.map.faceSetoid g.val :=
        congrArg H.map.cornerFace hgc.symm
      _ = t.faces (Quotient.mk F.map.faceSetoid (t.inclusion g.val)) :=
        (t.face_inclusion g.val).symm
  obtain ⟨n, hn⟩ := F.orientation.boundaryStep_reaches_of_face f
    (t.startFlagEmbedding g) hface
  exact ⟨n, g, hn.symm⟩

/-- A prefix of deleted original starts has one constant transported
corner.  Its endpoint is an actual old occurrence, not a color phase. -/
theorem corners_eq_iterate_of_avoids (hSides : t.ContractsDeletedSides)
    (f : F.orientation.StartFlag) (n : ℕ)
    (havoid : ∀ i : ℕ, i < n →
      (F.orientation.boundaryStep^[i]) f ∉ Set.range t.startFlagEmbedding) :
    t.corners (Quotient.mk F.map.cornerSetoid f.val) =
      t.corners (Quotient.mk F.map.cornerSetoid
        ((F.orientation.boundaryStep^[n]) f).val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hprefix := ih (fun i hi => havoid i (by omega))
      have hdeleted : ¬ ∃ g,
          t.inclusion g = ((F.orientation.boundaryStep^[n]) f).val := by
        intro h
        exact havoid n (by omega)
          ((t.mem_range_startFlagEmbedding_iff _).mpr h)
      rw [Function.iterate_succ_apply']
      exact hprefix.trans (t.corners_boundaryStep_of_deleted hSides _ hdeleted)

/-- The transported corner is constant until the first actual retained
start.  This identifies the corner map, including a zero-length arrival. -/
theorem corners_eq_of_arrival (hSides : t.ContractsDeletedSides)
    {f g : F.orientation.StartFlag}
    (h : FirstReturn.Arrival F.orientation.boundaryStep
      (Set.range t.startFlagEmbedding) f g) :
    t.corners (Quotient.mk F.map.cornerSetoid f.val) =
      t.corners (Quotient.mk F.map.cornerSetoid g.val) := by
  induction h with
  | here => rfl
  | advance x hx _ ih =>
      have hdeleted : ¬ ∃ g, t.inclusion g = x.val := by
        intro hg
        exact hx ((t.mem_range_startFlagEmbedding_iff x).mpr hg)
      exact (t.corners_boundaryStep_of_deleted hSides x hdeleted).trans ih

/-- The canonical first arrival determines the reduced corner representative. -/
theorem corner_arrival_representation (hSides : t.ContractsDeletedSides)
    (f : F.orientation.StartFlag) :
    ∃ g : H.orientation.StartFlag,
      FirstReturn.Arrival F.orientation.boundaryStep
        (Set.range t.startFlagEmbedding) f (t.startFlagEmbedding g) ∧
      t.corners (Quotient.mk F.map.cornerSetoid f.val) =
        Quotient.mk H.map.cornerSetoid g.val := by
  obtain ⟨a, ha⟩ := FirstReturn.exists_arrival_of_hit (t.exists_boundary_hit f)
  obtain ⟨g, hg⟩ := ha.end_mem
  refine ⟨g, ?_, ?_⟩
  · rw [hg]
    exact ha
  · have hc := t.corners_eq_of_arrival hSides ha
    rw [← hg] at hc
    exact hc.trans (t.corner_inclusion g.val)

/-- The actual start representative of the contracted corner is precisely
the first retained old start reached from the original corner. -/
theorem cornerStart_arrival (hSides : t.ContractsDeletedSides)
    (f : F.orientation.StartFlag) :
    FirstReturn.Arrival F.orientation.boundaryStep
      (Set.range t.startFlagEmbedding) f
      (t.startFlagEmbedding (H.orientation.cornerStartEquiv
        (t.corners (Quotient.mk F.map.cornerSetoid f.val)))) := by
  obtain ⟨g, harr, hcorner⟩ := t.corner_arrival_representation hSides f
  have hg : H.orientation.cornerStartEquiv
      (t.corners (Quotient.mk F.map.cornerSetoid f.val)) = g :=
    (congrArg H.orientation.cornerStartEquiv hcorner).trans
      (H.orientation.cornerStartEquiv.apply_symm_apply g)
  rw [hg]
  exact harr

/-- The literal same-carrier flag isomorphism also identifies the complete
corner contraction maps.  Thus corner ownership is independent of the
actual leaf-deletion order. -/
theorem sameCarrierFlagIso_corner_transport
    {J : FiniteOrientedRibbon} (u : RibbonPruningTransport F J)
    {T : Finset F.graph.Vertex}
    (eH : FiniteMultigraph.IncidenceEquiv H.graph (F.graph.inducedGraph T))
    (eJ : FiniteMultigraph.IncidenceEquiv J.graph (F.graph.inducedGraph T))
    (hdH : ∀ h, (eH.darts h).val = t.halfedgeEmbedding h)
    (hdJ : ∀ h, (eJ.darts h).val = u.halfedgeEmbedding h)
    (ht : t.IsLeafPruning) (hu : u.IsLeafPruning)
    (hSidesT : t.ContractsDeletedSides) (hSidesU : u.ContractsDeletedSides)
    (c : F.map.Corner) :
    (t.sameCarrierFlagIso u eH eJ hdH hdJ ht hu).cornerEquiv (t.corners c) =
      u.corners c := by
  let f := F.orientation.cornerStartEquiv c
  have hfc : (Quotient.mk F.map.cornerSetoid f.val : F.map.Corner) = c :=
    F.orientation.cornerStartEquiv.symm_apply_apply c
  rw [← hfc]
  obtain ⟨g, harr, hcorner⟩ := t.corner_arrival_representation hSidesT f
  let gJ : J.orientation.StartFlag :=
    ⟨t.sameCarrierEquiv u eH eJ hdH hdJ g.val,
      (t.sameCarrierEquiv_orientation u eH eJ hdH hdJ g.val).trans g.property⟩
  have hgJ : u.startFlagEmbedding gJ = t.startFlagEmbedding g :=
    Subtype.ext (t.sameCarrierEquiv_inclusion u eH eJ hdH hdJ g.val)
  have harrU : FirstReturn.Arrival F.orientation.boundaryStep
      (Set.range u.startFlagEmbedding) f (u.startFlagEmbedding gJ) := by
    rw [hgJ, ← t.sameCarrier_start_range u eH eJ hdH hdJ]
    exact harr
  have huCorner := u.corners_eq_of_arrival hSidesU harrU
  have huFinal : u.corners (Quotient.mk F.map.cornerSetoid f.val) =
      Quotient.mk J.map.cornerSetoid gJ.val :=
    huCorner.trans (u.corner_inclusion gJ.val)
  rw [hcorner, huFinal]
  rfl

/-- Face labels commute with the same literal core isomorphism as the
corner map; no independently chosen equivalence of face sets is needed. -/
theorem sameCarrierFlagIso_face_transport
    {J : FiniteOrientedRibbon} (u : RibbonPruningTransport F J)
    {T : Finset F.graph.Vertex}
    (eH : FiniteMultigraph.IncidenceEquiv H.graph (F.graph.inducedGraph T))
    (eJ : FiniteMultigraph.IncidenceEquiv J.graph (F.graph.inducedGraph T))
    (hdH : ∀ h, (eH.darts h).val = t.halfedgeEmbedding h)
    (hdJ : ∀ h, (eJ.darts h).val = u.halfedgeEmbedding h)
    (ht : t.IsLeafPruning) (hu : u.IsLeafPruning)
    (hSidesT : t.ContractsDeletedSides) (hSidesU : u.ContractsDeletedSides)
    (r : F.map.Face) :
    (t.sameCarrierFlagIso u eH eJ hdH hdJ ht hu).faceEquiv (t.faces r) =
      u.faces r := by
  induction r using Quotient.inductionOn with
  | h f =>
      let c : F.map.Corner := Quotient.mk F.map.cornerSetoid f
      let v := t.sameCarrierFlagIso u eH eJ hdH hdJ ht hu
      calc
        v.faceEquiv (t.faces (Quotient.mk F.map.faceSetoid f)) =
            v.faceEquiv (H.map.cornerFace (t.corners c)) :=
          congrArg v.faceEquiv (t.corner_face c)
        _ = J.map.cornerFace (v.cornerEquiv (t.corners c)) :=
          v.cornerFace_compat (t.corners c)
        _ = J.map.cornerFace (u.corners c) := congrArg J.map.cornerFace
          (t.sameCarrierFlagIso_corner_transport u eH eJ hdH hdJ ht hu hSidesT hSidesU c)
        _ = u.faces (Quotient.mk F.map.faceSetoid f) := (u.corner_face c).symm

end
end GinibreProducts.Ribbon.RibbonPruningTransport
