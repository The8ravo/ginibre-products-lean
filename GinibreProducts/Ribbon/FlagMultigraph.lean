import GinibreProducts.Ribbon.Flags
import GinibreProducts.Ribbon.FlagOrbits
import GinibreProducts.Ribbon.Multigraph

/-! The finite multigraph underlying a flag map. Incidences are the
`r2`-pairs, so loops retain two distinct incidences. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type*} (M : FlagMap α)

/-- The full flag-connectivity system. -/
def system : PermutationSystem (Fin 3) α where
  generator := Fin.cases M.r0 (Fin.cases M.r1 (fun _ => M.r2))

/-- An automorphism preserving all strip and polygon incidence data is
determined by one flag in a connected object. -/
theorem automorphism_eq_refl_of_fixed (hM : M.system.IsConnected)
    (e : Equiv.Perm α)
    (h0 : ∀ f, e (M.r0 f) = M.r0 (e f))
    (h1 : ∀ f, e (M.r1 f) = M.r1 (e f))
    (h2 : ∀ f, e (M.r2 f) = M.r2 (e f))
    (f : α) (hf : e f = f) : e = Equiv.refl α := by
  apply M.system.automorphism_eq_refl_of_fixed hM e ?_ f hf
  intro i
  exact Fin.cases h0 (Fin.cases h1 (fun _ => h2)) i

variable {α₀ : Type} (M₀ : FlagMap α₀) [Fintype α₀]

/-- The finite graph obtained from the actual flag quotient incidences. -/
noncomputable def toMultigraph : FiniteMultigraph where
  Vertex := M₀.Vertex
  Dart := M₀.Halfedge
  vertexFintype := by classical exact Quotient.fintype M₀.vertexSetoid
  dartFintype := by classical exact Quotient.fintype M₀.halfedgeSetoid
  vertexDecidableEq := Classical.decEq _
  dartDecidableEq := Classical.decEq _
  edgeFlip := M₀.halfedgeFlip
  involutive := M₀.halfedgeFlip_involutive
  fixedpointfree := M₀.halfedgeFlip_free
  vertex := M₀.halfedgeVertex

@[simp] theorem toMultigraph_vertex (f : α₀) :
    M₀.toMultigraph.vertex (Quotient.mk M₀.halfedgeSetoid f) =
      Quotient.mk M₀.vertexSetoid f := rfl

@[simp] theorem toMultigraph_flip (f : α₀) :
    M₀.toMultigraph.edgeFlip (Quotient.mk M₀.halfedgeSetoid f) =
      Quotient.mk M₀.halfedgeSetoid (M₀.r0 f) := rfl

omit [Fintype α₀] in
theorem halfedgeEdge_flip (d : M₀.Halfedge) :
    M₀.halfedgeEdge (M₀.halfedgeFlip d) = M₀.halfedgeEdge d := by
  induction d using Quotient.inductionOn with
  | h f => exact M₀.halfedge_r0_same_edge f

/-- Taking strip-edge orbits directly, or first forming half-edges and
then forgetting their endpoint, gives the same edge set. -/
noncomputable def edgeEquiv : M₀.Edge ≃ M₀.toMultigraph.Edge where
  toFun := Quotient.lift
    (fun f => M₀.toMultigraph.edge (Quotient.mk M₀.halfedgeSetoid f)) (by
      intro f g h
      change Relation.EqvGen (fun f g => M₀.r0 f = g ∨ M₀.r2 f = g) f g at h
      induction h with
      | rel f g h =>
          rcases h with rfl | rfl
          · exact (M₀.toMultigraph.edge_flip
              (Quotient.mk M₀.halfedgeSetoid f)).symm
          · apply congrArg M₀.toMultigraph.edge
            exact Quotient.sound (Or.inr rfl)
      | refl f => rfl
      | symm f g _ ih => exact ih.symm
      | trans f g h _ _ hfg hgh => exact hfg.trans hgh)
  invFun := Quotient.lift M₀.halfedgeEdge (by
    intro d e h
    change d = e ∨ M₀.toMultigraph.edgeFlip d = e at h
    rcases h with rfl | rfl
    · rfl
    · exact (M₀.halfedgeEdge_flip d).symm)
  left_inv e := by
    induction e using Quotient.inductionOn with
    | h f => rfl
  right_inv e := by
    induction e using Quotient.inductionOn with
    | h d =>
      induction d using Quotient.inductionOn with
      | h f => rfl

theorem natCard_edge_eq_edgeCount :
    Nat.card M₀.Edge = M₀.toMultigraph.edgeCount := by
  calc
    Nat.card M₀.Edge = Nat.card M₀.toMultigraph.Edge := Nat.card_congr M₀.edgeEquiv
    _ = M₀.toMultigraph.edgeCount := by rw [Nat.card_eq_fintype_card]; rfl

private theorem adjacent_symm (G : FiniteMultigraph) {v w : G.Vertex}
    (h : G.Adjacent v w) : G.Adjacent w v := by
  rcases h with ⟨d, hd, hd'⟩
  exact ⟨G.edgeFlip d, hd', by simpa only [G.involutive d] using hd⟩

private theorem reachable_symm (G : FiniteMultigraph) {v w : G.Vertex}
    (h : G.Reachable v w) : G.Reachable w v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h hstep ih =>
      exact (Relation.ReflTransGen.single (adjacent_symm G hstep)).trans ih

/-- A flag path projects to a path in the actual incidence graph. -/
theorem toMultigraph_reachable_of_flag_connected {f g : α₀}
    (h : M₀.system.Connected f g) :
    M₀.toMultigraph.Reachable
      (Quotient.mk M₀.vertexSetoid f) (Quotient.mk M₀.vertexSetoid g) := by
  change Relation.EqvGen M₀.system.Step f g at h
  induction h with
  | rel f g h =>
      rcases h with ⟨i, rfl⟩
      refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) i
      · exact Relation.ReflTransGen.single
          ⟨Quotient.mk M₀.halfedgeSetoid f, rfl, rfl⟩
      · have heq : Quotient.mk M₀.vertexSetoid f =
            Quotient.mk M₀.vertexSetoid (M₀.r1 f) :=
          Quotient.sound (M₀.vertex_r1 f)
        change M₀.toMultigraph.Reachable (Quotient.mk M₀.vertexSetoid f)
          (Quotient.mk M₀.vertexSetoid (M₀.r1 f))
        exact Eq.mp (congrArg (fun v : M₀.Vertex => M₀.toMultigraph.Reachable
          (Quotient.mk M₀.vertexSetoid f) v) heq) Relation.ReflTransGen.refl
      · have heq : Quotient.mk M₀.vertexSetoid f =
            Quotient.mk M₀.vertexSetoid (M₀.r2 f) :=
          Quotient.sound (M₀.vertex_r2 f)
        change M₀.toMultigraph.Reachable (Quotient.mk M₀.vertexSetoid f)
          (Quotient.mk M₀.vertexSetoid (M₀.r2 f))
        exact Eq.mp (congrArg (fun v : M₀.Vertex => M₀.toMultigraph.Reachable
          (Quotient.mk M₀.vertexSetoid f) v) heq) Relation.ReflTransGen.refl
  | refl f => exact Relation.ReflTransGen.refl
  | symm f g _ ih => exact reachable_symm _ ih
  | trans f g h _ _ hfg hgh => exact hfg.trans hgh

/-- A nonempty connected flag map has a connected incidence multigraph. -/
theorem toMultigraph_connected [Nonempty α₀] (hM : M₀.system.IsConnected) :
    M₀.toMultigraph.Connected := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f⟩ := ‹Nonempty α₀›
    exact ⟨Quotient.mk M₀.vertexSetoid f⟩
  · intro v w
    induction v using Quotient.inductionOn with
    | h f =>
      induction w using Quotient.inductionOn with
      | h g => exact M₀.toMultigraph_reachable_of_flag_connected (hM f g)

/-- The connected multigraph inequality applies to the actual flag model. -/
theorem toMultigraph_defect_ge_neg_one [Nonempty α₀]
    (hM : M₀.system.IsConnected) : -1 ≤ M₀.toMultigraph.defect :=
  M₀.toMultigraph.defect_ge_neg_one (M₀.toMultigraph_connected hM)

end GinibreProducts.Ribbon.FlagMap

namespace GinibreProducts.Ribbon.SignedPairing

variable {α : Type*} (P : SignedPairing α) (next : Equiv.Perm α)

/-- Preserving a polygon side and its face orientation fixes its starting
flag. Endpoint occurrences, rather than supporting vertices, carry the mark. -/
theorem fixed_of_side_and_orientation (e : Equiv.Perm P.Flag) (f : P.Flag)
    (hside : (P.flagMap next).sideSetoid (e f) f)
    (horient : (e f).2 = f.2) : e f = f := by
  apply Prod.ext
  · change e f = f ∨ P.along (e f) = f at hside
    rcases hside with hside | hside
    · exact congrArg Prod.fst hside
    · have hfirst := congrArg Prod.fst hside
      change (e f).1 = f.1 at hfirst
      exact hfirst
  · exact horient

/-- A connected marked-side map has no nontrivial automorphism preserving
the face orientation. All preservation requirements are explicit. -/
theorem automorphism_eq_refl_of_marked_side
    (hconn : (P.flagMap next).system.IsConnected)
    (e : Equiv.Perm P.Flag)
    (h0 : ∀ f, e (P.along f) = P.along (e f))
    (h1 : ∀ f, e (P.around next f) = P.around next (e f))
    (h2 : ∀ f, e (P.across f) = P.across (e f))
    (f : P.Flag) (hside : (P.flagMap next).sideSetoid (e f) f)
    (horient : (e f).2 = f.2) : e = Equiv.refl P.Flag :=
  (P.flagMap next).automorphism_eq_refl_of_fixed hconn e h0 h1 h2 f
    (P.fixed_of_side_and_orientation next e f hside horient)

end GinibreProducts.Ribbon.SignedPairing
