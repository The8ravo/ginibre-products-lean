import GinibreProducts.Ribbon.Flags
import GinibreProducts.Ribbon.Multigraph

/-! The finite multigraph underlying a flag map. Incidences are the
`r2`-pairs, so loops retain two distinct incidences. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

/-- A family of permutations that generate the flag connectivity relation. -/
structure PermutationSystem (Index : Type*) (Flag : Type*) where
  generator : Index → Equiv.Perm Flag

namespace PermutationSystem

variable {Index Flag Other : Type*}

/-- One generator step. -/
def Step (S : PermutationSystem Index Flag) (x y : Flag) : Prop :=
  ∃ i, S.generator i x = y

/-- Flags in the same generated orbit. -/
def Connected (S : PermutationSystem Index Flag) : Flag → Flag → Prop :=
  Relation.EqvGen S.Step

/-- The connected-component equivalence relation. -/
def orbitSetoid (S : PermutationSystem Index Flag) : Setoid Flag :=
  Relation.EqvGen.setoid S.Step

/-- Every pair of flags belongs to one generated orbit. -/
def IsConnected (S : PermutationSystem Index Flag) : Prop :=
  ∀ x y, S.Connected x y

variable (S : PermutationSystem Index Flag)

@[refl] theorem connected_refl (x : Flag) : S.Connected x x :=
  Relation.EqvGen.refl x

theorem connected_symm {x y : Flag} (h : S.Connected x y) : S.Connected y x :=
  Relation.EqvGen.symm x y h

theorem connected_trans {x y z : Flag} (hxy : S.Connected x y)
    (hyz : S.Connected y z) : S.Connected x z :=
  Relation.EqvGen.trans x y z hxy hyz

theorem connected_generator (i : Index) (x : Flag) :
    S.Connected x (S.generator i x) :=
  Relation.EqvGen.rel x _ ⟨i, rfl⟩

/-- A function commuting with generators preserves generated components. -/
theorem connected_map (T : PermutationSystem Index Other) (f : Flag → Other)
    (hf : ∀ i x, f (S.generator i x) = T.generator i (f x))
    {x y : Flag} (h : S.Connected x y) : T.Connected (f x) (f y) := by
  letI : IsEquiv Other T.Connected := T.orbitSetoid.iseqv.isEquiv
  refine Relation.EqvGen.eqvGen_le (r := S.Step)
    (r' := Function.onFun T.Connected f) ?_ h
  rintro a _ ⟨i, rfl⟩
  exact Relation.EqvGen.rel _ _ ⟨i, (hf i a).symm⟩

/-- Agreement of two commuting functions propagates along a generated orbit. -/
theorem agreement_iff_of_connected (T : PermutationSystem Index Other)
    (f g : Flag → Other)
    (hf : ∀ i x, f (S.generator i x) = T.generator i (f x))
    (hg : ∀ i x, g (S.generator i x) = T.generator i (g x))
    {x y : Flag} (h : S.Connected x y) : f x = g x ↔ f y = g y := by
  induction h with
  | rel x y h =>
      rcases h with ⟨i, rfl⟩
      simp only [hf, hg, (T.generator i).injective.eq_iff]
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ hxy hyz => exact hxy.trans hyz

/-- On a connected system, commuting functions are determined by one value. -/
theorem hom_ext (hS : S.IsConnected) (T : PermutationSystem Index Other)
    (f g : Flag → Other)
    (hf : ∀ i x, f (S.generator i x) = T.generator i (f x))
    (hg : ∀ i x, g (S.generator i x) = T.generator i (g x))
    (x : Flag) (hx : f x = g x) : f = g := by
  funext y
  exact (S.agreement_iff_of_connected T f g hf hg (hS x y)).mp hx

/-- An automorphism fixing one flag of a connected system fixes every flag. -/
theorem automorphism_eq_refl_of_fixed (hS : S.IsConnected)
    (e : Equiv.Perm Flag)
    (he : ∀ i x, e (S.generator i x) = S.generator i (e x))
    (x : Flag) (hx : e x = x) : e = Equiv.refl Flag :=
  Equiv.coe_fn_injective (S.hom_ext hS S e id he (fun _ _ => rfl) x hx)

end PermutationSystem

end GinibreProducts.Ribbon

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
  letI : Std.Symm G.Adjacent := ⟨fun _ _ => adjacent_symm G⟩
  change Relation.ReflTransGen G.Adjacent w v
  exact Std.Symm.symm _ _ h

/-- A flag path projects to a path in the actual incidence graph. -/
theorem toMultigraph_reachable_of_flag_connected {f g : α₀}
    (h : M₀.system.Connected f g) :
    M₀.toMultigraph.Reachable
      (Quotient.mk M₀.vertexSetoid f) (Quotient.mk M₀.vertexSetoid g) := by
  let G := M₀.toMultigraph
  let vertex := Quotient.mk M₀.vertexSetoid
  letI : IsEquiv α₀ (Function.onFun G.Reachable vertex) :=
    { refl := fun _ => .refl
      symm := fun _ _ => reachable_symm G
      trans := fun _ _ _ => Relation.ReflTransGen.trans }
  refine Relation.EqvGen.eqvGen_le (r := M₀.system.Step)
    (r' := Function.onFun G.Reachable vertex) ?_ h
  rintro a _ ⟨i, rfl⟩
  refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) i
  · exact .single ⟨Quotient.mk M₀.halfedgeSetoid a, rfl, rfl⟩
  · exact Eq.mp (congrArg (G.Reachable (vertex a)) (Quotient.sound (M₀.vertex_r1 a))) .refl
  · exact Eq.mp (congrArg (G.Reachable (vertex a)) (Quotient.sound (M₀.vertex_r2 a))) .refl

/-- A nonempty connected flag map has a connected incidence multigraph. -/
theorem toMultigraph_connected [Nonempty α₀] (hM : M₀.system.IsConnected) :
    M₀.toMultigraph.Connected := by
  refine ⟨Nonempty.map (Quotient.mk M₀.vertexSetoid) ‹Nonempty α₀›, ?_⟩
  intro v w
  obtain ⟨f, rfl⟩ := Quotient.exists_rep v
  obtain ⟨g, rfl⟩ := Quotient.exists_rep w
  exact M₀.toMultigraph_reachable_of_flag_connected (hM f g)

section Connectivity

variable {α : Type*} (M : FlagMap α)

/-- Moving around a vertex stays inside one full flag component. -/
theorem connected_of_vertexSetoid {f g : α} (h : M.vertexSetoid f g) :
    M.system.Connected f g := by
  refine Relation.EqvGen.mono
    (r := fun a b => M.r1 a = b ∨ M.r2 a = b) (p := M.system.Step) ?_ f g h
  rintro a _ (rfl | rfl)
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- The full flag component containing a vertex. -/
private def vertexComponent : M.Vertex → Quotient M.system.orbitSetoid :=
  Quotient.lift (fun f => Quotient.mk M.system.orbitSetoid f) (by
    intro f g h
    exact Quotient.sound (M.connected_of_vertexSetoid h))

private theorem vertexComponent_adjacent {v w : M₀.toMultigraph.Vertex}
    (h : M₀.toMultigraph.Adjacent v w) :
    M₀.vertexComponent v = M₀.vertexComponent w := by
  rcases h with ⟨d, hd, hd'⟩
  obtain ⟨f, rfl⟩ := Quotient.exists_rep d
  change Quotient.mk M₀.vertexSetoid f = v at hd
  change Quotient.mk M₀.vertexSetoid (M₀.r0 f) = w at hd'
  subst v w
  exact Quotient.sound (M₀.system.connected_generator 0 f)

/-- A connected actual incidence graph has one full flag component. -/
theorem system_connected_of_toMultigraph_connected
    (hM : M₀.toMultigraph.Connected) : M₀.system.IsConnected := by
  intro f g
  apply Quotient.exact (s := M₀.system.orbitSetoid)
  have h := Relation.ReflTransGen.lift (p := Eq) M₀.vertexComponent
    (fun _ _ => M₀.vertexComponent_adjacent) _ _ (hM.2
      (Quotient.mk M₀.vertexSetoid f) (Quotient.mk M₀.vertexSetoid g))
  change M₀.vertexComponent (Quotient.mk M₀.vertexSetoid f) =
    M₀.vertexComponent (Quotient.mk M₀.vertexSetoid g)
  simpa only [Function.onFun, Relation.reflTransGen_eq_self] using h

end Connectivity

end GinibreProducts.Ribbon.FlagMap
