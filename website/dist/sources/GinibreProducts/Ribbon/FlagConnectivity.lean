import GinibreProducts.Ribbon.FlagMultigraph

/-! Connectivity of the incidence multigraph detects full flag connectivity. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type*} (M : FlagMap α)

/-- Moving around a vertex stays inside one full flag component. -/
theorem connected_of_vertexSetoid {f g : α} (h : M.vertexSetoid f g) :
    M.system.Connected f g := by
  change Relation.EqvGen (fun a b => M.r1 a = b ∨ M.r2 a = b) f g at h
  induction h with
  | rel f g h =>
      rcases h with rfl | rfl
      · exact M.system.connected_generator 1 f
      · exact M.system.connected_generator 2 f
  | refl f => exact M.system.connected_refl f
  | symm f g _ ih => exact M.system.connected_symm ih
  | trans f g h _ _ hfg hgh => exact M.system.connected_trans hfg hgh

/-- The full flag component containing a vertex. -/
private def vertexComponent : M.Vertex → Quotient M.system.orbitSetoid :=
  Quotient.lift (fun f => Quotient.mk M.system.orbitSetoid f) (by
    intro f g h
    exact Quotient.sound (M.connected_of_vertexSetoid h))

variable {α₀ : Type} (M₀ : FlagMap α₀) [Fintype α₀]

private theorem vertexComponent_adjacent {v w : M₀.toMultigraph.Vertex}
    (h : M₀.toMultigraph.Adjacent v w) :
    M₀.vertexComponent v = M₀.vertexComponent w := by
  rcases h with ⟨d, hd, hd'⟩
  obtain ⟨f, rfl⟩ := Quotient.exists_rep d
  change Quotient.mk M₀.vertexSetoid f = v at hd
  change Quotient.mk M₀.vertexSetoid (M₀.r0 f) = w at hd'
  calc
    M₀.vertexComponent v = M₀.vertexComponent (Quotient.mk M₀.vertexSetoid f) :=
      (congrArg M₀.vertexComponent hd).symm
    _ = M₀.vertexComponent (Quotient.mk M₀.vertexSetoid (M₀.r0 f)) := by
      change Quotient.mk M₀.system.orbitSetoid f =
        Quotient.mk M₀.system.orbitSetoid (M₀.r0 f)
      exact Quotient.sound (M₀.system.connected_generator 0 f)
    _ = M₀.vertexComponent w := congrArg M₀.vertexComponent hd'

private theorem vertexComponent_reachable {v w : M₀.toMultigraph.Vertex}
    (h : M₀.toMultigraph.Reachable v w) :
    M₀.vertexComponent v = M₀.vertexComponent w := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (M₀.vertexComponent_adjacent hstep)

/-- A connected actual incidence graph has one full flag component. -/
theorem system_connected_of_toMultigraph_connected
    (hM : M₀.toMultigraph.Connected) : M₀.system.IsConnected := by
  intro f g
  have hcomp : Quotient.mk M₀.system.orbitSetoid f =
      Quotient.mk M₀.system.orbitSetoid g :=
    M₀.vertexComponent_reachable
      (hM.2 (Quotient.mk M₀.vertexSetoid f) (Quotient.mk M₀.vertexSetoid g))
  exact Quotient.exact hcomp

theorem toMultigraph_connected_iff [Nonempty α₀] :
    M₀.toMultigraph.Connected ↔ M₀.system.IsConnected :=
  ⟨M₀.system_connected_of_toMultigraph_connected, M₀.toMultigraph_connected⟩

end GinibreProducts.Ribbon.FlagMap
