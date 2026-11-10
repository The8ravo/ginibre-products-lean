import GinibreProducts.Ribbon.FlagMultigraph

/-! Connectivity of the incidence multigraph detects full flag connectivity. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap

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

variable {α₀ : Type} (M₀ : FlagMap α₀) [Fintype α₀]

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

theorem toMultigraph_connected_iff [Nonempty α₀] :
    M₀.toMultigraph.Connected ↔ M₀.system.IsConnected :=
  ⟨M₀.system_connected_of_toMultigraph_connected, M₀.toMultigraph_connected⟩

end GinibreProducts.Ribbon.FlagMap
