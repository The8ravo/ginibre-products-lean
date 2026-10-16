import GinibreProducts.Ribbon.FlagMultigraph

/-! Incidence fibers of literal one-valent ribbon vertices. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type} (M : FlagMap α) [Fintype α]

omit [Fintype α] in
theorem halfedge_mk_eq_iff (a b : α) :
    (Quotient.mk M.halfedgeSetoid a : M.Halfedge) =
      Quotient.mk M.halfedgeSetoid b ↔ a = b ∨ M.r2 a = b := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

omit [Fintype α] in
theorem vertex_pair_of_r1_eq_r2 {c f : α}
    (h : M.r1 c = M.r2 c) (hf : M.vertexSetoid c f) :
    f = c ∨ f = M.r2 c := by
  let P : α → Prop := fun x => x = c ∨ x = M.r2 c
  have h1 : ∀ x, P x → P (M.r1 x) := by
    intro x hx
    rcases hx with rfl | rfl
    · exact Or.inr h
    · exact Or.inl (by rw [← h, M.involutive1])
  have h2 : ∀ x, P x → P (M.r2 x) := by
    intro x hx
    rcases hx with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (M.involutive2 c)
  have hiff (p : Equiv.Perm α) (hp : Function.Involutive p)
      (hP : ∀ x, P x → P (p x)) (x : α) : P x ↔ P (p x) := by
    constructor
    · exact hP x
    · intro hx
      simpa only [hp x] using hP (p x) hx
  have horbit {x y : α} (hxy : M.vertexSetoid x y) : P x ↔ P y := by
    change Relation.EqvGen
      (fun a b => M.r1 a = b ∨ M.r2 a = b) x y at hxy
    induction hxy with
    | rel x y hxy =>
        rcases hxy with rfl | rfl
        · exact hiff M.r1 M.involutive1 h1 x
        · exact hiff M.r2 M.involutive2 h2 x
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ hxy hyz => exact hxy.trans hyz
  exact (horbit hf).mp (Or.inl rfl)

theorem degree_eq_one_of_r1_eq_r2 (c : α)
    (h : M.r1 c = M.r2 c) :
    M.toMultigraph.degree (Quotient.mk M.vertexSetoid c) = 1 := by
  classical
  have hunique : ∀ d : M.toMultigraph.Dart,
      M.toMultigraph.vertex d = Quotient.mk M.vertexSetoid c →
        d = Quotient.mk M.halfedgeSetoid c := by
    intro d
    induction d using Quotient.inductionOn with
    | h f =>
      intro hd
      change (Quotient.mk M.vertexSetoid f : M.Vertex) =
        Quotient.mk M.vertexSetoid c at hd
      have hcf : M.vertexSetoid c f :=
        M.vertexSetoid.symm (Quotient.exact hd)
      rcases M.vertex_pair_of_r1_eq_r2 h hcf with hf | hf
      · subst f
        rfl
      · subst f
        exact Quotient.sound (Or.inr (M.involutive2 c))
  have hfiber :
      (Finset.univ.filter fun d : M.toMultigraph.Dart =>
        M.toMultigraph.vertex d = Quotient.mk M.vertexSetoid c) =
      {Quotient.mk M.halfedgeSetoid c} := by
    ext d
    constructor
    · intro hd
      exact Finset.mem_singleton.mpr
        (hunique d (Finset.mem_filter.mp hd).2)
    · intro hd
      rcases Finset.mem_singleton.mp hd with rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  change (Finset.univ.filter fun d : M.toMultigraph.Dart =>
    M.toMultigraph.vertex d = Quotient.mk M.vertexSetoid c).card = 1
  rw [hfiber]
  exact Finset.card_singleton _

end GinibreProducts.Ribbon.FlagMap

