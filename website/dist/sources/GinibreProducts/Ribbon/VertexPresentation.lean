import GinibreProducts.Ribbon.Flags
import GinibreProducts.Ribbon.FlagOrbits
import GinibreProducts.Ribbon.FlagMultigraph
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

/-!
# Vertex-order presentation of a signed flag map

The rotation records the cyclic order of half-edges at vertices.  The
fixed-point-free involution pairs the half-edges into edges, and a symmetric
Boolean records whether a strip is twisted.  The two Boolean flags over each
half-edge are kept distinct until the flag-map quotients are formed.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.VertexPresentation

structure Data (Dart : Type*) where
  rotation : Equiv.Perm Dart
  partner : Equiv.Perm Dart
  partner_involutive : Function.Involutive partner
  partner_free : ∀ d, partner d ≠ d
  twist : Dart → Bool
  twist_partner : ∀ d, twist (partner d) = twist d

namespace Data

variable {Dart : Type*} (P : Data Dart)

abbrev Flag (_P : Data Dart) := Dart × Bool

/-- Traverse an edge strip. A twist switches its Boolean side. -/
def edgeMove : Equiv.Perm P.Flag where
  toFun f := (P.partner f.1, Bool.xor f.2 (P.twist f.1))
  invFun f := (P.partner f.1, Bool.xor f.2 (P.twist f.1))
  left_inv := by
    rintro ⟨d, b⟩
    change (P.partner (P.partner d),
      Bool.xor (Bool.xor b (P.twist d)) (P.twist (P.partner d))) = (d, b)
    rw [P.partner_involutive d, P.twist_partner d]
    cases b <;> cases P.twist d <;> rfl
  right_inv := by
    rintro ⟨d, b⟩
    change (P.partner (P.partner d),
      Bool.xor (Bool.xor b (P.twist d)) (P.twist (P.partner d))) = (d, b)
    rw [P.partner_involutive d, P.twist_partner d]
    cases b <;> cases P.twist d <;> rfl

/-- Cross a vertex corner in the cyclic order. -/
def cornerMove : Equiv.Perm P.Flag where
  toFun f := if f.2 then (P.rotation f.1, false) else (P.rotation.symm f.1, true)
  invFun f := if f.2 then (P.rotation f.1, false) else (P.rotation.symm f.1, true)
  left_inv := by
    rintro ⟨d, b⟩
    cases b <;> simp
  right_inv := by
    rintro ⟨d, b⟩
    cases b <;> simp

/-- Exchange the two flags over one half-edge. -/
def halfedgeMove : Equiv.Perm P.Flag where
  toFun f := (f.1, !f.2)
  invFun f := (f.1, !f.2)
  left_inv := by rintro ⟨d, b⟩; cases b <;> rfl
  right_inv := by rintro ⟨d, b⟩; cases b <;> rfl

@[simp] theorem edgeMove_apply (d : Dart) (b : Bool) :
    P.edgeMove (d, b) = (P.partner d, Bool.xor b (P.twist d)) := rfl

@[simp] theorem cornerMove_false (d : Dart) :
    P.cornerMove (d, false) = (P.rotation.symm d, true) := rfl

@[simp] theorem cornerMove_true (d : Dart) :
    P.cornerMove (d, true) = (P.rotation d, false) := rfl

@[simp] theorem halfedgeMove_apply (d : Dart) (b : Bool) :
    P.halfedgeMove (d, b) = (d, !b) := rfl

theorem edgeMove_involutive : Function.Involutive P.edgeMove :=
  P.edgeMove.left_inv

theorem cornerMove_involutive : Function.Involutive P.cornerMove :=
  P.cornerMove.left_inv

theorem halfedgeMove_involutive : Function.Involutive P.halfedgeMove :=
  P.halfedgeMove.left_inv

theorem edgeMove_free (f : P.Flag) : P.edgeMove f ≠ f := by
  intro h
  exact P.partner_free f.1 (congrArg Prod.fst h)

theorem cornerMove_free (f : P.Flag) : P.cornerMove f ≠ f := by
  rcases f with ⟨d, b⟩
  cases b <;> intro h <;> have := congrArg Prod.snd h <;> contradiction

theorem halfedgeMove_free (f : P.Flag) : P.halfedgeMove f ≠ f := by
  intro h
  exact Bool.not_ne_self f.2 (congrArg Prod.snd h)

theorem edge_halfedge_commute : Function.Commute P.edgeMove P.halfedgeMove := by
  rintro ⟨d, b⟩
  change (P.partner d, Bool.xor (!b) (P.twist d)) =
    (P.partner d, !(Bool.xor b (P.twist d)))
  cases b <;> cases P.twist d <;> rfl

theorem edge_halfedge_separated (f : P.Flag) :
    P.edgeMove f ≠ P.halfedgeMove f := by
  intro h
  exact P.partner_free f.1 (congrArg Prod.fst h)

/-- The signed flag map determined by vertex rotation, edge pairing, and twists. -/
def flagMap : FlagMap P.Flag where
  r0 := P.edgeMove
  r1 := P.cornerMove
  r2 := P.halfedgeMove
  involutive0 := P.edgeMove_involutive
  involutive1 := P.cornerMove_involutive
  involutive2 := P.halfedgeMove_involutive
  free0 := P.edgeMove_free
  free1 := P.cornerMove_free
  free2 := P.halfedgeMove_free
  commute02 := P.edge_halfedge_commute
  separated02 := P.edge_halfedge_separated

/-- The three involutions regarded as generators of flag connectivity. -/
def flagSystem : PermutationSystem (Fin 3) P.Flag where
  generator i := if i = 0 then P.edgeMove else if i = 1 then P.cornerMove else P.halfedgeMove

def IsConnected : Prop := P.flagSystem.IsConnected

/-- The presentation's generator system is the underlying flag-map system. -/
theorem flagSystem_eq_system : P.flagSystem = P.flagMap.system := by
  unfold flagSystem FlagMap.system
  congr 1
  funext i
  fin_cases i <;> rfl

theorem isConnected_iff_flagMap :
    P.IsConnected ↔ P.flagMap.system.IsConnected := by
  rw [IsConnected, P.flagSystem_eq_system]

/-- Cycles of the vertex rotation, including singleton cycles. -/
def rotationSetoid : Setoid Dart :=
  Relation.EqvGen.setoid (fun d e => P.rotation d = e)

abbrev RotationOrbit := Quotient P.rotationSetoid

/-- The two flags of a half-edge represent one original dart. -/
def halfedgeEquiv : (P.flagMap).Halfedge ≃ Dart where
  toFun := Quotient.lift Prod.fst (by
    intro f g h
    rcases h with h | h
    · exact congrArg Prod.fst h
    · have hh := congrArg Prod.fst h
      change f.1 = g.1 at hh
      exact hh)
  invFun := fun d => Quotient.mk (P.flagMap).halfedgeSetoid (d, false)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    rintro ⟨d, b⟩
    cases b
    · rfl
    · apply Quotient.sound
      exact Or.inr rfl
  right_inv := by
    intro d
    rfl

@[simp] theorem halfedgeEquiv_mk (d : Dart) (b : Bool) :
    P.halfedgeEquiv (Quotient.mk (P.flagMap).halfedgeSetoid (d, b)) = d := rfl

@[simp] theorem halfedgeEquiv_flip (h : (P.flagMap).Halfedge) :
    P.halfedgeEquiv ((P.flagMap).halfedgeFlip h) =
      P.partner (P.halfedgeEquiv h) := by
  refine Quotient.inductionOn h ?_
  rintro ⟨d, b⟩
  rfl

private theorem vertex_relation_projects {f g : P.Flag}
    (h : (P.flagMap).vertexSetoid f g) :
    P.rotationSetoid f.1 g.1 := by
  change Relation.EqvGen
    (fun x y : P.Flag => P.cornerMove x = y ∨ P.halfedgeMove x = y) f g at h
  induction h with
  | rel a b hab =>
      rcases hab with hab | hab
      · subst b
        rcases a with ⟨d, side⟩
        cases side
        · exact Relation.EqvGen.symm _ _
            (Relation.EqvGen.rel _ _ (by simp))
        · exact Relation.EqvGen.rel _ _ rfl
      · have hh : a.1 = b.1 := by
          have hh := congrArg Prod.fst hab
          change a.1 = b.1 at hh
          exact hh
        rw [← hh]
  | refl => exact (P.rotationSetoid).refl _
  | symm _ _ _ ih => exact (P.rotationSetoid).symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact (P.rotationSetoid).trans ih₁ ih₂

private theorem rotation_to_vertex_respects {d e : Dart}
    (h : P.rotationSetoid d e) :
    (Quotient.mk (P.flagMap).vertexSetoid (d, false) : (P.flagMap).Vertex) =
      Quotient.mk (P.flagMap).vertexSetoid (e, false) := by
  change Relation.EqvGen (fun x y => P.rotation x = y) d e at h
  induction h with
  | rel d e h =>
      subst e
      apply Quotient.sound
      have h₂ := (P.flagMap).vertex_r2 (d, false)
      have h₁ := (P.flagMap).vertex_r1 (d, true)
      exact (P.flagMap).vertexSetoid.trans h₂ (by simpa [flagMap] using h₁)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Vertex flag-orbits are exactly cycles of the original dart rotation. -/
def vertexEquiv : (P.flagMap).Vertex ≃ P.RotationOrbit where
  toFun := Quotient.lift
    (fun f => Quotient.mk P.rotationSetoid f.1)
    (by
      intro f g h
      exact Quotient.sound (P.vertex_relation_projects h))
  invFun := Quotient.lift
    (fun d => Quotient.mk (P.flagMap).vertexSetoid (d, false))
    (by
      intro d e h
      exact P.rotation_to_vertex_respects h)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    rintro ⟨d, b⟩
    cases b
    · rfl
    · exact Quotient.sound ((P.flagMap).vertex_r2 (d, false))
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro d
    rfl

@[simp] theorem vertexEquiv_mk (d : Dart) (b : Bool) :
    P.vertexEquiv (Quotient.mk (P.flagMap).vertexSetoid (d, b)) =
      Quotient.mk P.rotationSetoid d := rfl

/-- The old half-edge vertex map is the cycle projection of a dart. -/
theorem vertexEquiv_halfedgeVertex (h : (P.flagMap).Halfedge) :
    P.vertexEquiv ((P.flagMap).halfedgeVertex h) =
      Quotient.mk P.rotationSetoid (P.halfedgeEquiv h) := by
  refine Quotient.inductionOn h ?_
  rintro ⟨d, b⟩
  rfl

/-- A pair of original darts is one edge, including loops. -/
def pairSetoid : Setoid Dart := involutionSetoid P.partner P.partner_involutive

abbrev Pair := Quotient P.pairSetoid

private theorem edge_class_eq_false (d : Dart) (b : Bool) :
    (Quotient.mk (P.flagMap).edgeSetoid (d, b) : (P.flagMap).Edge) =
      Quotient.mk (P.flagMap).edgeSetoid (d, false) := by
  cases b
  · rfl
  · exact (Quotient.sound ((P.flagMap).edge_r2 (d, false))).symm

private theorem edge_relation_projects {f g : P.Flag}
    (h : (P.flagMap).edgeSetoid f g) : P.pairSetoid f.1 g.1 := by
  change Relation.EqvGen
    (fun x y : P.Flag => P.edgeMove x = y ∨ P.halfedgeMove x = y) f g at h
  induction h with
  | rel a b hab =>
      rcases hab with hab | hab
      · have hh := congrArg Prod.fst hab
        change P.partner a.1 = b.1 at hh
        exact Or.inr hh
      · have hh := congrArg Prod.fst hab
        change a.1 = b.1 at hh
        exact Or.inl hh
  | refl => exact (P.pairSetoid).refl _
  | symm _ _ _ ih => exact (P.pairSetoid).symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact (P.pairSetoid).trans ih₁ ih₂

private theorem pair_to_edge_respects {d e : Dart} (h : P.pairSetoid d e) :
    (Quotient.mk (P.flagMap).edgeSetoid (d, false) : (P.flagMap).Edge) =
      Quotient.mk (P.flagMap).edgeSetoid (e, false) := by
  rcases h with h | h
  · subst e
    rfl
  · subst e
    calc
      (Quotient.mk (P.flagMap).edgeSetoid (d, false) : (P.flagMap).Edge) =
          Quotient.mk (P.flagMap).edgeSetoid (P.edgeMove (d, false)) :=
        Quotient.sound ((P.flagMap).edge_r0 (d, false))
      _ = Quotient.mk (P.flagMap).edgeSetoid (P.partner d, false) := by
        exact P.edge_class_eq_false (P.partner d) (Bool.xor false (P.twist d))

/-- Flag-map edges are precisely partner-orbits of original darts. -/
def edgeEquiv : (P.flagMap).Edge ≃ P.Pair where
  toFun := Quotient.lift
    (fun f => Quotient.mk P.pairSetoid f.1)
    (by
      intro f g h
      exact Quotient.sound (P.edge_relation_projects h))
  invFun := Quotient.lift
    (fun d => Quotient.mk (P.flagMap).edgeSetoid (d, false))
    (by
      intro d e h
      exact P.pair_to_edge_respects h)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    rintro ⟨d, b⟩
    exact (P.edge_class_eq_false d b).symm
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro d
    rfl

@[simp] theorem edgeEquiv_mk (d : Dart) (b : Bool) :
    P.edgeEquiv (Quotient.mk (P.flagMap).edgeSetoid (d, b)) =
      Quotient.mk P.pairSetoid d := rfl

@[simp] theorem edgeEquiv_halfedgeEdge (h : (P.flagMap).Halfedge) :
    P.edgeEquiv ((P.flagMap).halfedgeEdge h) =
      Quotient.mk P.pairSetoid (P.halfedgeEquiv h) := by
  refine Quotient.inductionOn h ?_
  rintro ⟨d, b⟩
  rfl

theorem card_vertex [Fintype Dart] :
    Nat.card (P.flagMap).Vertex = Nat.card P.RotationOrbit :=
  Nat.card_congr P.vertexEquiv

theorem card_edge [Fintype Dart] :
    Nat.card (P.flagMap).Edge = Nat.card P.Pair :=
  Nat.card_congr P.edgeEquiv

end Data

/- The incidence multigraph is currently defined at universe level zero. -/
namespace Data

variable {Dart : Type} (P : Data Dart)

/-- A rotation two-cycle (including a fixed point) has no further darts in
its generated orbit. -/
private theorem rotation_orbit_subset_two (d e : Dart)
    (htwo : P.rotation (P.rotation d) = d)
    (h : P.rotationSetoid d e) : e = d ∨ e = P.rotation d := by
  have hstep (a b : Dart) (hab : P.rotation a = b) :
      (a = d ∨ a = P.rotation d) ↔
        (b = d ∨ b = P.rotation d) := by
    constructor
    · rintro (rfl | ha)
      · exact Or.inr hab.symm
      · subst a
        exact Or.inl (hab.symm.trans htwo)
    · rintro (hb | hb)
      · right
        apply P.rotation.injective
        calc
          P.rotation a = b := hab
          _ = d := hb
          _ = P.rotation (P.rotation d) := htwo.symm
      · left
        apply P.rotation.injective
        calc
          P.rotation a = b := hab
          _ = P.rotation d := hb
  have hclass : ∀ a b : Dart,
      Relation.EqvGen (fun x y => P.rotation x = y) a b →
        ((a = d ∨ a = P.rotation d) ↔
          (b = d ∨ b = P.rotation d)) := by
    intro a b hab
    induction hab with
    | rel a b hab => exact hstep a b hab
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  change Relation.EqvGen (fun x y => P.rotation x = y) d e at h
  exact (hclass d e h).mp (Or.inl rfl)

/-- If a rotation returns after two steps, its actual incidence vertex has
degree at most two. -/
private theorem degree_at_d_le_two [Fintype Dart] (d : Dart)
    (htwo : P.rotation (P.rotation d) = d) :
    (P.flagMap.toMultigraph).degree
      (Quotient.mk P.flagMap.vertexSetoid (d, false)) ≤ 2 := by
  classical
  let h₀ : P.flagMap.Halfedge :=
    Quotient.mk P.flagMap.halfedgeSetoid (d, false)
  let h₁ : P.flagMap.Halfedge :=
    Quotient.mk P.flagMap.halfedgeSetoid (P.rotation d, false)
  have hsub :
      (Finset.univ.filter (fun h : P.flagMap.Halfedge =>
        (P.flagMap.toMultigraph).vertex h =
          Quotient.mk P.flagMap.vertexSetoid (d, false))) ⊆
        ({h₀, h₁} : Finset P.flagMap.Halfedge) := by
    intro h hh
    have hv := (Finset.mem_filter.mp hh).2
    induction h using Quotient.inductionOn with
    | h f =>
        rcases f with ⟨e, b⟩
        have heq := congrArg P.vertexEquiv hv
        change (Quotient.mk P.rotationSetoid e : P.RotationOrbit) =
          Quotient.mk P.rotationSetoid d at heq
        have horbit : P.rotationSetoid d e :=
          (P.rotationSetoid).symm (Quotient.exact heq)
        rcases P.rotation_orbit_subset_two d e htwo horbit with he | he
        · apply Finset.mem_insert.mpr
          left
          apply P.halfedgeEquiv.injective
          simpa only [P.halfedgeEquiv_mk, h₀] using he
        · apply Finset.mem_insert.mpr
          right
          apply Finset.mem_singleton.mpr
          apply P.halfedgeEquiv.injective
          simpa only [P.halfedgeEquiv_mk, h₁] using he
  have hcard : ({h₀, h₁} : Finset P.flagMap.Halfedge).card ≤ 2 := by
    by_cases h : h₀ = h₁ <;> simp [h]
  change (Finset.univ.filter (fun h : P.flagMap.Halfedge =>
    (P.flagMap.toMultigraph).vertex h =
      Quotient.mk P.flagMap.vertexSetoid (d, false))).card ≤ 2
  exact (Finset.card_le_card hsub).trans hcard

/-- Three successive darts lie in one vertex fiber and are distinct when
the rotation has neither a fixed point nor a two-cycle there. -/
private theorem degree_at_d_ge_three [Fintype Dart] (d : Dart)
    (hone : P.rotation d ≠ d)
    (htwo : P.rotation (P.rotation d) ≠ d) :
    3 ≤ (P.flagMap.toMultigraph).degree
      (Quotient.mk P.flagMap.vertexSetoid (d, false)) := by
  classical
  let h₀ : P.flagMap.Halfedge :=
    Quotient.mk P.flagMap.halfedgeSetoid (d, false)
  let h₁ : P.flagMap.Halfedge :=
    Quotient.mk P.flagMap.halfedgeSetoid (P.rotation d, false)
  let h₂ : P.flagMap.Halfedge :=
    Quotient.mk P.flagMap.halfedgeSetoid (P.rotation (P.rotation d), false)
  have h₀₁ : h₀ ≠ h₁ := by
    intro h
    have he : d = P.rotation d := by
      simpa only [h₀, h₁, P.halfedgeEquiv_mk] using
        congrArg P.halfedgeEquiv h
    exact hone he.symm
  have h₀₂ : h₀ ≠ h₂ := by
    intro h
    have he : d = P.rotation (P.rotation d) := by
      simpa only [h₀, h₂, P.halfedgeEquiv_mk] using
        congrArg P.halfedgeEquiv h
    exact htwo he.symm
  have h₁₂ : h₁ ≠ h₂ := by
    intro h
    have he : P.rotation d = P.rotation (P.rotation d) := by
      simpa only [h₁, h₂, P.halfedgeEquiv_mk] using
        congrArg P.halfedgeEquiv h
    exact hone (P.rotation.injective he).symm
  have hv₁ : (P.flagMap.toMultigraph).vertex h₁ =
      Quotient.mk P.flagMap.vertexSetoid (d, false) := by
    change (Quotient.mk P.flagMap.vertexSetoid (P.rotation d, false) :
      P.flagMap.Vertex) = Quotient.mk P.flagMap.vertexSetoid (d, false)
    exact (P.rotation_to_vertex_respects
      (Relation.EqvGen.rel d (P.rotation d) rfl)).symm
  have hv₂ : (P.flagMap.toMultigraph).vertex h₂ =
      Quotient.mk P.flagMap.vertexSetoid (d, false) := by
    change (Quotient.mk P.flagMap.vertexSetoid
      (P.rotation (P.rotation d), false) : P.flagMap.Vertex) =
        Quotient.mk P.flagMap.vertexSetoid (d, false)
    exact (P.rotation_to_vertex_respects
      (Relation.EqvGen.trans d (P.rotation d) (P.rotation (P.rotation d))
        (Relation.EqvGen.rel _ _ rfl)
        (Relation.EqvGen.rel _ _ rfl))).symm
  have hsub : ({h₀, h₁, h₂} : Finset P.flagMap.Halfedge) ⊆
      Finset.univ.filter (fun h : P.flagMap.Halfedge =>
        (P.flagMap.toMultigraph).vertex h =
          Quotient.mk P.flagMap.vertexSetoid (d, false)) := by
    intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with hh | hh | hh
    · subst h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · subst h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁⟩
    · subst h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂⟩
  have hcard : ({h₀, h₁, h₂} : Finset P.flagMap.Halfedge).card = 3 := by
    simp [h₀₁, h₀₂, h₁₂]
  change 3 ≤ (Finset.univ.filter (fun h : P.flagMap.Halfedge =>
    (P.flagMap.toMultigraph).vertex h =
      Quotient.mk P.flagMap.vertexSetoid (d, false))).card
  simpa only [hcard] using Finset.card_le_card hsub

/-- The actual multigraph degree is at least three when each vertex
rotation has no cycle of length one or two. -/
theorem minDegreeThree_of_rotationMinThree [Fintype Dart]
    (hrot : ∀ d, P.rotation d ≠ d ∧
      P.rotation (P.rotation d) ≠ d) :
    ∀ v, 3 ≤ (P.flagMap.toMultigraph).degree v := by
  intro v
  induction v using Quotient.inductionOn with
  | h f =>
      rcases f with ⟨d, b⟩
      have hd := P.degree_at_d_ge_three d (hrot d).1 (hrot d).2
      cases b
      · exact hd
      · have hv : (Quotient.mk P.flagMap.vertexSetoid (d, true) :
            P.flagMap.Vertex) =
            Quotient.mk P.flagMap.vertexSetoid (d, false) :=
          Quotient.sound (P.flagMap.vertexSetoid.symm
            (P.flagMap.vertex_r2 (d, false)))
        rw [hv]
        exact hd

/-- Conversely, a vertex of degree at least three cannot have a rotation
fixed point or two-cycle. -/
theorem rotationMinThree_of_minDegreeThree [Fintype Dart]
    (hdeg : ∀ v, 3 ≤ (P.flagMap.toMultigraph).degree v) :
    ∀ d, P.rotation d ≠ d ∧ P.rotation (P.rotation d) ≠ d := by
  intro d
  have htwo : P.rotation (P.rotation d) ≠ d := by
    intro he
    have hle := P.degree_at_d_le_two d he
    have hge := hdeg (Quotient.mk P.flagMap.vertexSetoid (d, false))
    omega
  constructor
  · intro hone
    apply htwo
    calc
      P.rotation (P.rotation d) = P.rotation d := congrArg P.rotation hone
      _ = d := hone
  · exact htwo

end Data

end GinibreProducts.Ribbon.VertexPresentation
