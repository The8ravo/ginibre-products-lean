import GinibreProducts.Ribbon.Flags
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
def edgeMove : Equiv.Perm P.Flag :=
  Function.Involutive.toPerm (fun f => (P.partner f.1, Bool.xor f.2 (P.twist f.1))) (by
    rintro ⟨d, b⟩
    simp only [P.partner_involutive d, P.twist_partner d, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false])

/-- Cross a vertex corner in the cyclic order. -/
def cornerMove : Equiv.Perm P.Flag :=
  Function.Involutive.toPerm
    (fun f => if f.2 then (P.rotation f.1, false) else (P.rotation.symm f.1, true)) (by
      rintro ⟨d, b⟩
      cases b <;> simp)

/-- Exchange the two flags over one half-edge. -/
def halfedgeMove : Equiv.Perm P.Flag :=
  Function.Involutive.toPerm (fun f => (f.1, !f.2)) (by
    rintro ⟨d, b⟩
    simp)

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

theorem edge_halfedge_commute : Function.Commute P.edgeMove P.halfedgeMove :=
  fun ⟨d, b⟩ => congrArg (fun side => (P.partner d, side)) (Bool.not_xor b (P.twist d))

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
    rintro f g (h | h)
    · exact congrArg Prod.fst h
    · have hh := congrArg Prod.fst h
      exact hh)
  invFun d := Quotient.mk (P.flagMap).halfedgeSetoid (d, false)
  left_inv q := Quotient.inductionOn q fun ⟨d, b⟩ => by
    cases b
    · rfl
    · exact Quotient.sound (Or.inr rfl)
  right_inv _ := rfl

@[simp] theorem halfedgeEquiv_mk (d : Dart) (b : Bool) :
    P.halfedgeEquiv (Quotient.mk (P.flagMap).halfedgeSetoid (d, b)) = d := rfl

@[simp] theorem halfedgeEquiv_flip (h : (P.flagMap).Halfedge) :
    P.halfedgeEquiv ((P.flagMap).halfedgeFlip h) =
      P.partner (P.halfedgeEquiv h) :=
  Quotient.inductionOn h (fun _ => rfl)

private theorem vertex_relation_projects {f g : P.Flag}
    (h : (P.flagMap).vertexSetoid f g) :
    P.rotationSetoid f.1 g.1 := by
  letI : IsEquiv Dart P.rotationSetoid := P.rotationSetoid.iseqv.isEquiv
  refine Relation.EqvGen.eqvGen_le (r' := Function.onFun P.rotationSetoid Prod.fst) ?_ h
  rintro ⟨d, b⟩ _ (rfl | rfl)
  · cases b
    · exact Relation.EqvGen.symm _ _ (.rel _ _ (P.rotation.apply_symm_apply d))
    · exact Relation.EqvGen.rel _ _ rfl
  · exact P.rotationSetoid.refl _

private theorem rotation_to_vertex_respects {d e : Dart}
    (h : P.rotationSetoid d e) : (P.flagMap).vertexSetoid (d, false) (e, false) := by
  letI : IsEquiv P.Flag (P.flagMap).vertexSetoid := (P.flagMap).vertexSetoid.iseqv.isEquiv
  refine Relation.EqvGen.eqvGen_le
    (r' := Function.onFun (P.flagMap).vertexSetoid (fun d => (d, false))) ?_ h
  rintro d _ rfl
  exact (P.flagMap).vertexSetoid.trans ((P.flagMap).vertex_r2 (d, false))
    ((P.flagMap).vertex_r1 (d, true))

/-- Vertex flag-orbits are exactly cycles of the original dart rotation. -/
def vertexEquiv : (P.flagMap).Vertex ≃ P.RotationOrbit where
  toFun := Quotient.map Prod.fst
    (fun {f g} h => P.vertex_relation_projects (f := f) (g := g) h)
  invFun := Quotient.map (fun d => (d, false))
    (fun {d e} h => P.rotation_to_vertex_respects (d := d) (e := e) h)
  left_inv q := Quotient.inductionOn q fun ⟨d, b⟩ => by
    cases b
    · rfl
    · exact Quotient.sound ((P.flagMap).vertex_r2 (d, false))
  right_inv q := Quotient.inductionOn q (fun _ => rfl)

@[simp] theorem vertexEquiv_mk (d : Dart) (b : Bool) :
    P.vertexEquiv (Quotient.mk (P.flagMap).vertexSetoid (d, b)) =
      Quotient.mk P.rotationSetoid d := rfl

/-- The old half-edge vertex map is the cycle projection of a dart. -/
theorem vertexEquiv_halfedgeVertex (h : (P.flagMap).Halfedge) :
    P.vertexEquiv ((P.flagMap).halfedgeVertex h) =
      Quotient.mk P.rotationSetoid (P.halfedgeEquiv h) :=
  Quotient.inductionOn h (fun _ => rfl)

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
  letI : IsEquiv Dart P.pairSetoid := P.pairSetoid.iseqv.isEquiv
  refine Relation.EqvGen.eqvGen_le (r' := Function.onFun P.pairSetoid Prod.fst) ?_ h
  rintro f _ (rfl | rfl)
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem pair_to_edge_respects {d e : Dart} (h : P.pairSetoid d e) :
    (P.flagMap).edgeSetoid (d, false) (e, false) := by
  rcases h with rfl | rfl
  · exact (P.flagMap).edgeSetoid.refl _
  · exact (P.flagMap).edgeSetoid.trans ((P.flagMap).edge_r0 (d, false))
      (Quotient.exact (P.edge_class_eq_false (P.partner d) (Bool.xor false (P.twist d))))

/-- Flag-map edges are precisely partner-orbits of original darts. -/
def edgeEquiv : (P.flagMap).Edge ≃ P.Pair where
  toFun := Quotient.map Prod.fst
    (fun {f g} h => P.edge_relation_projects (f := f) (g := g) h)
  invFun := Quotient.map (fun d => (d, false))
    (fun {d e} h => P.pair_to_edge_respects (d := d) (e := e) h)
  left_inv q := Quotient.inductionOn q fun ⟨d, b⟩ => (P.edge_class_eq_false d b).symm
  right_inv q := Quotient.inductionOn q (fun _ => rfl)

@[simp] theorem edgeEquiv_mk (d : Dart) (b : Bool) :
    P.edgeEquiv (Quotient.mk (P.flagMap).edgeSetoid (d, b)) =
      Quotient.mk P.pairSetoid d := rfl

@[simp] theorem edgeEquiv_halfedgeEdge (h : (P.flagMap).Halfedge) :
    P.edgeEquiv ((P.flagMap).halfedgeEdge h) =
      Quotient.mk P.pairSetoid (P.halfedgeEquiv h) :=
  Quotient.inductionOn h (fun _ => rfl)

theorem card_vertex [Fintype Dart] :
    Nat.card (P.flagMap).Vertex = Nat.card P.RotationOrbit :=
  Nat.card_congr P.vertexEquiv

theorem card_edge [Fintype Dart] :
    Nat.card (P.flagMap).Edge = Nat.card P.Pair :=
  Nat.card_congr P.edgeEquiv

end Data

end GinibreProducts.Ribbon.VertexPresentation
