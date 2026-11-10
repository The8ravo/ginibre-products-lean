import GinibreProducts.Ribbon.BivalentMarkedMaps
import GinibreProducts.Ribbon.FaceOrientation

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap

private def coordinateEquiv {β : Type} {s : Setoid (Bool × Bool × Bool)}
    (coord : Bool × Bool × Bool → β) (chooseFlag : β → Bool × Bool × Bool)
    (hr : ∀ x y, s x y ↔ coord x = coord y) (hs : Function.RightInverse chooseFlag coord) :
    Quotient s ≃ β :=
  (Quotient.congrRight (r' := Setoid.ker coord) hr).trans
    (Setoid.quotientKerEquivOfRightInverse coord chooseFlag hs)

/-- The physical edge bit is the parity of the vertex and half-edge bits. -/
def twoVertexAnnulusEdgeEquiv : twoVertexAnnulus.Edge ≃ Bool := by
  let bit (x : Bool × Bool × Bool) := Bool.xor x.1 x.2.1
  refine coordinateEquiv bit (fun e => (e, false, false)) ?_ (by intro e; cases e <;> rfl)
  intro x y
  constructor
  · intro h
    exact Setoid.eqvGen_le (s := Setoid.ker bit) (by
      rintro ⟨v, d, c⟩ _ (rfl | rfl)
      · cases v <;> cases d <;> rfl
      · rfl) h
  · have hroot (z : Bool × Bool × Bool) : twoVertexAnnulus.edgeSetoid (bit z, false, false) z := by
      obtain ⟨v, d, c⟩ := z
      cases v <;> cases d <;> cases c <;> first
      | exact twoVertexAnnulus.edgeSetoid.refl _
      | exact twoVertexAnnulus.edge_r0 _
      | exact twoVertexAnnulus.edge_r2 _
      | exact twoVertexAnnulus.edgeSetoid.trans (twoVertexAnnulus.edge_r0 _)
          (twoVertexAnnulus.edge_r2 (_, true, false))
    intro h
    exact twoVertexAnnulus.edgeSetoid.trans (twoVertexAnnulus.edgeSetoid.symm (hroot x))
      (h ▸ hroot y)

@[simp] theorem twoVertexAnnulusEdgeEquiv_mk (x : Bool × Bool × Bool) :
    twoVertexAnnulusEdgeEquiv (Quotient.mk _ x) = Bool.xor x.1 x.2.1 := rfl

/-- A half-edge remembers its vertex and its direction bit. -/
def twoVertexAnnulusHalfedgeEquiv : twoVertexAnnulus.Halfedge ≃ Bool × Bool :=
  twoVertexAnnulus.bivalentHalfedgeEquiv (Equiv.refl _) (fun _ => rfl)

@[simp] theorem twoVertexAnnulusHalfedgeEquiv_mk (x : Bool × Bool × Bool) :
    twoVertexAnnulusHalfedgeEquiv (Quotient.mk _ x) = (x.1, x.2.1) := rfl

/-- An edge side remembers its physical edge and its face. -/
def twoVertexAnnulusSideEquiv : twoVertexAnnulus.Side ≃ Bool × Bool := by
  refine coordinateEquiv (fun x => (Bool.xor x.1 x.2.1, x.2.2))
    (fun p => (p.1, false, p.2)) ?_ (by rintro ⟨e, c⟩; cases e <;> rfl)
  intro x y
  change (x = y ∨ twoVertexAnnulus.r0 x = y) ↔
    (Bool.xor x.1 x.2.1, x.2.2) = (Bool.xor y.1 y.2.1, y.2.2)
  revert x y
  decide

@[simp] theorem twoVertexAnnulusSideEquiv_mk (x : Bool × Bool × Bool) :
    twoVertexAnnulusSideEquiv (Quotient.mk _ x) = (Bool.xor x.1 x.2.1, x.2.2) := rfl

/-- The second mark reverses its face direction exactly when its bit is true. -/
def twoVertexAnnulusOrientation (b : Bool) : FaceOrientation twoVertexAnnulus where
  endpoint x := Bool.xor x.2.1 (x.2.2 && b)
  along := by rintro ⟨v, d, c⟩; cases d <;> cases c <;> cases b <;> rfl
  corner := by rintro ⟨v, d, c⟩; cases d <;> cases c <;> cases b <;> rfl

/-- Index oriented starts by physical edge and face. Face zero goes from
vertex `edge` and face one goes from vertex `xor edge b`. -/
def twoVertexAnnulusStartEquiv (b : Bool) : (twoVertexAnnulusOrientation b).StartFlag ≃ Bool × Bool where
  toFun f := (Bool.xor f.val.1 f.val.2.1, f.val.2.2)
  invFun p := ⟨(Bool.xor p.1 (p.2 && b), p.2 && b, p.2), by
    rcases p with ⟨e, c⟩
    cases c <;> cases b <;> rfl⟩
  left_inv := by
    rintro ⟨⟨v, d, c⟩, h⟩
    apply Subtype.ext
    change Bool.xor d (c && b) = false at h
    change (Bool.xor (Bool.xor v d) (c && b), c && b, c) = (v, d, c)
    revert h
    cases v <;> cases d <;> cases c <;> cases b <;> decide
  right_inv := by rintro ⟨e, c⟩; cases e <;> cases c <;> cases b <;> rfl

@[simp] theorem twoVertexAnnulusStartEquiv_symm_val (b : Bool) (p : Bool × Bool) :
    ((twoVertexAnnulusStartEquiv b).symm p).val = (Bool.xor p.1 (p.2 && b), p.2 && b, p.2) := rfl

end GinibreProducts.Ribbon.FlagMap
