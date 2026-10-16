import GinibreProducts.Ribbon.CycleFlagModel
import GinibreProducts.Ribbon.CycleFaceOrientation

/-!
Actual oriented cycle occurrences in the literal rooted flag model.
The relative endpoint-role bit determines which corner bit is a start
flag. The old oriented boundary permutation then becomes an explicit
cyclic step, including its possible strip-side change at the cut.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

namespace CycleOrientationCoordinates

abbrev Coordinate (N : ℕ) := Fin N × Bool

def forward {N : ℕ} (hN : 0 < N) (τ : Bool) (x : Coordinate N) : Coordinate N :=
  (CycleFlagCoordinates.next hN x.1,
    if x.1.val + 1 = N then CycleFlagCoordinates.toggle τ x.2 else x.2)

def mixed {N : ℕ} (hN : 0 < N) (x : Coordinate N) : Coordinate N :=
  (if x.2 then CycleFlagCoordinates.prev hN x.1 else CycleFlagCoordinates.next hN x.1, x.2)

def step {N : ℕ} (hN : 0 < N) (δ τ : Bool) (x : Coordinate N) : Coordinate N :=
  if δ then mixed hN x else forward hN τ x

end CycleOrientationCoordinates

namespace FaceOrientation

variable {α : Type} [Fintype α] {M : FlagMap α} (O : FaceOrientation M)

omit [Fintype α] in
theorem cycle_endpoint_pow (n : ℕ) (f : α) :
    O.endpoint (((M.r1 * M.r0) ^ n) f) = O.endpoint f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ']
      change O.endpoint (M.r1 (M.r0 (((M.r1 * M.r0) ^ n) f))) = O.endpoint f
      rw [O.corner, O.along, Bool.not_not]
      exact ih

/-- The endpoint bit is computed from the literal corner and strip bits. -/
theorem cycleFlag_endpoint
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : O.StartFlag)
    (x : M.DegreeTwoCycleFlag) :
    O.endpoint (M.degreeTwoCycleFlagEquiv hdegree hconn root.val x) =
      Bool.xor x.2.1 (x.2.2 && O.stripRoleDifference root.val) := by
  rcases x with ⟨i, b, c⟩
  let f := ((M.r1 * M.r0) ^ i.val) root.val
  have hf : O.endpoint f = false := (O.cycle_endpoint_pow i.val root.val).trans root.property
  change O.endpoint (M.degreeTwoVertexSquare f (b, c)) =
    Bool.xor b (c && O.stripRoleDifference root.val)
  cases b <;> cases c
  · exact hf
  · have hh := O.endpoint_r2_from_root hconn hdegree root.val f
    rw [hf] at hh
    exact hh
  · change O.endpoint (M.r1 f) = true
    rw [O.corner, hf]
    rfl
  · have hh := O.endpoint_r2_from_root hconn hdegree root.val (M.r1 f)
    rw [O.corner, hf] at hh
    exact hh

theorem cycle_holonomy_forces_relativeRole_false
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : O.StartFlag)
    (hτ : M.degreeTwoCycleHolonomy root.val = true) :
    O.stripRoleDifference root.val = false := by
  have hret := M.degreeTwoCycleHolonomy_return hdegree hconn root.val
  simp only [hτ, ↓reduceIte] at hret
  have hp : O.endpoint (((M.r1 * M.r0) ^ Fintype.card M.toMultigraph.Vertex) root.val) =
      false := (O.cycle_endpoint_pow _ root.val).trans root.property
  rw [hret] at hp
  unfold stripRoleDifference
  rw [root.property, hp]
  rfl

theorem cycle_relativeRole_true_forces_holonomy_false
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : O.StartFlag)
    (hδ : O.stripRoleDifference root.val = true) :
    M.degreeTwoCycleHolonomy root.val = false := by
  cases hτ : M.degreeTwoCycleHolonomy root.val
  · rfl
  · have hh := O.cycle_holonomy_forces_relativeRole_false hconn hdegree root hτ
    rw [hδ] at hh
    cases hh

/-- Each vertex and strip-side bit selects one actual oriented start flag. -/
noncomputable def cycleStartFlag
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : O.StartFlag)
    (x : Fin (Fintype.card M.toMultigraph.Vertex) × Bool) : O.StartFlag :=
  ⟨M.degreeTwoCycleFlagEquiv hdegree hconn root.val
    (x.1, x.2 && O.stripRoleDifference root.val, x.2), by
      rw [O.cycleFlag_endpoint hconn hdegree root]
      cases x.2 <;> cases O.stripRoleDifference root.val <;> rfl⟩

private theorem cycle_bool_eq_of_xor_false (b c : Bool) (h : Bool.xor b c = false) :
    b = c := by
  cases b <;> cases c <;> simp_all

/-- This equivalence counts literal occurrences, without aperiodicity or
a chosen enumeration of a quotient cyclic word. -/
noncomputable def cycleStartFlagEquiv
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : O.StartFlag) :
    (Fin (Fintype.card M.toMultigraph.Vertex) × Bool) ≃ O.StartFlag := by
  let e := M.degreeTwoCycleFlagEquiv hdegree hconn root.val
  refine Equiv.ofBijective (O.cycleStartFlag hconn hdegree root) ⟨?_, ?_⟩
  · intro x y h
    have hh := e.injective (congrArg Subtype.val h)
    have hi : x.1 = y.1 := congrArg (fun z : M.DegreeTwoCycleFlag => z.1) hh
    have hc : x.2 = y.2 := congrArg (fun z : M.DegreeTwoCycleFlag => z.2.2) hh
    exact Prod.ext hi hc
  · intro f
    let x := e.symm f.val
    have hx : e x = f.val := e.apply_symm_apply f.val
    have hp : O.endpoint (e x) = false := by rw [hx]; exact f.property
    rw [O.cycleFlag_endpoint hconn hdegree root] at hp
    have hb : x.2.1 = (x.2.2 && O.stripRoleDifference root.val) :=
      cycle_bool_eq_of_xor_false x.2.1 (x.2.2 && O.stripRoleDifference root.val) hp
    refine ⟨(x.1, x.2.2), Subtype.ext ?_⟩
    have hcoord : (x.1, x.2.2 && O.stripRoleDifference root.val, x.2.2) = x :=
      Prod.ext rfl (Prod.ext hb.symm rfl)
    exact (congrArg e hcoord).trans hx

@[simp] theorem cycleStartFlagEquiv_val
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : O.StartFlag)
    (x : Fin (Fintype.card M.toMultigraph.Vertex) × Bool) :
    (O.cycleStartFlagEquiv hconn hdegree root x).val =
      M.degreeTwoCycleFlagEquiv hdegree hconn root.val
        (x.1, x.2 && O.stripRoleDifference root.val, x.2) := rfl

/-- If the relative role is false, both strip-side coordinates follow the
forward incidence order, with the actual holonomy only at the wrap. -/
theorem cycleStartFlagEquiv_boundaryStep_of_relativeRole_false
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : O.StartFlag)
    (hδ : O.stripRoleDifference root.val = false)
    (x : Fin (Fintype.card M.toMultigraph.Vertex) × Bool) :
    O.cycleStartFlagEquiv hconn hdegree root
        (CycleOrientationCoordinates.forward (M.degreeTwoCycle_vertexCard_pos root.val)
          (M.degreeTwoCycleHolonomy root.val) x) =
      O.boundaryStep (O.cycleStartFlagEquiv hconn hdegree root x) := by
  rcases x with ⟨i, c⟩
  apply Subtype.ext
  change M.degreeTwoCycleFlag root.val
      (CycleFlagCoordinates.next (M.degreeTwoCycle_vertexCard_pos root.val) i,
        (if i.val + 1 = Fintype.card M.toMultigraph.Vertex then
          CycleFlagCoordinates.toggle (M.degreeTwoCycleHolonomy root.val) c else c) &&
            O.stripRoleDifference root.val,
        if i.val + 1 = Fintype.card M.toMultigraph.Vertex then
          CycleFlagCoordinates.toggle (M.degreeTwoCycleHolonomy root.val) c else c) =
    M.r1 (M.r0 (M.degreeTwoCycleFlag root.val
      (i, c && O.stripRoleDifference root.val, c)))
  simp only [hδ, Bool.and_false]
  have hs := M.degreeTwoCycleFlag_step hdegree hconn root.val i c
  exact (M.degreeTwoCycleFlag_r1 hdegree root.val _ true _).trans (congrArg M.r1 hs.symm)

/-- For a true relative role, the return has no side change. The false
strip side follows the forward order and the true side the backward order. -/
theorem cycleStartFlagEquiv_boundaryStep_of_relativeRole_true
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : O.StartFlag)
    (hδ : O.stripRoleDifference root.val = true)
    (x : Fin (Fintype.card M.toMultigraph.Vertex) × Bool) :
    O.cycleStartFlagEquiv hconn hdegree root
        (CycleOrientationCoordinates.mixed (M.degreeTwoCycle_vertexCard_pos root.val) x) =
      O.boundaryStep (O.cycleStartFlagEquiv hconn hdegree root x) := by
  have hτ := O.cycle_relativeRole_true_forces_holonomy_false hconn hdegree root hδ
  rcases x with ⟨i, c⟩
  apply Subtype.ext
  cases c
  · change M.degreeTwoCycleFlag root.val
        (CycleFlagCoordinates.next (M.degreeTwoCycle_vertexCard_pos root.val) i,
          false && O.stripRoleDifference root.val, false) =
      M.r1 (M.r0 (M.degreeTwoCycleFlag root.val
        (i, false && O.stripRoleDifference root.val, false)))
    simp only [Bool.false_and]
    have hs := M.degreeTwoCycleFlag_step hdegree hconn root.val i false
    simp only [hτ, CycleFlagCoordinates.toggle, Bool.false_eq_true, ↓reduceIte, ite_self] at hs
    exact (M.degreeTwoCycleFlag_r1 hdegree root.val _ true false).trans (congrArg M.r1 hs.symm)
  · change M.degreeTwoCycleFlag root.val
        (CycleFlagCoordinates.prev (M.degreeTwoCycle_vertexCard_pos root.val) i,
          true && O.stripRoleDifference root.val, true) =
      M.r1 (M.r0 (M.degreeTwoCycleFlag root.val
        (i, true && O.stripRoleDifference root.val, true)))
    simp only [hδ, Bool.true_and]
    have hs := M.degreeTwoCycleFlag_step_back hdegree hconn root.val i true
    simp only [hτ, CycleFlagCoordinates.toggle, Bool.false_eq_true, ↓reduceIte, ite_self] at hs
    exact (M.degreeTwoCycleFlag_r1 hdegree root.val _ false true).trans (congrArg M.r1 hs.symm)

theorem cycleStartFlagEquiv_boundaryStep
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : O.StartFlag)
    (x : Fin (Fintype.card M.toMultigraph.Vertex) × Bool) :
    O.cycleStartFlagEquiv hconn hdegree root
        (CycleOrientationCoordinates.step (M.degreeTwoCycle_vertexCard_pos root.val)
          (O.stripRoleDifference root.val) (M.degreeTwoCycleHolonomy root.val) x) =
      O.boundaryStep (O.cycleStartFlagEquiv hconn hdegree root x) := by
  cases hδ : O.stripRoleDifference root.val
  · exact O.cycleStartFlagEquiv_boundaryStep_of_relativeRole_false hconn hdegree root hδ x
  · exact O.cycleStartFlagEquiv_boundaryStep_of_relativeRole_true hconn hdegree root hδ x

/-- The actual boundary permutation transported to the occurrence coordinates. -/
noncomputable def cycleBoundaryStepCoordinates
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : O.StartFlag) :
    Equiv.Perm (Fin (Fintype.card M.toMultigraph.Vertex) × Bool) :=
  (O.cycleStartFlagEquiv hconn hdegree root).trans
    (O.boundaryStep.trans (O.cycleStartFlagEquiv hconn hdegree root).symm)

theorem cycleBoundaryStepCoordinates_apply
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : O.StartFlag)
    (x : Fin (Fintype.card M.toMultigraph.Vertex) × Bool) :
    O.cycleBoundaryStepCoordinates hconn hdegree root x =
      CycleOrientationCoordinates.step (M.degreeTwoCycle_vertexCard_pos root.val)
        (O.stripRoleDifference root.val) (M.degreeTwoCycleHolonomy root.val) x := by
  apply (O.cycleStartFlagEquiv hconn hdegree root).injective
  exact ((O.cycleStartFlagEquiv hconn hdegree root).apply_symm_apply _).trans
    (O.cycleStartFlagEquiv_boundaryStep hconn hdegree root x).symm

omit [Fintype α] in
theorem cycleBoundaryStep_pow_val (n : ℕ) (f : O.StartFlag) :
    ((O.boundaryStep ^ n) f).val = ((M.r1 * M.r0) ^ n) f.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', pow_succ']
      change M.r1 (M.r0 (((O.boundaryStep ^ n) f).val)) =
        M.r1 (M.r0 (((M.r1 * M.r0) ^ n) f.val))
      rw [ih]

/-- Passing to the prescribed start flags does not shorten the actual
boundary period. In particular repeated colours never shorten it. -/
theorem cycleBoundaryStep_period
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : O.StartFlag) :
    Function.minimalPeriod O.boundaryStep root =
      if M.degreeTwoCycleHolonomy root.val then
        2 * Fintype.card M.toMultigraph.Vertex else Fintype.card M.toMultigraph.Vertex := by
  have hp : Function.minimalPeriod O.boundaryStep root =
      Function.minimalPeriod (M.r1 * M.r0) root.val := by
    apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
    intro n
    change (O.boundaryStep ^ n) root = root ↔
      ((M.r1 * M.r0) ^ n) root.val = root.val
    constructor
    · intro h
      have hh := congrArg Subtype.val h
      rw [O.cycleBoundaryStep_pow_val] at hh
      exact hh
    · intro h
      apply Subtype.ext
      rw [O.cycleBoundaryStep_pow_val]
      exact h
  exact hp.trans (M.degreeTwoCycleFlagNext_period hdegree hconn root.val)

end FaceOrientation
end GinibreProducts.Ribbon
