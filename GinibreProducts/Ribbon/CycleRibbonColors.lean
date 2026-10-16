import GinibreProducts.Ribbon.CycleFlagModel
import GinibreProducts.Ribbon.CycleCuts
import GinibreProducts.Ribbon.CycleColorBlocks
import GinibreProducts.Ribbon.CycleBlockWords

/-!
# The literal colour word of an actual degree-two ribbon

The rooted incidence walk visits every actual vertex once.  Its bounded
position representatives give a word on the cyclic group of that same
cardinality.  The two neighbours of a position are the original two
incident edge traversals, including the wrap at the root.  Lower positions
therefore correspond to actual lower vertices, with their occurrences
retained even when the colours have a smaller period.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

noncomputable section

private def cyclePositionIndex (N : ℕ) (hN : 0 < N) : ZMod N ≃ Fin N := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  exact
    { toFun := fun z => ⟨z.val, ZMod.val_lt z⟩
      invFun := fun i => (i.val : ZMod N)
      left_inv := ZMod.natCast_zmod_val
      right_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt) }

@[simp] private theorem cyclePositionIndex_val (N : ℕ) (hN : 0 < N) (z : ZMod N) :
    (cyclePositionIndex N hN z).val = z.val := rfl

private theorem cyclePositionIndex_next (N : ℕ) (hN : 0 < N) (z : ZMod N) :
    cyclePositionIndex N hN (z + 1) =
      CycleFlagCoordinates.next hN (cyclePositionIndex N hN z) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  apply Fin.ext
  change (z + 1).val =
    (CycleFlagCoordinates.next hN (cyclePositionIndex N hN z)).val
  by_cases h : z.val + 1 < N
  · simp only [CycleFlagCoordinates.next, cyclePositionIndex_val, dif_pos h]
    have hz : z + 1 = ((z.val + 1 : ℕ) : ZMod N) := by
      simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hz, ZMod.val_natCast_of_lt h]
  · have he : z.val + 1 = N := by have := z.val_lt; omega
    have hz : z + 1 = (0 : ZMod N) := by
      calc
        z + 1 = ((z.val + 1 : ℕ) : ZMod N) := by
          simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        _ = (N : ZMod N) := congrArg (fun q : ℕ => (q : ZMod N)) he
        _ = 0 := by simp only [ZMod.natCast_self]
    simp only [CycleFlagCoordinates.next, cyclePositionIndex_val, dif_neg h]
    rw [hz, ZMod.val_zero]

private theorem cyclePositionIndex_prev (N : ℕ) (hN : 0 < N) (z : ZMod N) :
    cyclePositionIndex N hN (z - 1) =
      CycleFlagCoordinates.prev hN (cyclePositionIndex N hN z) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  apply Fin.ext
  change (z - 1).val =
    (CycleFlagCoordinates.prev hN (cyclePositionIndex N hN z)).val
  by_cases h : z.val = 0
  · have hz : z = 0 := (ZMod.val_eq_zero z).mp h
    have hc : ((N - 1 : ℕ) : ZMod N) + 1 = 0 := by
      calc
        ((N - 1 : ℕ) : ZMod N) + 1 = ((N - 1 + 1 : ℕ) : ZMod N) := by
          simp only [Nat.cast_add, Nat.cast_one]
        _ = (N : ZMod N) :=
          congrArg (fun q : ℕ => (q : ZMod N)) (Nat.sub_add_cancel (by omega : 1 ≤ N))
        _ = 0 := by simp only [ZMod.natCast_self]
    have hcast : z - 1 = ((N - 1 : ℕ) : ZMod N) := by
      rw [hz, zero_sub]
      calc
        -(1 : ZMod N) = (((N - 1 : ℕ) : ZMod N) + 1) - 1 := by
          rw [hc, zero_sub]
        _ = ((N - 1 : ℕ) : ZMod N) := add_sub_cancel_right _ _
    simp only [CycleFlagCoordinates.prev, cyclePositionIndex_val, dif_pos h]
    rw [hcast, ZMod.val_natCast_of_lt (by omega : N - 1 < N)]
  · have hsub : 1 ≤ z.val := by omega
    have hlt : z.val - 1 < N := by have := z.val_lt; omega
    have hcast : z - 1 = ((z.val - 1 : ℕ) : ZMod N) := by
      rw [Nat.cast_sub hsub, Nat.cast_one, ZMod.natCast_zmod_val]
    simp only [CycleFlagCoordinates.prev, cyclePositionIndex_val, dif_neg h]
    rw [hcast, ZMod.val_natCast_of_lt hlt]

namespace FlagMap

attribute [local instance] Classical.propDecidable

variable {α : Type} (M : FlagMap α) [Fintype α]
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α)

local notation "V" => Fintype.card M.toMultigraph.Vertex

/-- One position for every actual supporting vertex, in the literal rooted walk. -/
def degreeTwoCycleVertexEquiv : ZMod V ≃ M.Vertex :=
  (cyclePositionIndex V (M.degreeTwoCycle_vertexCard_pos root)).trans
    (M.degreeTwoVertexWalkEquiv hdegree hconn (Quotient.mk M.halfedgeSetoid root))

/-- The chart is the original flag power, without choosing a colour period. -/
theorem degreeTwoCycleVertexEquiv_eq_flag_power (z : ZMod V) :
    M.degreeTwoCycleVertexEquiv hdegree hconn root z =
      Quotient.mk M.vertexSetoid (((M.r1 * M.r0) ^ z.val) root) := by
  change M.degreeTwoVertexWalkEquiv hdegree hconn
      (Quotient.mk M.halfedgeSetoid root)
      (cyclePositionIndex V (M.degreeTwoCycle_vertexCard_pos root) z) = _
  rw [M.degreeTwoVertexWalkEquiv_apply, cyclePositionIndex_val, M.degreeTwoNext_pow_mk]
  rfl

@[simp] theorem degreeTwoCycleVertexEquiv_zero :
    M.degreeTwoCycleVertexEquiv hdegree hconn root 0 =
      Quotient.mk M.vertexSetoid root := by
  rw [M.degreeTwoCycleVertexEquiv_eq_flag_power, ZMod.val_zero, pow_zero]
  rfl

/-- Bounded representatives agree with the certified incidence-walk coordinates. -/
theorem degreeTwoCycleVertexEquiv_natCast (i : Fin V) :
    M.degreeTwoCycleVertexEquiv hdegree hconn root (i.val : ZMod V) =
      M.degreeTwoVertexWalkEquiv hdegree hconn
        (Quotient.mk M.halfedgeSetoid root) i := by
  have hi : cyclePositionIndex V (M.degreeTwoCycle_vertexCard_pos root)
      (i.val : ZMod V) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  change M.degreeTwoVertexWalkEquiv hdegree hconn
      (Quotient.mk M.halfedgeSetoid root)
      (cyclePositionIndex V (M.degreeTwoCycle_vertexCard_pos root) (i.val : ZMod V)) = _
  rw [hi]

private theorem degreeTwoCycleVertexEquiv_flag (z : ZMod V) (b c : Bool) :
    (Quotient.mk M.vertexSetoid (M.degreeTwoCycleFlag root
      (cyclePositionIndex V (M.degreeTwoCycle_vertexCard_pos root) z, b, c)) : M.Vertex) =
      M.degreeTwoCycleVertexEquiv hdegree hconn root z :=
  M.degreeTwoCycleFlag_vertex hdegree hconn root _

private theorem degreeTwoCycleVertexEquiv_next (z : ZMod V) :
    (Quotient.mk M.vertexSetoid (M.r0 (M.degreeTwoCycleFlag root
      (cyclePositionIndex V (M.degreeTwoCycle_vertexCard_pos root) z, false, false))) :
        M.Vertex) = M.degreeTwoCycleVertexEquiv hdegree hconn root (z + 1) := by
  rw [M.degreeTwoCycleFlag_step hdegree hconn root,
    M.degreeTwoCycleFlag_vertex hdegree hconn root]
  change M.degreeTwoVertexWalkEquiv hdegree hconn
      (Quotient.mk M.halfedgeSetoid root)
      (CycleFlagCoordinates.next (M.degreeTwoCycle_vertexCard_pos root)
        (cyclePositionIndex V (M.degreeTwoCycle_vertexCard_pos root) z)) =
    M.degreeTwoVertexWalkEquiv hdegree hconn
      (Quotient.mk M.halfedgeSetoid root)
      (cyclePositionIndex V (M.degreeTwoCycle_vertexCard_pos root) (z + 1))
  rw [cyclePositionIndex_next]

private theorem degreeTwoCycleVertexEquiv_prev (z : ZMod V) :
    (Quotient.mk M.vertexSetoid (M.r0 (M.r1 (M.degreeTwoCycleFlag root
      (cyclePositionIndex V (M.degreeTwoCycle_vertexCard_pos root) z, false, false)))) :
        M.Vertex) = M.degreeTwoCycleVertexEquiv hdegree hconn root (z - 1) := by
  rw [← M.degreeTwoCycleFlag_r1 hdegree root
    (cyclePositionIndex V (M.degreeTwoCycle_vertexCard_pos root) z) false false]
  change (Quotient.mk M.vertexSetoid (M.r0 (M.degreeTwoCycleFlag root
      (cyclePositionIndex V (M.degreeTwoCycle_vertexCard_pos root) z, true, false))) :
        M.Vertex) = M.degreeTwoCycleVertexEquiv hdegree hconn root (z - 1)
  rw [M.degreeTwoCycleFlag_step_back hdegree hconn root,
    M.degreeTwoCycleFlag_vertex hdegree hconn root]
  change M.degreeTwoVertexWalkEquiv hdegree hconn
      (Quotient.mk M.halfedgeSetoid root)
      (CycleFlagCoordinates.prev (M.degreeTwoCycle_vertexCard_pos root)
        (cyclePositionIndex V (M.degreeTwoCycle_vertexCard_pos root) z)) =
    M.degreeTwoVertexWalkEquiv hdegree hconn
      (Quotient.mk M.halfedgeSetoid root)
      (cyclePositionIndex V (M.degreeTwoCycle_vertexCard_pos root) (z - 1))
  rw [cyclePositionIndex_prev]

variable {K : ℕ}

/-- Read the supplied bounded vertex colour at its actual rooted position. -/
def degreeTwoCycleColors (level : M.Vertex → Fin (K + 1)) : ZMod V → Fin (K + 1) :=
  fun z => level (M.degreeTwoCycleVertexEquiv hdegree hconn root z)

@[simp] theorem degreeTwoCycleColors_zero (level : M.Vertex → Fin (K + 1)) :
    M.degreeTwoCycleColors hdegree hconn root level 0 =
      level (Quotient.mk M.vertexSetoid root) := by
  simp only [degreeTwoCycleColors, M.degreeTwoCycleVertexEquiv_zero]

/-- Unit steps are inherited from the actual original edge traversal. -/
theorem degreeTwoCycleColors_unitSteps (level : M.Vertex → Fin (K + 1))
    (hunit : ∀ f : α,
      (level (Quotient.mk M.vertexSetoid f)).val + 1 =
          (level (Quotient.mk M.vertexSetoid (M.r0 f))).val ∨
      (level (Quotient.mk M.vertexSetoid (M.r0 f))).val + 1 =
          (level (Quotient.mk M.vertexSetoid f)).val) :
    CycleColorBlocks.CyclicUnitSteps (M.degreeTwoCycleColors hdegree hconn root level) := by
  intro z
  let f := M.degreeTwoCycleFlag root
    (cyclePositionIndex V (M.degreeTwoCycle_vertexCard_pos root) z, false, false)
  have hf : (Quotient.mk M.vertexSetoid f : M.Vertex) =
      M.degreeTwoCycleVertexEquiv hdegree hconn root z :=
    M.degreeTwoCycleVertexEquiv_flag hdegree hconn root z false false
  have hn : (Quotient.mk M.vertexSetoid (M.r0 f) : M.Vertex) =
      M.degreeTwoCycleVertexEquiv hdegree hconn root (z + 1) :=
    M.degreeTwoCycleVertexEquiv_next hdegree hconn root z
  have hu := hunit f
  rw [hf, hn] at hu
  change (level (M.degreeTwoCycleVertexEquiv hdegree hconn root (z + 1))).val =
      (level (M.degreeTwoCycleVertexEquiv hdegree hconn root z)).val + 1 ∨
    (level (M.degreeTwoCycleVertexEquiv hdegree hconn root z)).val =
      (level (M.degreeTwoCycleVertexEquiv hdegree hconn root (z + 1))).val + 1
  exact hu.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)

/-- The two literal word neighbours are exactly the two original incident edges. -/
theorem degreeTwoCycleColors_isLower_iff (level : M.Vertex → Fin (K + 1)) (z : ZMod V) :
    CycleColorBlocks.IsLower (M.degreeTwoCycleColors hdegree hconn root level) z ↔
      M.IsLowerVertex (fun v => (level v).val)
        (M.degreeTwoCycleVertexEquiv hdegree hconn root z) := by
  let f := M.degreeTwoCycleFlag root
    (cyclePositionIndex V (M.degreeTwoCycle_vertexCard_pos root) z, false, false)
  have hf : (Quotient.mk M.vertexSetoid f : M.Vertex) =
      M.degreeTwoCycleVertexEquiv hdegree hconn root z :=
    M.degreeTwoCycleVertexEquiv_flag hdegree hconn root z false false
  have hn : (Quotient.mk M.vertexSetoid (M.r0 f) : M.Vertex) =
      M.degreeTwoCycleVertexEquiv hdegree hconn root (z + 1) :=
    M.degreeTwoCycleVertexEquiv_next hdegree hconn root z
  have hp : (Quotient.mk M.vertexSetoid (M.r0 (M.r1 f)) : M.Vertex) =
      M.degreeTwoCycleVertexEquiv hdegree hconn root (z - 1) :=
    M.degreeTwoCycleVertexEquiv_prev hdegree hconn root z
  have hlow := M.isLowerVertex_iff_corner_neighbors (fun v => (level v).val) f (hdegree _)
  rw [hf, hn, hp] at hlow
  change ((level (M.degreeTwoCycleVertexEquiv hdegree hconn root (z - 1))).val =
        (level (M.degreeTwoCycleVertexEquiv hdegree hconn root z)).val + 1 ∧
      (level (M.degreeTwoCycleVertexEquiv hdegree hconn root (z + 1))).val =
        (level (M.degreeTwoCycleVertexEquiv hdegree hconn root z)).val + 1) ↔ _
  exact and_comm.trans hlow.symm

/-- The literal lower positions and actual lower vertices are in bijection. -/
def degreeTwoCycleLowerEquiv (level : M.Vertex → Fin (K + 1)) :
    CycleColorBlocks.lowerSet (M.degreeTwoCycleColors hdegree hconn root level) ≃
      M.LowerVertices (fun v => (level v).val) :=
  (M.degreeTwoCycleVertexEquiv hdegree hconn root).subtypeEquiv fun z =>
    M.degreeTwoCycleColors_isLower_iff hdegree hconn root level z

/-- This is the same actual lower count used in the corner-cut identities. -/
theorem degreeTwoCycleColors_lower_card (level : M.Vertex → Fin (K + 1)) :
    Nat.card (CycleColorBlocks.lowerSet (M.degreeTwoCycleColors hdegree hconn root level)) =
      Nat.card (M.LowerVertices (fun v => (level v).val)) :=
  Nat.card_congr (M.degreeTwoCycleLowerEquiv hdegree hconn root level)

theorem degreeTwoCycleColors_isLower_zero (level : M.Vertex → Fin (K + 1))
    (hroot : M.IsLowerVertex (fun v => (level v).val) (Quotient.mk M.vertexSetoid root)) :
    CycleColorBlocks.IsLower (M.degreeTwoCycleColors hdegree hconn root level) 0 := by
  apply (M.degreeTwoCycleColors_isLower_iff hdegree hconn root level 0).mpr
  rw [M.degreeTwoCycleVertexEquiv_zero]
  exact hroot

theorem degreeTwoCycleColors_lowerSet_nonempty (level : M.Vertex → Fin (K + 1))
    (hunit : ∀ f : α,
      (level (Quotient.mk M.vertexSetoid f)).val + 1 =
          (level (Quotient.mk M.vertexSetoid (M.r0 f))).val ∨
      (level (Quotient.mk M.vertexSetoid (M.r0 f))).val + 1 =
          (level (Quotient.mk M.vertexSetoid f)).val) :
    (CycleColorBlocks.lowerSet (M.degreeTwoCycleColors hdegree hconn root level)).Nonempty := by
  letI : NeZero V := ⟨Nat.ne_of_gt (M.degreeTwoCycle_vertexCard_pos root)⟩
  exact CycleColorBlocks.lowerSet_nonempty
    (M.degreeTwoCycleColors_unitSteps hdegree hconn root level hunit)

theorem degreeTwoCycleColors_lower_card_pos (level : M.Vertex → Fin (K + 1))
    (hunit : ∀ f : α,
      (level (Quotient.mk M.vertexSetoid f)).val + 1 =
          (level (Quotient.mk M.vertexSetoid (M.r0 f))).val ∨
      (level (Quotient.mk M.vertexSetoid (M.r0 f))).val + 1 =
          (level (Quotient.mk M.vertexSetoid f)).val) :
    0 < Nat.card (CycleColorBlocks.lowerSet (M.degreeTwoCycleColors hdegree hconn root level)) := by
  letI : NeZero V := ⟨Nat.ne_of_gt (M.degreeTwoCycle_vertexCard_pos root)⟩
  obtain ⟨z, hz⟩ := M.degreeTwoCycleColors_lowerSet_nonempty hdegree hconn root level hunit
  letI : Nonempty (CycleColorBlocks.lowerSet (M.degreeTwoCycleColors hdegree hconn root level)) :=
    ⟨⟨z, hz⟩⟩
  exact Nat.card_pos

include hdegree hconn root in
theorem degreeTwoCycleLower_card_pos (level : M.Vertex → Fin (K + 1))
    (hunit : ∀ f : α,
      (level (Quotient.mk M.vertexSetoid f)).val + 1 =
          (level (Quotient.mk M.vertexSetoid (M.r0 f))).val ∨
      (level (Quotient.mk M.vertexSetoid (M.r0 f))).val + 1 =
          (level (Quotient.mk M.vertexSetoid f)).val) :
    0 < Nat.card (M.LowerVertices (fun v => (level v).val)) := by
  rw [← M.degreeTwoCycleColors_lower_card hdegree hconn root level]
  exact M.degreeTwoCycleColors_lower_card_pos hdegree hconn root level hunit

/-- Both actual corner occurrences at every lower vertex are retained in the cut count. -/
theorem degreeTwoCycleColors_lowerCornerCuts_card (level : M.Vertex → Fin (K + 1)) :
    Nat.card (M.LowerCornerCuts (fun v => (level v).val)) =
      2 * Nat.card
        (CycleColorBlocks.lowerSet (M.degreeTwoCycleColors hdegree hconn root level)) := by
  have h := M.card_lowerCornerCuts hdegree (fun v => (level v).val)
  simp only [Fintype.card_eq_nat_card] at h
  rw [← M.degreeTwoCycleColors_lower_card hdegree hconn root level] at h
  exact h

/-- Package the actual rooted core directly in the certified literal-word carrier. -/
def degreeTwoCycleActualRootedWord (level : M.Vertex → Fin (K + 1))
    (hunit : ∀ f : α,
      (level (Quotient.mk M.vertexSetoid f)).val + 1 =
          (level (Quotient.mk M.vertexSetoid (M.r0 f))).val ∨
      (level (Quotient.mk M.vertexSetoid (M.r0 f))).val + 1 =
          (level (Quotient.mk M.vertexSetoid f)).val)
    (hroot : M.IsLowerVertex (fun v => (level v).val) (Quotient.mk M.vertexSetoid root)) :
    CycleBlockWords.ActualRootedWords K
      (Nat.card (M.LowerVertices (fun v => (level v).val))) V :=
  ⟨M.degreeTwoCycleColors hdegree hconn root level,
    M.degreeTwoCycleColors_unitSteps hdegree hconn root level hunit,
    M.degreeTwoCycleColors_isLower_zero hdegree hconn root level hroot,
    M.degreeTwoCycleColors_lower_card hdegree hconn root level⟩

end FlagMap
end
end GinibreProducts.Ribbon
