import GinibreProducts.Ribbon.TreeGraph
import GinibreProducts.Ribbon.FlagLeafConstructors

/-!
The actual isolated-edge normal form of a ribbon tree. Its four flags are
the four distinct occurrences of its sole strip. At both endpoints the
corner move equals the strip move, and the full four-flag orbit is one
actual face class.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type} (M : FlagMap α) [Fintype α]

/-- A map with one actual edge has two actual half-edges. -/
theorem oneEdge_card_halfedge (hedge : M.toMultigraph.edgeCount = 1) :
    Fintype.card M.toMultigraph.Dart = 2 := by
  have h := M.toMultigraph.card_dart_eq_two_mul_edgeCount
  rw [hedge] at h
  exact h

/-- The presence of the sole strip supplies an actual flag. -/
theorem oneEdge_nonempty (hedge : M.toMultigraph.edgeCount = 1) :
    Nonempty α := by
  have hpos : 0 < Fintype.card M.toMultigraph.Dart := by
    rw [M.oneEdge_card_halfedge hedge]
    decide
  obtain ⟨d⟩ := Fintype.card_pos_iff.mp hpos
  obtain ⟨c, _⟩ := Quotient.exists_rep (show M.Halfedge from d)
  exact ⟨c⟩

/-- Every flag belongs to the explicit four-flag orbit of the sole strip. -/
theorem oneEdge_flag_cases (hedge : M.toMultigraph.edgeCount = 1) (c f : α) :
    f = c ∨ f = M.r0 c ∨ f = M.r2 c ∨ f = M.r0 (M.r2 c) := by
  classical
  let d0 : M.toMultigraph.Dart := Quotient.mk M.halfedgeSetoid c
  let d1 : M.toMultigraph.Dart := Quotient.mk M.halfedgeSetoid (M.r0 c)
  let df : M.toMultigraph.Dart := Quotient.mk M.halfedgeSetoid f
  have hne : d0 ≠ d1 := (M.halfedge_r0_ne c).symm
  have htwo : df = d0 ∨ df = d1 := by
    by_cases h0 : df = d0
    · exact Or.inl h0
    by_cases h1 : df = d1
    · exact Or.inr h1
    have hthree : 2 < (Finset.univ : Finset M.toMultigraph.Dart).card :=
      Finset.two_lt_card_iff.mpr
        ⟨d0, d1, df, Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _,
          hne, (fun h => h0 (Eq.symm h)), (fun h => h1 (Eq.symm h))⟩
    have hcard := M.oneEdge_card_halfedge hedge
    simp only [Finset.card_univ] at hthree
    omega
  rcases htwo with hf | hf
  · rcases (M.halfedge_mk_eq_iff f c).mp hf with hf | hf
    · exact Or.inl hf
    · have hf' : f = M.r2 c := by
        have hh := congrArg M.r2 hf
        rw [M.involutive2 f] at hh
        exact hh
      exact Or.inr (Or.inr (Or.inl hf'))
  · rcases (M.halfedge_mk_eq_iff f (M.r0 c)).mp hf with hf | hf
    · exact Or.inr (Or.inl hf)
    · have hf'' : f = M.r0 (M.r2 c) := by
        have hh := congrArg M.r2 hf
        rw [M.involutive2 f, ← M.commute02 c] at hh
        exact hh
      exact Or.inr (Or.inr (Or.inr hf''))

/-- The actual strip orbit exhausts the flag set. -/
theorem oneEdge_edgeFlags_eq_univ [DecidableEq α]
    (hedge : M.toMultigraph.edgeCount = 1) (c : α) :
    M.edgeFlags c = Finset.univ := by
  ext f
  simp only [Finset.mem_univ, iff_true]
  simpa only [edgeFlags, Finset.mem_insert, Finset.mem_singleton] using
    M.oneEdge_flag_cases hedge c f

/-- Counting the actual strip orbit gives exactly four flags. -/
theorem oneEdge_card_flags (hedge : M.toMultigraph.edgeCount = 1) (c : α) :
    Fintype.card α = 4 := by
  classical
  have h := M.card_edgeFlags c
  rw [M.oneEdge_edgeFlags_eq_univ hedge c, Finset.card_univ] at h
  exact h

/-- A sole actual strip has four flags, without a chosen base flag. -/
theorem oneEdge_card_flags_eq_four (hedge : M.toMultigraph.edgeCount = 1) :
    Fintype.card α = 4 := by
  obtain ⟨c⟩ := M.oneEdge_nonempty hedge
  exact M.oneEdge_card_flags hedge c

/-- A defect-minus-one, single-edge graph has two actual vertices. -/
theorem tree_oneEdge_card_vertex
    (_hconn : M.toMultigraph.Connected)
    (hdefect : M.toMultigraph.defect = -1)
    (hedge : M.toMultigraph.edgeCount = 1) :
    Fintype.card M.toMultigraph.Vertex = 2 :=
  M.toMultigraph.vertexCard_eq_two_of_edgeCount_eq_one_of_defect_eq_neg_one
    hedge hdefect

/-- Both actual endpoints of an isolated tree edge have degree one. -/
theorem tree_oneEdge_degree_one
    (hconn : M.toMultigraph.Connected)
    (hdefect : M.toMultigraph.defect = -1)
    (hedge : M.toMultigraph.edgeCount = 1) (v : M.toMultigraph.Vertex) :
    M.toMultigraph.degree v = 1 :=
  M.toMultigraph.degree_eq_one_of_connected_of_edgeCount_eq_one_of_defect_eq_neg_one
    hconn hedge hdefect v

/-- The actual corner and strip moves agree at every flag of a tree edge. -/
theorem tree_oneEdge_r1_eq_r2
    (hconn : M.toMultigraph.Connected)
    (hdefect : M.toMultigraph.defect = -1)
    (hedge : M.toMultigraph.edgeCount = 1) (f : α) :
    M.r1 f = M.r2 f :=
  M.r1_eq_r2_of_degree_one f (M.tree_oneEdge_degree_one hconn hdefect hedge _)

/-- The equality of the corner and strip moves is global. -/
theorem tree_oneEdge_r1_eq_r2_perm
    (hconn : M.toMultigraph.Connected)
    (hdefect : M.toMultigraph.defect = -1)
    (hedge : M.toMultigraph.edgeCount = 1) : M.r1 = M.r2 := by
  ext f
  exact M.tree_oneEdge_r1_eq_r2 hconn hdefect hedge f

/-- The four explicit strip flags are in the actual base flag's face. -/
theorem tree_oneEdge_face_base
    (hconn : M.toMultigraph.Connected)
    (hdefect : M.toMultigraph.defect = -1)
    (hedge : M.toMultigraph.edgeCount = 1) (c f : α) :
    M.faceSetoid c f := by
  have h2 : M.faceSetoid c (M.r2 c) := by
    rw [← M.tree_oneEdge_r1_eq_r2 hconn hdefect hedge c]
    exact M.face_r1 c
  have h02 : M.faceSetoid c (M.r0 (M.r2 c)) :=
    M.faceSetoid.trans h2 (M.face_r0 (M.r2 c))
  rcases M.oneEdge_flag_cases hedge c f with rfl | rfl | rfl | rfl
  · exact M.faceSetoid.refl _
  · exact M.face_r0 c
  · exact h2
  · exact h02

/-- The actual sole face, with an actual flag as its inverse representative. -/
noncomputable def tree_oneEdge_faceEquiv_punit
    (hconn : M.toMultigraph.Connected)
    (hdefect : M.toMultigraph.defect = -1)
    (hedge : M.toMultigraph.edgeCount = 1) (c : α) : M.Face ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := Quotient.mk M.faceSetoid c
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h f => exact Quotient.sound (M.tree_oneEdge_face_base hconn hdefect hedge c f)
  right_inv q := by cases q; rfl

@[simp] theorem tree_oneEdge_faceEquiv_punit_symm_unit
    (hconn : M.toMultigraph.Connected)
    (hdefect : M.toMultigraph.defect = -1)
    (hedge : M.toMultigraph.edgeCount = 1) (c : α) :
    (M.tree_oneEdge_faceEquiv_punit hconn hdefect hedge c).symm PUnit.unit =
      Quotient.mk M.faceSetoid c := rfl

/-- Counting the actual face quotient of a tree edge gives one. -/
theorem tree_oneEdge_faceCard
    (hconn : M.toMultigraph.Connected)
    (hdefect : M.toMultigraph.defect = -1)
    (hedge : M.toMultigraph.edgeCount = 1) (c : α) : Nat.card M.Face = 1 := by
  calc
    Nat.card M.Face = Nat.card PUnit.{1} :=
      Nat.card_congr (M.tree_oneEdge_faceEquiv_punit hconn hdefect hedge c)
    _ = 1 := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_unique

/-- The isolated edge is an actual four-flag tree with one face. -/
theorem tree_oneEdge_normal_form
    (hconn : M.toMultigraph.Connected)
    (hdefect : M.toMultigraph.defect = -1)
    (hedge : M.toMultigraph.edgeCount = 1) (c : α) :
    Fintype.card M.toMultigraph.Vertex = 2 ∧ Fintype.card α = 4 ∧
      (∀ v, M.toMultigraph.degree v = 1) ∧ M.r1 = M.r2 ∧
      Nonempty (M.Face ≃ PUnit.{1}) ∧ Nat.card M.Face = 1 := by
  exact ⟨M.tree_oneEdge_card_vertex hconn hdefect hedge,
    M.oneEdge_card_flags hedge c, M.tree_oneEdge_degree_one hconn hdefect hedge,
    M.tree_oneEdge_r1_eq_r2_perm hconn hdefect hedge,
    ⟨M.tree_oneEdge_faceEquiv_punit hconn hdefect hedge c⟩,
    M.tree_oneEdge_faceCard hconn hdefect hedge c⟩

end GinibreProducts.Ribbon.FlagMap
