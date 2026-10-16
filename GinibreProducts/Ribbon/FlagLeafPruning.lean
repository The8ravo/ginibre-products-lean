import GinibreProducts.Ribbon.Flags
import GinibreProducts.Ribbon.FaceOrientation
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Card

/-!
# Removing an actual ribbon leaf

The leaf vertex has the two flags `c` and `r2 c`.  Removing its whole edge
strip deletes four flags.  Conjugating the old corner involution by one
transposition joins the two surviving corner ends.  This construction keeps
the strip involution, including all twists, on every surviving flag.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type*} (M : FlagMap α)

/-- The two explicit local conditions for a nonisolated ribbon leaf. -/
structure LocalLeafData where
  c : α
  leaf : M.r1 c = M.r2 c
  nonisolated : M.r1 (M.r0 c) ≠ M.r2 (M.r0 c)

namespace LocalLeafData

variable {M} (D : M.LocalLeafData)

def tip : α := M.r2 D.c
def a : α := M.r0 D.c
def b : α := M.r2 D.a
def x : α := M.r1 D.a
def y : α := M.r1 D.b

/-- Exactly the four flags of the removed edge strip. -/
def removed (f : α) : Prop :=
  f = D.c ∨ f = D.tip ∨ f = D.a ∨ f = D.b

abbrev Alive := {f : α // ¬ D.removed f}

noncomputable instance instFintypeAlive [Fintype α] : Fintype D.Alive :=
  Fintype.ofFinite _

@[simp] theorem r0_a : M.r0 D.a = D.c := M.involutive0 D.c
@[simp] theorem r0_tip : M.r0 D.tip = D.b := M.commute02 D.c
@[simp] theorem r0_b : M.r0 D.b = D.tip := by
  rw [← D.r0_tip, M.involutive0]
@[simp] theorem r2_tip : M.r2 D.tip = D.c := M.involutive2 D.c
@[simp] theorem r2_b : M.r2 D.b = D.a := M.involutive2 D.a
@[simp] theorem r1_c : M.r1 D.c = D.tip := D.leaf
@[simp] theorem r1_tip : M.r1 D.tip = D.c := by
  rw [← D.r1_c, M.involutive1]
@[simp] theorem r1_x : M.r1 D.x = D.a := M.involutive1 D.a
@[simp] theorem r1_y : M.r1 D.y = D.b := M.involutive1 D.b

theorem a_ne_c : D.a ≠ D.c := M.free0 D.c
theorem tip_ne_c : D.tip ≠ D.c := M.free2 D.c
theorem a_ne_tip : D.a ≠ D.tip := M.separated02 D.c
theorem b_ne_c : D.b ≠ D.c := by
  rw [← D.r0_tip]
  exact M.r0_r2_ne D.c
theorem b_ne_tip : D.b ≠ D.tip := by
  rw [← D.r0_tip]
  exact M.free0 D.tip
theorem b_ne_a : D.b ≠ D.a := M.free2 D.a
theorem x_ne_b : D.x ≠ D.b := D.nonisolated
theorem x_ne_y : D.x ≠ D.y := by
  intro h
  exact D.b_ne_a (M.r1.injective h).symm

theorem x_alive : ¬ D.removed D.x := by
  intro h
  rcases h with h | h | h | h
  · have hh := congrArg M.r1 h
    rw [D.r1_x, D.r1_c] at hh
    exact D.a_ne_tip hh
  · have hh := congrArg M.r1 h
    rw [D.r1_x, D.r1_tip] at hh
    exact D.a_ne_c hh
  · exact M.free1 D.a h
  · exact D.x_ne_b h

theorem y_alive : ¬ D.removed D.y := by
  intro h
  rcases h with h | h | h | h
  · have hh := congrArg M.r1 h
    rw [D.r1_y, D.r1_c] at hh
    exact D.b_ne_tip hh
  · have hh := congrArg M.r1 h
    rw [D.r1_y, D.r1_tip] at hh
    exact D.b_ne_c hh
  · have hh := congrArg M.r1 h
    rw [D.r1_y] at hh
    exact D.x_ne_b hh.symm
  · exact M.free1 D.b h

theorem removed_r0_of_removed {f : α} (hf : D.removed f) :
    D.removed (M.r0 f) := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr D.r0_tip))
  · exact Or.inl D.r0_a
  · exact Or.inr (Or.inl D.r0_b)

theorem removed_r2_of_removed {f : α} (hf : D.removed f) :
    D.removed (M.r2 f) := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl D.r2_tip
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl D.r2_b))

theorem removed_r0_iff (f : α) : D.removed (M.r0 f) ↔ D.removed f := by
  constructor
  · intro h
    have hh := D.removed_r0_of_removed h
    rw [M.involutive0 f] at hh
    exact hh
  · exact D.removed_r0_of_removed

theorem removed_r2_iff (f : α) : D.removed (M.r2 f) ↔ D.removed f := by
  constructor
  · intro h
    have hh := D.removed_r2_of_removed h
    rw [M.involutive2 f] at hh
    exact hh
  · exact D.removed_r2_of_removed

/-- Swap the old boundary partner `b` with the surviving corner end `x`. -/
noncomputable def spliceSwap : Equiv.Perm α := by
  classical
  exact Equiv.swap D.b D.x

theorem spliceSwap_apply [DecidableEq α] (f : α) :
    D.spliceSwap f = if f = D.b then D.x else if f = D.x then D.b else f := by
  classical
  by_cases hb : f = D.b <;> by_cases hx : f = D.x <;>
    simp [spliceSwap, Equiv.swap_apply_def, hb, hx, D.x_ne_b]

@[simp] theorem spliceSwap_b : D.spliceSwap D.b = D.x := by
  classical
  simp [spliceSwap]

@[simp] theorem spliceSwap_x : D.spliceSwap D.x = D.b := by
  classical
  simp [spliceSwap]

theorem spliceSwap_of_ne {f : α} (hb : f ≠ D.b) (hx : f ≠ D.x) :
    D.spliceSwap f = f := by
  classical
  rw [D.spliceSwap_apply]
  simp only [if_neg hb, if_neg hx]

theorem spliceSwap_involutive : Function.Involutive D.spliceSwap := by
  classical
  intro f
  exact Equiv.swap_apply_self D.b D.x f

theorem spliceSwap_symm : D.spliceSwap.symm = D.spliceSwap := by
  apply Equiv.ext
  intro f
  apply D.spliceSwap.injective
  rw [Equiv.apply_symm_apply, D.spliceSwap_involutive]

/-- Conjugation preserves both involutivity and the absence of fixed flags. -/
noncomputable def raw1 : Equiv.Perm α :=
  D.spliceSwap.trans (M.r1.trans D.spliceSwap.symm)

theorem raw1_apply (f : α) :
    D.raw1 f = D.spliceSwap (M.r1 (D.spliceSwap f)) := by
  change D.spliceSwap.symm (M.r1 (D.spliceSwap f)) = _
  rw [D.spliceSwap_symm]

theorem raw1_involutive : Function.Involutive D.raw1 := by
  intro f
  change D.spliceSwap.symm (M.r1
    (D.spliceSwap (D.spliceSwap.symm (M.r1 (D.spliceSwap f))))) = f
  rw [Equiv.apply_symm_apply, M.involutive1, Equiv.symm_apply_apply]

theorem raw1_free (f : α) : D.raw1 f ≠ f := by
  intro h
  have hh := congrArg D.spliceSwap h
  change D.spliceSwap (D.spliceSwap.symm (M.r1 (D.spliceSwap f))) =
    D.spliceSwap f at hh
  rw [Equiv.apply_symm_apply] at hh
  exact M.free1 _ hh

@[simp] theorem raw1_c : D.raw1 D.c = D.tip := by
  rw [D.raw1_apply,
    D.spliceSwap_of_ne D.b_ne_c.symm (fun h => D.x_alive (Or.inl h.symm)),
    D.r1_c,
    D.spliceSwap_of_ne D.b_ne_tip.symm
      (fun h => D.x_alive (Or.inr (Or.inl h.symm)))]

@[simp] theorem raw1_tip : D.raw1 D.tip = D.c := by
  have h := D.raw1_involutive D.c
  rw [D.raw1_c] at h
  exact h

@[simp] theorem raw1_a : D.raw1 D.a = D.b := by
  rw [D.raw1_apply,
    D.spliceSwap_of_ne D.b_ne_a.symm
      (fun h => D.x_alive (Or.inr (Or.inr (Or.inl h.symm))))]
  exact D.spliceSwap_x

@[simp] theorem raw1_b : D.raw1 D.b = D.a := by
  have h := D.raw1_involutive D.a
  rw [D.raw1_a] at h
  exact h

@[simp] theorem raw1_x : D.raw1 D.x = D.y := by
  rw [D.raw1_apply, D.spliceSwap_x]
  exact D.spliceSwap_of_ne
    (fun h => D.y_alive (Or.inr (Or.inr (Or.inr h)))) D.x_ne_y.symm

@[simp] theorem raw1_y : D.raw1 D.y = D.x := by
  have h := D.raw1_involutive D.x
  rw [D.raw1_x] at h
  exact h

theorem raw1_eq_r1_of_ne {f : α} (hf : ¬ D.removed f)
    (hx : f ≠ D.x) (hy : f ≠ D.y) : D.raw1 f = M.r1 f := by
  have hb : f ≠ D.b := fun h => hf (Or.inr (Or.inr (Or.inr h)))
  have hrb : M.r1 f ≠ D.b := by
    intro h
    have hh := congrArg M.r1 h
    rw [M.involutive1] at hh
    exact hy hh
  have hrx : M.r1 f ≠ D.x := by
    intro h
    have hh := congrArg M.r1 h
    rw [M.involutive1, D.r1_x] at hh
    exact hf (Or.inr (Or.inr (Or.inl hh)))
  rw [D.raw1_apply, D.spliceSwap_of_ne hb hx, D.spliceSwap_of_ne hrb hrx]

theorem removed_raw1_of_removed {f : α} (hf : D.removed f) :
    D.removed (D.raw1 f) := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl D.raw1_c)
  · exact Or.inl D.raw1_tip
  · exact Or.inr (Or.inr (Or.inr D.raw1_a))
  · exact Or.inr (Or.inr (Or.inl D.raw1_b))

theorem removed_raw1_iff (f : α) : D.removed (D.raw1 f) ↔ D.removed f := by
  constructor
  · intro h
    have hh := D.removed_raw1_of_removed h
    rw [D.raw1_involutive f] at hh
    exact hh
  · exact D.removed_raw1_of_removed

def r0 : Equiv.Perm D.Alive where
  toFun f := ⟨M.r0 f.val, fun h => f.property ((D.removed_r0_iff _).mp h)⟩
  invFun f := ⟨M.r0 f.val, fun h => f.property ((D.removed_r0_iff _).mp h)⟩
  left_inv f := Subtype.ext (M.involutive0 f.val)
  right_inv f := Subtype.ext (M.involutive0 f.val)

noncomputable def r1 : Equiv.Perm D.Alive where
  toFun f := ⟨D.raw1 f.val, fun h => f.property ((D.removed_raw1_iff _).mp h)⟩
  invFun f := ⟨D.raw1 f.val, fun h => f.property ((D.removed_raw1_iff _).mp h)⟩
  left_inv f := Subtype.ext (D.raw1_involutive f.val)
  right_inv f := Subtype.ext (D.raw1_involutive f.val)

def r2 : Equiv.Perm D.Alive where
  toFun f := ⟨M.r2 f.val, fun h => f.property ((D.removed_r2_iff _).mp h)⟩
  invFun f := ⟨M.r2 f.val, fun h => f.property ((D.removed_r2_iff _).mp h)⟩
  left_inv f := Subtype.ext (M.involutive2 f.val)
  right_inv f := Subtype.ext (M.involutive2 f.val)

/-- The actual pruned map, after deleting the four leaf-edge flags. -/
noncomputable def map : FlagMap D.Alive where
  r0 := D.r0
  r1 := D.r1
  r2 := D.r2
  involutive0 f := Subtype.ext (M.involutive0 f.val)
  involutive1 f := Subtype.ext (D.raw1_involutive f.val)
  involutive2 f := Subtype.ext (M.involutive2 f.val)
  free0 f h := M.free0 f.val (congrArg Subtype.val h)
  free1 f h := D.raw1_free f.val (congrArg Subtype.val h)
  free2 f h := M.free2 f.val (congrArg Subtype.val h)
  commute02 f := Subtype.ext (M.commute02 f.val)
  separated02 f h := M.separated02 f.val (congrArg Subtype.val h)

/-- Retraction used for face transport.  Both removed center flags travel
through their old edge and corner; the other removed flags cross a corner. -/
noncomputable def retract (f : α) : D.Alive := by
  classical
  exact if h : f = D.c ∨ f = D.a then ⟨D.x, D.x_alive⟩
    else if h' : f = D.tip ∨ f = D.b then ⟨D.y, D.y_alive⟩
    else ⟨f, by
      intro hf
      rcases hf with hf | hf | hf | hf
      · exact h (Or.inl hf)
      · exact h' (Or.inl hf)
      · exact h (Or.inr hf)
      · exact h' (Or.inr hf)⟩

@[simp] theorem retract_val_c : (D.retract D.c).val = D.x := by
  classical
  simp [retract]

@[simp] theorem retract_val_a : (D.retract D.a).val = D.x := by
  classical
  simp [retract]

@[simp] theorem retract_val_tip : (D.retract D.tip).val = D.y := by
  classical
  simp [retract, D.tip_ne_c, D.a_ne_tip.symm]

@[simp] theorem retract_val_b : (D.retract D.b).val = D.y := by
  classical
  simp [retract, D.b_ne_c, D.b_ne_a]

theorem retract_val_of_alive {f : α} (hf : ¬ D.removed f) :
    (D.retract f).val = f := by
  classical
  have h : ¬ (f = D.c ∨ f = D.a) := by
    rintro (h | h)
    · exact hf (Or.inl h)
    · exact hf (Or.inr (Or.inr (Or.inl h)))
  have h' : ¬ (f = D.tip ∨ f = D.b) := by
    rintro (h | h)
    · exact hf (Or.inr (Or.inl h))
    · exact hf (Or.inr (Or.inr (Or.inr h)))
  simp only [retract, dif_neg h, dif_neg h']

theorem retract_alive (f : D.Alive) : D.retract f.val = f :=
  Subtype.ext (D.retract_val_of_alive f.property)

theorem old_face_retract (f : α) : M.faceSetoid f (D.retract f).val := by
  classical
  by_cases hf : D.removed f
  · rcases hf with rfl | rfl | rfl | rfl
    · rw [D.retract_val_c]
      exact M.faceSetoid.trans (M.face_r0 D.c) (M.face_r1 D.a)
    · rw [D.retract_val_tip]
      have h0 := M.face_r0 D.tip
      rw [D.r0_tip] at h0
      exact M.faceSetoid.trans h0 (M.face_r1 D.b)
    · rw [D.retract_val_a]
      exact M.face_r1 D.a
    · rw [D.retract_val_b]
      exact M.face_r1 D.b
  · rw [D.retract_val_of_alive hf]
    exact M.faceSetoid.refl _

/-- Face orientation reverses across both the side and corner involution.
The strip involution is allowed to preserve or reverse it. -/
theorem orientation_b (o : α → Bool)
    (h0 : ∀ f, o (M.r0 f) = !(o f))
    (h1 : ∀ f, o (M.r1 f) = !(o f)) :
    o D.b = !(o D.a) := by
  have hc : o D.tip = !(o D.c) := by
    rw [← D.r1_c]
    exact h1 D.c
  calc
    o D.b = !(o D.tip) := by rw [← D.r0_tip]; exact h0 D.tip
    _ = !(o D.a) := by rw [hc, show o D.a = !(o D.c) from h0 D.c]

theorem orientation_y (o : α → Bool)
    (h0 : ∀ f, o (M.r0 f) = !(o f))
    (h1 : ∀ f, o (M.r1 f) = !(o f)) :
    o D.y = !(o D.x) := by
  have hx : o D.x = !(o D.a) := h1 D.a
  have hy : o D.y = !(o D.b) := h1 D.b
  rw [hy, hx, D.orientation_b o h0 h1]

/-- The surviving boundary carries its inherited prescribed face orientation. -/
theorem raw1_orientation (o : α → Bool)
    (h0 : ∀ f, o (M.r0 f) = !(o f))
    (h1 : ∀ f, o (M.r1 f) = !(o f))
    {f : α} (hf : ¬ D.removed f) :
    o (D.raw1 f) = !(o f) := by
  by_cases hx : f = D.x
  · subst f
    rw [D.raw1_x]
    exact D.orientation_y o h0 h1
  · by_cases hy : f = D.y
    · subst f
      rw [D.raw1_y, D.orientation_y o h0 h1]
      simp
    · rw [D.raw1_eq_r1_of_ne hf hx hy]
      exact h1 f

theorem map_r0_orientation (o : α → Bool)
    (h0 : ∀ f, o (M.r0 f) = !(o f)) (f : D.Alive) :
    o (D.map.r0 f).val = !(o f.val) := h0 f.val

theorem map_r1_orientation (o : α → Bool)
    (h0 : ∀ f, o (M.r0 f) = !(o f))
    (h1 : ∀ f, o (M.r1 f) = !(o f)) (f : D.Alive) :
    o (D.map.r1 f).val = !(o f.val) :=
  D.raw1_orientation o h0 h1 f.property

/-- Restrict the prescribed face directions to the surviving boundary. -/
noncomputable def faceOrientation (O : GinibreProducts.Ribbon.FaceOrientation M) :
    GinibreProducts.Ribbon.FaceOrientation D.map where
  endpoint f := O.endpoint f.val
  along := D.map_r0_orientation O.endpoint O.along
  corner := D.map_r1_orientation O.endpoint O.along O.corner

theorem removed_iff_mem_edgeFlags [DecidableEq α] (f : α) :
    D.removed f ↔ f ∈ M.edgeFlags D.c := by
  simp only [removed, FlagMap.edgeFlags, Finset.mem_insert, Finset.mem_singleton]
  rw [M.commute02 D.c]
  simp only [a, b, tip, or_assoc, or_left_comm, or_comm]

theorem card_alive_lt [Fintype α] : Fintype.card D.Alive < Fintype.card α := by
  exact Fintype.card_subtype_lt (x := D.c) (by
    intro h
    exact h (Or.inl rfl))

/-- Leaf removal deletes exactly the four flags of one edge strip. -/
theorem card_alive_add_four [Fintype α] :
    Fintype.card D.Alive + 4 = Fintype.card α := by
  classical
  have hfilter : (Finset.univ.filter D.removed) = M.edgeFlags D.c := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      D.removed_iff_mem_edgeFlags]
  have hremoved : Fintype.card {f : α // D.removed f} = 4 := by
    rw [Fintype.card_subtype, hfilter, M.card_edgeFlags]
  have hle : 4 ≤ Fintype.card α := by
    simpa only [hremoved] using Fintype.card_subtype_le D.removed
  change Fintype.card {f : α // ¬ D.removed f} + 4 = Fintype.card α
  rw [Fintype.card_subtype_compl, hremoved]
  exact Nat.sub_add_cancel hle

end LocalLeafData
end GinibreProducts.Ribbon.FlagMap
