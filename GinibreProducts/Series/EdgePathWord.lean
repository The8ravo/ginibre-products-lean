import GinibreProducts.Series.EdgePath
import GinibreProducts.Ribbon.ValleyFree

/-!
# Directed states of a unit word

The transfer path records the same chain as the subdivision word. It keeps
the order of all edges and the colors at both ends of every edge.
-/

set_option autoImplicit false

namespace GinibreProducts

open Ribbon.ColorChain Ribbon.OpenChainBlocks

/-- The directed state of a step between two consecutive colors. -/
def edgeStateOfStep {K : ℕ} (a b : Fin (K + 1))
    (h : b.val = a.val + 1 ∨ a.val = b.val + 1) : EdgeState K :=
  if hab : b.val = a.val + 1 then
    (⟨a.val, by have := b.isLt; omega⟩, true)
  else
    (⟨b.val, by have := a.isLt; omega⟩, false)

@[simp] theorem edgeStateOfStep_sourceColor {K : ℕ} (a b : Fin (K + 1))
    (h : b.val = a.val + 1 ∨ a.val = b.val + 1) :
    (edgeStateOfStep a b h).sourceColor = a := by
  unfold edgeStateOfStep
  split
  · apply Fin.ext
    rfl
  · apply Fin.ext
    change b.val + 1 = a.val
    omega

@[simp] theorem edgeStateOfStep_targetColor {K : ℕ} (a b : Fin (K + 1))
    (h : b.val = a.val + 1 ∨ a.val = b.val + 1) :
    (edgeStateOfStep a b h).targetColor = b := by
  unfold edgeStateOfStep
  split
  · apply Fin.ext
    change a.val + 1 = b.val
    omega
  · apply Fin.ext
    rfl

theorem EdgeState.unitStep {K : ℕ} (s : EdgeState K) :
    s.targetColor.val = s.sourceColor.val + 1 ∨
      s.sourceColor.val = s.targetColor.val + 1 := by
  rcases s with ⟨i, b⟩
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

@[simp] theorem edgeStateOfStep_colors {K : ℕ} (s : EdgeState K) :
    edgeStateOfStep s.sourceColor s.targetColor s.unitStep = s := by
  rcases s with ⟨i, b⟩
  cases b
  · simp [edgeStateOfStep, EdgeState.sourceColor, EdgeState.targetColor, Fin.succ]
    omega
  · simp [edgeStateOfStep, EdgeState.sourceColor, EdgeState.targetColor, Fin.succ]

theorem EdgeState.eq_of_colors {K : ℕ} {s t : EdgeState K}
    (hs : s.sourceColor = t.sourceColor) (ht : s.targetColor = t.targetColor) :
    s = t := by
  rw [← edgeStateOfStep_colors s, ← edgeStateOfStep_colors t]
  congr

private theorem unitWord_step {K L : ℕ} (w : UnitWords K L) (i : Fin L) :
    (w.val i.succ).val = (w.val i.castSucc).val + 1 ∨
      (w.val i.castSucc).val = (w.val i.succ).val + 1 := by
  have h := w.property i.val i.isLt
  rwa [show i.val + 1 = i.succ.val from rfl, w.val.extend_fin i.succ,
    show i.val = i.castSucc.val from rfl, w.val.extend_fin i.castSucc] at h

/-- The directed step at an edge position of the original word. -/
def unitWordEdgeState {K L : ℕ} (w : UnitWords K L) (i : Fin L) : EdgeState K :=
  edgeStateOfStep (w.val i.castSucc) (w.val i.succ) (unitWord_step w i)

@[simp] theorem unitWordEdgeState_sourceColor {K L : ℕ} (w : UnitWords K L) (i : Fin L) :
    (unitWordEdgeState w i).sourceColor = w.val i.castSucc := by
  simp [unitWordEdgeState]

@[simp] theorem unitWordEdgeState_targetColor {K L : ℕ} (w : UnitWords K L) (i : Fin L) :
    (unitWordEdgeState w i).targetColor = w.val i.succ := by
  simp [unitWordEdgeState]

namespace EdgePath

variable {K m : ℕ} {s t : EdgeState K}

/-- Read the source of each step and the target of the final step. -/
def colors (p : EdgePath K m s t) : Word K (m + 1) :=
  Fin.lastCases (p.val (Fin.last m)).targetColor (fun i => (p.val i).sourceColor)

@[simp] theorem colors_castSucc (p : EdgePath K m s t) (i : Fin (m + 1)) :
    p.colors i.castSucc = (p.val i).sourceColor := by
  simp [colors]

@[simp] theorem colors_succ (p : EdgePath K m s t) (i : Fin (m + 1)) :
    p.colors i.succ = (p.val i).targetColor := by
  refine Fin.lastCases ?_ (fun j : Fin m => ?_) i
  · have he : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
    simp [colors, he]
  · have he : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    rw [he, colors_castSucc]
    exact (p.property.2.2 j).symm

/-- The colors read from a path satisfy the existing unit-step condition. -/
def word (p : EdgePath K m s t) : UnitWords K (m + 1) := ⟨p.colors, by
  intro j hj
  let i : Fin (m + 1) := ⟨j, hj⟩
  change p.colors.extend i.succ.val = p.colors.extend i.castSucc.val + 1 ∨
    p.colors.extend i.castSucc.val = p.colors.extend i.succ.val + 1
  rw [p.colors.extend_fin i.succ, p.colors.extend_fin i.castSucc,
    colors_succ, colors_castSucc]
  exact (p.val i).unitStep⟩

@[simp] theorem unitWordEdgeState_word (p : EdgePath K m s t) (i : Fin (m + 1)) :
    unitWordEdgeState p.word i = p.val i := by
  apply EdgeState.eq_of_colors <;> simp [word]

end EdgePath

/-- The same unit words with their first and last directed states specified. -/
abbrev EdgePathWords (K m : ℕ) (s t : EdgeState K) :=
  {w : UnitWords K (m + 1) //
    unitWordEdgeState w 0 = s ∧ unitWordEdgeState w (Fin.last m) = t}

/-- A compatible path of transfer states is precisely a unit word.
For two outward endpoint states reverse the second one. -/
def edgePathWordEquiv {K m : ℕ} (s t : EdgeState K) :
    EdgePath K m s t ≃ EdgePathWords K m s t where
  toFun p := ⟨p.word, by simpa only [EdgePath.unitWordEdgeState_word] using p.property.1,
    by simpa only [EdgePath.unitWordEdgeState_word] using p.property.2.1⟩
  invFun w := ⟨unitWordEdgeState w.val, w.property.1, w.property.2, by
    intro i
    rw [unitWordEdgeState_targetColor, unitWordEdgeState_sourceColor]
    congr 1⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    exact p.unitWordEdgeState_word i
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j : Fin (m + 1) => ?_) i
    · have he : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
      change Fin.lastCases (unitWordEdgeState w.val (Fin.last m)).targetColor
        (fun j => (unitWordEdgeState w.val j).sourceColor) (Fin.last (m + 1)) =
          w.val.val (Fin.last (m + 1))
      rw [Fin.lastCases_last, unitWordEdgeState_targetColor, he]
    · change Fin.lastCases (unitWordEdgeState w.val (Fin.last m)).targetColor
        (fun j => (unitWordEdgeState w.val j).sourceColor) j.castSucc = w.val.val j.castSucc
      rw [Fin.lastCases_castSucc, unitWordEdgeState_sourceColor]

noncomputable instance {K m : ℕ} {s t : EdgeState K} :
    Fintype (EdgePathWords K m s t) :=
  Fintype.ofEquiv _ (edgePathWordEquiv s t)

end GinibreProducts
