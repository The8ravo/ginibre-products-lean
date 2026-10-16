import GinibreProducts.Ribbon.CycleWalk
import GinibreProducts.Ribbon.FlagIso

/-!
Literal rooted flag coordinates on an actual connected degree-two ribbon.
The first coordinate follows the original permutation `r1 * r0`, the
second crosses the old corner, and the third crosses the old strip.
Only the return from the final vertex to the root can change the third
coordinate.  The return bit is defined by the actual flag equation.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

namespace CycleFlagCoordinates

abbrev Flag (N : ℕ) := Fin N × Bool × Bool

def toggle (τ c : Bool) : Bool := if τ then !c else c

@[simp] theorem toggle_toggle (τ c : Bool) : toggle τ (toggle τ c) = c := by
  cases τ <;> cases c <;> rfl

def next {N : ℕ} (hN : 0 < N) (i : Fin N) : Fin N :=
  if h : i.val + 1 < N then ⟨i.val + 1, h⟩ else ⟨0, hN⟩

def prev {N : ℕ} (hN : 0 < N) (i : Fin N) : Fin N :=
  if h : i.val = 0 then ⟨N - 1, by omega⟩ else ⟨i.val - 1, by omega⟩

/-- The endpoint move is an ordinary cyclic step, with the return bit
applied only when the chosen direction crosses the cut at zero. -/
def move0 {N : ℕ} (hN : 0 < N) (τ : Bool) (x : Flag N) : Flag N :=
  if x.2.1 then
    (prev hN x.1, false, if x.1.val = 0 then toggle τ x.2.2 else x.2.2)
  else
    (next hN x.1, true, if x.1.val + 1 = N then toggle τ x.2.2 else x.2.2)

def move1 {N : ℕ} (x : Flag N) : Flag N := (x.1, !x.2.1, x.2.2)

def move2 {N : ℕ} (x : Flag N) : Flag N := (x.1, x.2.1, !x.2.2)

end CycleFlagCoordinates

namespace FlagMap

variable {α : Type} (M : FlagMap α) [Fintype α]

/-- The four actual flags at an exact degree-two vertex. -/
def degreeTwoVertexSquare (f : α) : Bool × Bool → α
  | (false, false) => f
  | (false, true) => M.r2 f
  | (true, false) => M.r1 f
  | (true, true) => M.r2 (M.r1 f)

theorem degreeTwoVertexSquare_injective
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (f : α) :
    Function.Injective (M.degreeTwoVertexSquare f) := by
  have h01 : f ≠ M.r2 f := (M.free2 f).symm
  have h02 : f ≠ M.r1 f := (M.free1 f).symm
  have h03 : f ≠ M.r2 (M.r1 f) := by
    intro h
    apply M.r1_ne_r2_of_degree_two f (hdegree _)
    have hh := congrArg M.r2 h
    rw [M.involutive2] at hh
    exact hh.symm
  have h12 : M.r2 f ≠ M.r1 f := (M.r1_ne_r2_of_degree_two f (hdegree _)).symm
  have h13 : M.r2 f ≠ M.r2 (M.r1 f) := by
    intro h
    exact h02 (M.r2.injective h)
  have h23 : M.r1 f ≠ M.r2 (M.r1 f) := (M.free2 (M.r1 f)).symm
  rintro ⟨b, c⟩ ⟨d, e⟩ h
  cases b <;> cases c <;> cases d <;> cases e <;>
    simp_all [degreeTwoVertexSquare]

omit [Fintype α] in
theorem degreeTwoVertexSquare_vertex (f : α) (b c : Bool) :
    (Quotient.mk M.vertexSetoid (M.degreeTwoVertexSquare f (b, c)) : M.Vertex) =
      Quotient.mk M.vertexSetoid f := by
  have h1 : (Quotient.mk M.vertexSetoid (M.r1 f) : M.Vertex) =
      Quotient.mk M.vertexSetoid f :=
    Quotient.sound (M.vertexSetoid.symm (M.vertex_r1 f))
  have h2 (g : α) : (Quotient.mk M.vertexSetoid (M.r2 g) : M.Vertex) =
      Quotient.mk M.vertexSetoid g :=
    Quotient.sound (M.vertexSetoid.symm (M.vertex_r2 g))
  cases b <;> cases c <;> simp only [degreeTwoVertexSquare, h1, h2]

theorem degreeTwoVertexSquare_surjective_on_vertex
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (f g : α)
    (hvertex : (Quotient.mk M.vertexSetoid g : M.Vertex) =
      Quotient.mk M.vertexSetoid f) :
    ∃ b c : Bool, M.degreeTwoVertexSquare f (b, c) = g := by
  have hd : M.toMultigraph.vertex (Quotient.mk M.halfedgeSetoid g) =
      Quotient.mk M.vertexSetoid f := hvertex
  rcases (M.incident_iff_pair_of_degree_two f (hdegree _)
    (Quotient.mk M.halfedgeSetoid g)).mp hd with h | h
  · rcases (M.halfedge_mk_eq_iff g f).mp h with h | h
    · exact ⟨false, false, h.symm⟩
    · refine ⟨false, true, ?_⟩
      have hh := congrArg M.r2 h
      rw [M.involutive2] at hh
      exact hh.symm
  · rcases (M.halfedge_mk_eq_iff g (M.r1 f)).mp h with h | h
    · exact ⟨true, false, h.symm⟩
    · refine ⟨true, true, ?_⟩
      have hh := congrArg M.r2 h
      rw [M.involutive2] at hh
      exact hh.symm

theorem degreeTwoVertexSquare_r1
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (f : α) (b c : Bool) :
    M.degreeTwoVertexSquare f (!b, c) = M.r1 (M.degreeTwoVertexSquare f (b, c)) := by
  cases b <;> cases c
  · rfl
  · exact (M.commute12_of_degree_two f (hdegree _)).symm
  · exact (M.involutive1 f).symm
  · change M.r2 f = M.r1 (M.r2 (M.r1 f))
    rw [M.commute12_of_degree_two (M.r1 f) (hdegree _), M.involutive1]

omit [Fintype α] in
theorem degreeTwoVertexSquare_r2 (f : α) (b c : Bool) :
    M.degreeTwoVertexSquare f (b, !c) = M.r2 (M.degreeTwoVertexSquare f (b, c)) := by
  cases b <;> cases c
  · rfl
  · exact (M.involutive2 f).symm
  · rfl
  · exact (M.involutive2 (M.r1 f)).symm

theorem degreeTwoVertexSquare_r2_base
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (f : α) (b c : Bool) :
    M.degreeTwoVertexSquare (M.r2 f) (b, c) =
      M.degreeTwoVertexSquare f (b, !c) := by
  cases b <;> cases c
  · rfl
  · exact M.involutive2 f
  · exact M.commute12_of_degree_two f (hdegree _)
  · change M.r2 (M.r1 (M.r2 f)) = M.r1 f
    rw [M.commute12_of_degree_two f (hdegree _), M.involutive2]

/-- A natural index retains the literal original flag power. -/
def degreeTwoCycleFlagAt (root : α) (n : ℕ) (b c : Bool) : α :=
  M.degreeTwoVertexSquare (((M.r1 * M.r0) ^ n) root) (b, c)

/-- The rooted coordinate carrier has exactly four flags per original vertex. -/
abbrev DegreeTwoCycleFlag := Fin (Fintype.card M.toMultigraph.Vertex) × Bool × Bool

def degreeTwoCycleFlag (root : α) (x : M.DegreeTwoCycleFlag) : α :=
  M.degreeTwoCycleFlagAt root x.1.val x.2.1 x.2.2

theorem degreeTwoCycleFlag_vertex
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) (x : M.DegreeTwoCycleFlag) :
    (Quotient.mk M.vertexSetoid (M.degreeTwoCycleFlag root x) : M.Vertex) =
      M.degreeTwoVertexWalkEquiv hdegree hconn
        (Quotient.mk M.halfedgeSetoid root) x.1 := by
  rw [M.degreeTwoVertexWalkEquiv_apply, M.degreeTwoNext_pow_mk]
  exact M.degreeTwoVertexSquare_vertex _ x.2.1 x.2.2

/-- The coordinates are an equivalence with actual original flags, with no
cyclic-word hypothesis and with loops and parallel edges included. -/
noncomputable def degreeTwoCycleFlagEquiv
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) : M.DegreeTwoCycleFlag ≃ α := by
  refine Equiv.ofBijective (M.degreeTwoCycleFlag root) ⟨?_, ?_⟩
  · rintro ⟨i, b, c⟩ ⟨j, d, e⟩ h
    have hi : i = j := by
      apply (M.degreeTwoVertexWalkEquiv hdegree hconn
        (Quotient.mk M.halfedgeSetoid root)).injective
      exact (M.degreeTwoCycleFlag_vertex hdegree hconn root (i, b, c)).symm.trans
        ((congrArg (fun f => (Quotient.mk M.vertexSetoid f : M.Vertex)) h).trans
          (M.degreeTwoCycleFlag_vertex hdegree hconn root (j, d, e)))
    subst j
    have hbc : (b, c) = (d, e) :=
      M.degreeTwoVertexSquare_injective hdegree (((M.r1 * M.r0) ^ i.val) root) h
    exact Prod.ext rfl hbc
  · intro f
    let i := (M.degreeTwoVertexWalkEquiv hdegree hconn
      (Quotient.mk M.halfedgeSetoid root)).symm (Quotient.mk M.vertexSetoid f)
    have hi : (Quotient.mk M.vertexSetoid f : M.Vertex) =
        Quotient.mk M.vertexSetoid (((M.r1 * M.r0) ^ i.val) root) := by
      have hh := (M.degreeTwoVertexWalkEquiv hdegree hconn
        (Quotient.mk M.halfedgeSetoid root)).apply_symm_apply
          (Quotient.mk M.vertexSetoid f)
      rw [M.degreeTwoVertexWalkEquiv_apply, M.degreeTwoNext_pow_mk] at hh
      exact hh.symm
    obtain ⟨b, c, hbc⟩ := M.degreeTwoVertexSquare_surjective_on_vertex hdegree
      (((M.r1 * M.r0) ^ i.val) root) f hi
    exact ⟨(i, b, c), hbc⟩

@[simp] theorem degreeTwoCycleFlagEquiv_apply
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) (x : M.DegreeTwoCycleFlag) :
    M.degreeTwoCycleFlagEquiv hdegree hconn root x = M.degreeTwoCycleFlag root x := rfl

theorem degreeTwoCycleFlag_r1
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : α)
    (i : Fin (Fintype.card M.toMultigraph.Vertex)) (b c : Bool) :
    M.degreeTwoCycleFlag root (i, !b, c) =
      M.r1 (M.degreeTwoCycleFlag root (i, b, c)) :=
  M.degreeTwoVertexSquare_r1 hdegree _ b c

theorem degreeTwoCycleFlag_r2 (root : α)
    (i : Fin (Fintype.card M.toMultigraph.Vertex)) (b c : Bool) :
    M.degreeTwoCycleFlag root (i, b, !c) =
      M.r2 (M.degreeTwoCycleFlag root (i, b, c)) :=
  M.degreeTwoVertexSquare_r2 _ b c

omit [Fintype α] in
theorem degreeTwoCycleFlagAt_step (root : α) (n : ℕ) (c : Bool) :
    M.r0 (M.degreeTwoCycleFlagAt root n false c) =
      M.degreeTwoCycleFlagAt root (n + 1) true c := by
  have hs : M.r0 (((M.r1 * M.r0) ^ n) root) =
      M.r1 (((M.r1 * M.r0) ^ (n + 1)) root) := by
    rw [pow_succ']
    exact (M.involutive1 _).symm
  cases c
  · exact hs
  · exact (M.commute02 _).trans (congrArg M.r2 hs)

omit [Fintype α] in
theorem degreeTwoCycleFlagAt_step_back (root : α) (n : ℕ) (c : Bool) :
    M.r0 (M.degreeTwoCycleFlagAt root (n + 1) true c) =
      M.degreeTwoCycleFlagAt root n false c := by
  apply M.r0.injective
  rw [M.involutive0, M.degreeTwoCycleFlagAt_step]

theorem degreeTwoCycle_vertexCard_pos (root : α) :
    0 < Fintype.card M.toMultigraph.Vertex := by
  letI : Nonempty M.toMultigraph.Vertex := ⟨Quotient.mk M.vertexSetoid root⟩
  exact Fintype.card_pos

/-- `true` means that the actual one-pass flag returns on its other strip
side. This bit is defined by the flag equation, without a topology label. -/
noncomputable def degreeTwoCycleHolonomy (root : α) : Bool := by
  classical
  exact if ((M.r1 * M.r0) ^ Fintype.card M.toMultigraph.Vertex) root = root
    then false else true

theorem degreeTwoCycleHolonomy_return
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) :
    ((M.r1 * M.r0) ^ Fintype.card M.toMultigraph.Vertex) root =
      if M.degreeTwoCycleHolonomy root then M.r2 root else root := by
  classical
  unfold degreeTwoCycleHolonomy
  by_cases h : ((M.r1 * M.r0) ^ Fintype.card M.toMultigraph.Vertex) root = root
  · simp only [if_pos h, Bool.false_eq_true, ↓reduceIte]
    exact h
  · simp only [if_neg h, ↓reduceIte]
    exact (M.degreeTwoFlagNext_pow_vertexCard hdegree hconn root).resolve_left h

theorem degreeTwoCycleFlagAt_wrap
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) (b c : Bool) :
    M.degreeTwoCycleFlagAt root (Fintype.card M.toMultigraph.Vertex) b c =
      M.degreeTwoCycleFlagAt root 0 b
        (if M.degreeTwoCycleHolonomy root then !c else c) := by
  unfold degreeTwoCycleFlagAt
  rw [M.degreeTwoCycleHolonomy_return hdegree hconn root]
  cases M.degreeTwoCycleHolonomy root
  · simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, Equiv.Perm.one_apply]
  · simp only [↓reduceIte, pow_zero, Equiv.Perm.one_apply]
    exact M.degreeTwoVertexSquare_r2_base hdegree root b c

theorem degreeTwoCycleFlag_step
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α)
    (i : Fin (Fintype.card M.toMultigraph.Vertex)) (c : Bool) :
    M.r0 (M.degreeTwoCycleFlag root (i, false, c)) =
      M.degreeTwoCycleFlag root
        (CycleFlagCoordinates.next (M.degreeTwoCycle_vertexCard_pos root) i,
          true, if i.val + 1 = Fintype.card M.toMultigraph.Vertex then
            CycleFlagCoordinates.toggle (M.degreeTwoCycleHolonomy root) c else c) := by
  by_cases h : i.val + 1 < Fintype.card M.toMultigraph.Vertex
  · have hn : i.val + 1 ≠ Fintype.card M.toMultigraph.Vertex := by omega
    simp only [CycleFlagCoordinates.next, dif_pos h, if_neg hn,
      degreeTwoCycleFlag]
    exact M.degreeTwoCycleFlagAt_step root i.val c
  · have he : i.val + 1 = Fintype.card M.toMultigraph.Vertex := by omega
    simp only [CycleFlagCoordinates.next, dif_neg h, if_pos he,
      degreeTwoCycleFlag]
    rw [M.degreeTwoCycleFlagAt_step, he]
    exact M.degreeTwoCycleFlagAt_wrap hdegree hconn root true c

theorem degreeTwoCycleFlag_step_back
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α)
    (i : Fin (Fintype.card M.toMultigraph.Vertex)) (c : Bool) :
    M.r0 (M.degreeTwoCycleFlag root (i, true, c)) =
      M.degreeTwoCycleFlag root
        (CycleFlagCoordinates.prev (M.degreeTwoCycle_vertexCard_pos root) i,
          false, if i.val = 0 then
            CycleFlagCoordinates.toggle (M.degreeTwoCycleHolonomy root) c else c) := by
  have hpos := M.degreeTwoCycle_vertexCard_pos root
  by_cases h : i.val = 0
  · simp only [CycleFlagCoordinates.prev, dif_pos h, if_pos h, degreeTwoCycleFlag]
    rw [h]
    apply M.r0.injective
    rw [M.involutive0, M.degreeTwoCycleFlagAt_step]
    have hn : Fintype.card M.toMultigraph.Vertex - 1 + 1 =
        Fintype.card M.toMultigraph.Vertex := by omega
    rw [hn, M.degreeTwoCycleFlagAt_wrap hdegree hconn root true]
    change M.degreeTwoCycleFlagAt root 0 true c =
      M.degreeTwoCycleFlagAt root 0 true
        (CycleFlagCoordinates.toggle (M.degreeTwoCycleHolonomy root)
          (CycleFlagCoordinates.toggle (M.degreeTwoCycleHolonomy root) c))
    rw [CycleFlagCoordinates.toggle_toggle]
  · simp only [CycleFlagCoordinates.prev, dif_neg h, if_neg h, degreeTwoCycleFlag]
    have hn : i.val - 1 + 1 = i.val := by omega
    have hh := M.degreeTwoCycleFlagAt_step_back root (i.val - 1) c
    rw [hn] at hh
    exact hh

/-- All three coordinate formulas use the literal actual flag equivalence. -/
theorem degreeTwoCycleFlag_move0
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) (x : M.DegreeTwoCycleFlag) :
    M.degreeTwoCycleFlag root
        (CycleFlagCoordinates.move0 (M.degreeTwoCycle_vertexCard_pos root)
          (M.degreeTwoCycleHolonomy root) x) =
      M.r0 (M.degreeTwoCycleFlag root x) := by
  rcases x with ⟨i, b, c⟩
  cases b
  · exact (M.degreeTwoCycleFlag_step hdegree hconn root i c).symm
  · exact (M.degreeTwoCycleFlag_step_back hdegree hconn root i c).symm

private def flagMapConjugate {β : Type} (e : β ≃ α) : FlagMap β where
  r0 := e.trans (M.r0.trans e.symm)
  r1 := e.trans (M.r1.trans e.symm)
  r2 := e.trans (M.r2.trans e.symm)
  involutive0 x := by
    simp only [Equiv.trans_apply, e.apply_symm_apply,
      M.involutive0 (e x), e.symm_apply_apply]
  involutive1 x := by
    simp only [Equiv.trans_apply, e.apply_symm_apply,
      M.involutive1 (e x), e.symm_apply_apply]
  involutive2 x := by
    simp only [Equiv.trans_apply, e.apply_symm_apply,
      M.involutive2 (e x), e.symm_apply_apply]
  free0 x hx := by
    apply M.free0 (e x)
    have hh := congrArg e hx
    simpa only [Equiv.trans_apply, e.apply_symm_apply] using hh
  free1 x hx := by
    apply M.free1 (e x)
    have hh := congrArg e hx
    simpa only [Equiv.trans_apply, e.apply_symm_apply] using hh
  free2 x hx := by
    apply M.free2 (e x)
    have hh := congrArg e hx
    simpa only [Equiv.trans_apply, e.apply_symm_apply] using hh
  commute02 x := by
    apply e.injective
    simp only [Equiv.trans_apply, e.apply_symm_apply]
    exact M.commute02 (e x)
  separated02 x hx := by
    apply M.separated02 (e x)
    have hh := congrArg e hx
    simpa only [Equiv.trans_apply, e.apply_symm_apply] using hh

/-- The actual cyclic map on its explicit rooted coordinate carrier. -/
noncomputable def degreeTwoCycleModel
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) : FlagMap M.DegreeTwoCycleFlag :=
  M.flagMapConjugate (M.degreeTwoCycleFlagEquiv hdegree hconn root)

noncomputable def degreeTwoCycleModelIso
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) :
    FlagIso (M.degreeTwoCycleModel hdegree hconn root) M where
  equiv := M.degreeTwoCycleFlagEquiv hdegree hconn root
  map0 _x := (M.degreeTwoCycleFlagEquiv hdegree hconn root).apply_symm_apply _
  map1 _x := (M.degreeTwoCycleFlagEquiv hdegree hconn root).apply_symm_apply _
  map2 _x := (M.degreeTwoCycleFlagEquiv hdegree hconn root).apply_symm_apply _

theorem degreeTwoCycleModel_r0
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) (x : M.DegreeTwoCycleFlag) :
    (M.degreeTwoCycleModel hdegree hconn root).r0 x =
      CycleFlagCoordinates.move0 (M.degreeTwoCycle_vertexCard_pos root)
        (M.degreeTwoCycleHolonomy root) x := by
  apply (M.degreeTwoCycleFlagEquiv hdegree hconn root).injective
  exact ((M.degreeTwoCycleModelIso hdegree hconn root).map0 x).trans
    (M.degreeTwoCycleFlag_move0 hdegree hconn root x).symm

theorem degreeTwoCycleModel_r1
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) (x : M.DegreeTwoCycleFlag) :
    (M.degreeTwoCycleModel hdegree hconn root).r1 x = CycleFlagCoordinates.move1 x := by
  apply (M.degreeTwoCycleFlagEquiv hdegree hconn root).injective
  exact ((M.degreeTwoCycleModelIso hdegree hconn root).map1 x).trans
    (M.degreeTwoCycleFlag_r1 hdegree root x.1 x.2.1 x.2.2).symm

theorem degreeTwoCycleModel_r2
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) (x : M.DegreeTwoCycleFlag) :
    (M.degreeTwoCycleModel hdegree hconn root).r2 x = CycleFlagCoordinates.move2 x := by
  apply (M.degreeTwoCycleFlagEquiv hdegree hconn root).injective
  exact ((M.degreeTwoCycleModelIso hdegree hconn root).map2 x).trans
    (M.degreeTwoCycleFlag_r2 root x.1 x.2.1 x.2.2).symm

theorem degreeTwoFlagNext_pow_r2
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (n : ℕ) (f : α) :
    ((M.r1 * M.r0) ^ n) (M.r2 f) = M.r2 (((M.r1 * M.r0) ^ n) f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ']
      change M.r1 (M.r0 (((M.r1 * M.r0) ^ n) (M.r2 f))) =
        M.r2 (M.r1 (M.r0 (((M.r1 * M.r0) ^ n) f)))
      rw [ih, M.commute02]
      exact M.commute12_of_degree_two _ (hdegree _)

omit [Fintype α] in
theorem degreeTwoFlagNext_pow_face (n : ℕ) (f : α) :
    M.faceSetoid f (((M.r1 * M.r0) ^ n) f) := by
  induction n with
  | zero => exact M.faceSetoid.refl f
  | succ n ih =>
      rw [pow_succ']
      exact M.faceSetoid.trans ih (M.faceSetoid.trans
        (M.face_r0 _) (M.face_r1 _))

theorem degreeTwoCycleFlagAt_face
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (root : α) (n : ℕ) (b c : Bool) :
    M.faceSetoid (if c then M.r2 root else root)
      (M.degreeTwoCycleFlagAt root n b c) := by
  cases b <;> cases c
  · exact M.degreeTwoFlagNext_pow_face n root
  · change M.faceSetoid (M.r2 root) (M.r2 (((M.r1 * M.r0) ^ n) root))
    rw [← M.degreeTwoFlagNext_pow_r2 hdegree]
    exact M.degreeTwoFlagNext_pow_face n (M.r2 root)
  · exact M.faceSetoid.trans (M.degreeTwoFlagNext_pow_face n root) (M.face_r1 _)
  · change M.faceSetoid (M.r2 root) (M.r2 (M.r1 (((M.r1 * M.r0) ^ n) root)))
    rw [← M.commute12_of_degree_two _ (hdegree _),
      ← M.degreeTwoFlagNext_pow_r2 hdegree]
    exact M.faceSetoid.trans (M.degreeTwoFlagNext_pow_face n (M.r2 root)) (M.face_r1 _)

/-- With a same-side return, the actual strip coordinate descends to the
face quotient. The inverse picks the root flag on the selected strip side. -/
noncomputable def degreeTwoCycleFaceEquivBool
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α)
    (hτ : M.degreeTwoCycleHolonomy root = false) : M.Face ≃ Bool := by
  let e := M.degreeTwoCycleFlagEquiv hdegree hconn root
  let izero : Fin (Fintype.card M.toMultigraph.Vertex) :=
    ⟨0, M.degreeTwoCycle_vertexCard_pos root⟩
  have hmove (x : M.DegreeTwoCycleFlag) :
      (CycleFlagCoordinates.move0 (M.degreeTwoCycle_vertexCard_pos root)
        (M.degreeTwoCycleHolonomy root) x).2.2 = x.2.2 := by
    rcases x with ⟨i, b, c⟩
    cases b <;> simp only [CycleFlagCoordinates.move0, hτ, ↓reduceIte,
      CycleFlagCoordinates.toggle, Bool.false_eq_true]
    all_goals split <;> rfl
  have hcoord0 (f : α) : (e.symm (M.r0 f)).2.2 = (e.symm f).2.2 := by
    have hh := congrArg e.symm (M.degreeTwoCycleFlag_move0 hdegree hconn root (e.symm f))
    change e.symm (e _) = e.symm (M.r0 (e (e.symm f))) at hh
    rw [e.symm_apply_apply, e.apply_symm_apply] at hh
    exact (congrArg (fun x : M.DegreeTwoCycleFlag => x.2.2) hh).symm.trans (hmove _)
  have hcoord1 (f : α) : (e.symm (M.r1 f)).2.2 = (e.symm f).2.2 := by
    have hh := congrArg e.symm
      (M.degreeTwoCycleFlag_r1 hdegree root (e.symm f).1 (e.symm f).2.1 (e.symm f).2.2)
    change e.symm (e _) = e.symm (M.r1 (e (e.symm f))) at hh
    rw [e.symm_apply_apply, e.apply_symm_apply] at hh
    exact (congrArg (fun x : M.DegreeTwoCycleFlag => x.2.2) hh).symm
  let color : M.Face → Bool := Quotient.lift (fun f => (e.symm f).2.2) (by
    intro f g h
    change Relation.EqvGen (fun f g => M.r0 f = g ∨ M.r1 f = g) f g at h
    induction h with
    | rel f g h =>
        rcases h with rfl | rfl
        · exact (hcoord0 f).symm
        · exact (hcoord1 f).symm
    | refl f => rfl
    | symm f g _ ih => exact ih.symm
    | trans f g h _ _ hfg hgh => exact hfg.trans hgh)
  have hrep (x : M.DegreeTwoCycleFlag) :
      (Quotient.mk M.faceSetoid (e (izero, false, x.2.2)) : M.Face) =
        Quotient.mk M.faceSetoid (e x) := by
    rcases x with ⟨i, b, c⟩
    have hh := M.degreeTwoCycleFlagAt_face hdegree root i.val b c
    cases c <;> exact Quotient.sound hh
  refine
    { toFun := color
      invFun := fun c => Quotient.mk M.faceSetoid (e (izero, false, c))
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    induction q using Quotient.inductionOn with
    | h f =>
      exact (hrep (e.symm f)).trans
        (congrArg (fun g => (Quotient.mk M.faceSetoid g : M.Face)) (e.apply_symm_apply f))
  · intro c
    change (e.symm (e (izero, false, c))).2.2 = c
    rw [e.symm_apply_apply]

theorem degreeTwoCycleFace_base_of_holonomy_true
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α)
    (hτ : M.degreeTwoCycleHolonomy root = true) (f : α) : M.faceSetoid root f := by
  have hroot : M.faceSetoid root (M.r2 root) := by
    have hh := M.degreeTwoFlagNext_pow_face (Fintype.card M.toMultigraph.Vertex) root
    rw [M.degreeTwoCycleHolonomy_return hdegree hconn root, hτ] at hh
    exact hh
  obtain ⟨⟨i, b, c⟩, hf⟩ := (M.degreeTwoCycleFlagEquiv hdegree hconn root).surjective f
  rw [← hf]
  have hh := M.degreeTwoCycleFlagAt_face hdegree root i.val b c
  cases c
  · exact hh
  · exact M.faceSetoid.trans hroot hh

/-- With an other-side return the actual boundary joins both strip-side
representatives, so there is a single actual face. -/
noncomputable def degreeTwoCycleFaceEquivPUnit
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α)
    (hτ : M.degreeTwoCycleHolonomy root = true) : M.Face ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := Quotient.mk M.faceSetoid root
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h f => exact Quotient.sound (M.degreeTwoCycleFace_base_of_holonomy_true hdegree hconn root hτ f)
  right_inv q := by cases q; rfl

theorem degreeTwoCycleFace_card
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) :
    Nat.card M.Face = if M.degreeTwoCycleHolonomy root then 1 else 2 := by
  cases hτ : M.degreeTwoCycleHolonomy root
  · have hh := Nat.card_congr (M.degreeTwoCycleFaceEquivBool hdegree hconn root hτ)
    simpa only [hτ, Bool.false_eq_true, ↓reduceIte, Nat.card_eq_fintype_card,
      Fintype.card_bool] using hh
  · have hh := Nat.card_congr (M.degreeTwoCycleFaceEquivPUnit hdegree hconn root hτ)
    simpa only [hτ, ↓reduceIte, Nat.card_eq_fintype_card, Fintype.card_punit] using hh

/-- Two actual vertex passes always close the literal flag walk. -/
theorem degreeTwoCycleFlagNext_double_return
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) :
    ((M.r1 * M.r0) ^ (2 * Fintype.card M.toMultigraph.Vertex)) root = root := by
  have hret := M.degreeTwoCycleHolonomy_return hdegree hconn root
  rw [two_mul, pow_add]
  change ((M.r1 * M.r0) ^ Fintype.card M.toMultigraph.Vertex)
    (((M.r1 * M.r0) ^ Fintype.card M.toMultigraph.Vertex) root) = root
  cases hτ : M.degreeTwoCycleHolonomy root
  · simp only [hτ, Bool.false_eq_true, ↓reduceIte] at hret
    rw [hret, hret]
  · simp only [hτ, ↓reduceIte] at hret
    rw [hret, M.degreeTwoFlagNext_pow_r2 hdegree, hret, M.involutive2]

/-- The original boundary step has period one vertex pass for a same-side
return and two vertex passes for an other-side return. -/
theorem degreeTwoCycleFlagNext_period
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) :
    Function.minimalPeriod (M.r1 * M.r0) root =
      if M.degreeTwoCycleHolonomy root then
        2 * Fintype.card M.toMultigraph.Vertex else Fintype.card M.toMultigraph.Vertex := by
  let P : Equiv.Perm α := M.r1 * M.r0
  let N := Fintype.card M.toMultigraph.Vertex
  let m := Function.minimalPeriod P root
  have hNpos : 0 < N := M.degreeTwoCycle_vertexCard_pos root
  have hmpos : 0 < m :=
    Function.minimalPeriod_pos_of_mem_periodicPts (P.injective.mem_periodicPts root)
  have hmperiod : (P ^ m) root = root :=
    Function.iterate_minimalPeriod (f := P) (x := root)
  have hqperiod : Function.IsPeriodicPt (M.degreeTwoNext hdegree) m
      (Quotient.mk M.halfedgeSetoid root) := by
    change ((M.degreeTwoNext hdegree) ^ m) (Quotient.mk M.halfedgeSetoid root) =
      Quotient.mk M.halfedgeSetoid root
    rw [M.degreeTwoNext_pow_mk]
    exact congrArg (fun f => (Quotient.mk M.halfedgeSetoid f : M.Halfedge)) hmperiod
  have hNm : N ∣ m := by
    have hh := hqperiod.minimalPeriod_dvd
    rw [M.degreeTwoNext_period_eq_vertexCard hdegree hconn] at hh
    exact hh
  cases hτ : M.degreeTwoCycleHolonomy root
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hp : Function.IsPeriodicPt P N root := by
      have hh := M.degreeTwoCycleHolonomy_return hdegree hconn root
      change ((M.r1 * M.r0) ^ Fintype.card M.toMultigraph.Vertex) root = root
      simpa only [hτ, Bool.false_eq_true, ↓reduceIte] using hh
    exact Nat.dvd_antisymm hp.minimalPeriod_dvd hNm
  · simp only [↓reduceIte]
    have hp : Function.IsPeriodicPt P (2 * N) root :=
      M.degreeTwoCycleFlagNext_double_return hdegree hconn root
    have hmle : m ≤ 2 * N := hp.minimalPeriod_le (by omega)
    obtain ⟨k, hk⟩ := hNm
    have hkpos : 0 < k := by
      by_contra hn
      have hz : k = 0 := by omega
      rw [hz, Nat.mul_zero] at hk
      omega
    have hkle : k ≤ 2 := by
      by_contra hn
      have hthree : 3 ≤ k := by omega
      have hprod := Nat.mul_le_mul_left N hthree
      rw [← hk] at hprod
      omega
    have hk2 : k = 2 := by
      by_contra hn
      have hk1 : k = 1 := by omega
      have hmN : m = N := by simpa only [hk1, Nat.mul_one] using hk
      have hh := hmperiod
      rw [hmN] at hh
      have hret := M.degreeTwoCycleHolonomy_return hdegree hconn root
      simp only [hτ, ↓reduceIte] at hret
      exact M.free2 root (hret.symm.trans hh)
    change m = 2 * N
    rw [hk, hk2, Nat.mul_comm]

end FlagMap
end GinibreProducts.Ribbon
