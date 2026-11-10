import GinibreProducts.Ribbon.ActualMarkedVertexRange
import GinibreProducts.Ribbon.FlagIso
import GinibreProducts.Ribbon.FlagSuppression
import GinibreProducts.Ribbon.MarkedFlagIsoUniqueness
import GinibreProducts.Ribbon.TraceRetainedMarkedCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.FinCases

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type} (M : FlagMap α)

/-- A bivalent vertex has two half-edges and two strip sides at each. -/
def bivalentSquare (root : α) : Bool × Bool → α
  | (false, false) => root
  | (false, true) => M.r2 root
  | (true, false) => M.r1 root
  | (true, true) => M.r2 (M.r1 root)

@[simp] theorem bivalentSquare_vertex (root : α) (x : Bool × Bool) :
    (Quotient.mk M.vertexSetoid (M.bivalentSquare root x) : M.Vertex) =
      Quotient.mk M.vertexSetoid root := by
  have h1 := fun f => Quotient.sound (M.vertex_r1 f)
  have h2 := fun f => Quotient.sound (M.vertex_r2 f)
  rcases x with ⟨b, c⟩
  cases b <;> cases c <;> simp [bivalentSquare, ← h1, ← h2]

@[simp] theorem bivalentSquare_r2 (root : α) (b c : Bool) :
    M.r2 (M.bivalentSquare root (b, c)) = M.bivalentSquare root (b, !c) := by
  cases b <;> cases c <;> simp [bivalentSquare, M.involutive2 _]

variable [Fintype α]

theorem bivalentSquare_injective (root : α)
    (hdeg : M.toMultigraph.degree (Quotient.mk M.vertexSetoid root) = 2) :
    Function.Injective (M.bivalentSquare root) := by
  have h01 := M.free2 root
  have h02 := M.free1 root
  have h12 := M.r1_ne_r2_of_degree_two root hdeg
  have h13 : M.r2 (M.r1 root) ≠ M.r2 root := fun h => h02 (M.r2.injective h)
  have h03 : M.r2 (M.r1 root) ≠ root := by
    intro h
    exact h12 ((M.involutive2 _).symm.trans (congrArg M.r2 h))
  have h23 := M.free2 (M.r1 root)
  rintro ⟨b, c⟩ ⟨d, e⟩ h
  cases b <;> cases c <;> cases d <;> cases e <;>
    simp only [bivalentSquare] at h <;> first | rfl | contradiction | grind

@[simp] theorem bivalentSquare_r1 (root : α) (b c : Bool)
    (hdeg : M.toMultigraph.degree (Quotient.mk M.vertexSetoid root) = 2) :
    M.r1 (M.bivalentSquare root (b, c)) = M.bivalentSquare root (!b, c) := by
  have hdeg' : M.toMultigraph.degree (Quotient.mk M.vertexSetoid (M.r1 root)) = 2 := by
    rwa [← Quotient.sound (M.vertex_r1 root)]
  cases b <;> cases c <;>
    simp [bivalentSquare, M.involutive1 root, M.commute12_of_degree_two root hdeg,
      M.commute12_of_degree_two (M.r1 root) hdeg']

/-- Every flag at a bivalent vertex lies in its four-flag square. -/
theorem bivalentSquare_surjective_on_vertex (root f : α)
    (hdeg : M.toMultigraph.degree (Quotient.mk M.vertexSetoid root) = 2)
    (hv : Quotient.mk M.vertexSetoid f = Quotient.mk M.vertexSetoid root) :
    ∃ x, M.bivalentSquare root x = f := by
  have hi := (M.incident_iff_pair_of_degree_two root hdeg
    (Quotient.mk M.halfedgeSetoid f)).mp hv
  rcases hi with h | h
  · rcases (M.halfedge_mk_eq_iff f root).mp h with h | h
    · exact ⟨(false, false), h.symm⟩
    · exact ⟨(false, true), ((M.involutive2 f).symm.trans (congrArg M.r2 h)).symm⟩
  · rcases (M.halfedge_mk_eq_iff f (M.r1 root)).mp h with h | h
    · exact ⟨(true, false), h.symm⟩
    · exact ⟨(true, true), ((M.involutive2 f).symm.trans (congrArg M.r2 h)).symm⟩

end GinibreProducts.Ribbon.FlagMap

namespace GinibreProducts.Ribbon

namespace FlagMap

variable {α : Type} [Fintype α] (M : FlagMap α)

/-- On a bivalent graph, switching to the other side preserves face orbits. -/
theorem bivalent_face_r2
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) {f g : α}
    (h : M.faceSetoid f g) : M.faceSetoid (M.r2 f) (M.r2 g) := by
  refine Setoid.eqvGen_le (s := Setoid.comap M.r2 M.faceSetoid) ?_ h
  rintro a _ (rfl | rfl)
  · change M.faceSetoid (M.r2 a) (M.r2 (M.r0 a))
    rw [← M.commute02]
    exact M.face_r0 _
  · change M.faceSetoid (M.r2 a) (M.r2 (M.r1 a))
    rw [← M.commute12_of_degree_two a (hdegree _)]
    exact M.face_r1 _

/-- A connected bivalent graph has at most the two faces incident to a flag. -/
theorem bivalent_faces
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.system.IsConnected) (root f : α) :
    M.faceSetoid root f ∨ M.faceSetoid (M.r2 root) f := by
  let q : α → M.Face := Quotient.mk M.faceSetoid
  let flip : M.Face → M.Face := Quotient.map M.r2 (fun {_ _} h => M.bivalent_face_r2 hdegree h)
  have hflip : Function.Involutive flip := by
    refine Quotient.ind ?_
    intro g
    exact congrArg q (M.involutive2 g)
  have h : q root = q f ∨ q (M.r2 root) = q f :=
    Setoid.eqvGen_le (s := Setoid.comap q (involutionSetoid hflip.toPerm hflip))
      (by
        rintro a _ ⟨i, rfl⟩
        exact Fin.cases (Or.inl (Quotient.sound (M.face_r0 a)))
          (Fin.cases (Or.inl (Quotient.sound (M.face_r1 a))) (fun _ => Or.inr rfl)) i)
      (hconn root f)
  exact h.imp Quotient.exact Quotient.exact

/-- If the two sides at a flag belong to the same face, there is just one face. -/
theorem bivalent_faceSetoid_of_face_r2
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.system.IsConnected) {root : α} (h : M.faceSetoid root (M.r2 root))
    (f : α) : M.faceSetoid root f :=
  (M.bivalent_faces hdegree hconn root f).elim id (M.faceSetoid.trans h)

end FlagMap

namespace ActualMapClass.RetainedMarkedMap

variable {E s : ℕ} (A : RetainedMarkedMap E s E)

theorem bivalent_degree (v : A.map.toMultigraph.Vertex) :
    A.map.toMultigraph.degree v = 2 :=
  by
    have hsum : (∑ _ : A.map.toMultigraph.Vertex, (2 : ℕ)) =
        ∑ w, A.map.toMultigraph.degree w := by
      rw [A.map.toMultigraph.handshaking, A.edgeCount_eq]
      simp [A.vertexCount_eq, Nat.mul_comm]
    exact ((Finset.sum_eq_sum_iff_of_le (fun w _ => A.minDegree w)).mp
      hsum v (Finset.mem_univ v)).symm

include A in
theorem faceCount_le_two_of_zero_defect (hs : 0 < s) : s ≤ 2 := by
  classical
  let root := A.marks ⟨0, hs⟩
  let face (b : Bool) : A.map.Face :=
    Quotient.mk A.map.faceSetoid (if b then A.map.r2 root else root)
  have hsuf : Function.Surjective face := by
    intro f
    refine Quotient.inductionOn f ?_
    intro g
    rcases A.map.bivalent_faces A.bivalent_degree A.connected root g with h | h
    · exact ⟨false, Quotient.sound h⟩
    · exact ⟨true, Quotient.sound h⟩
  simpa [← A.faceCount_eq, Nat.card_eq_fintype_card] using
    Fintype.card_le_of_surjective face hsuf

end ActualMapClass.RetainedMarkedMap

namespace ActualMapClass

theorem faceCount_le_two_of_retainedMapIndex_zero {s : ℕ}
    (q : RetainedMapIndex s 0) : s ≤ 2 := by
  have hq := Finset.mem_Icc.mp q.1.property
  have hs : 0 < s := by omega
  obtain ⟨A, _⟩ := Quotient.exists_rep q.2
  have hA : RetainedMarkedMap q.1.val s q.1.val := A
  exact hA.faceCount_le_two_of_zero_defect hs

end ActualMapClass

end GinibreProducts.Ribbon

namespace GinibreProducts.Ribbon.FlagMap

private def loopMove (twist : Bool) (x : Bool × Bool) : Bool × Bool :=
  (!x.1, Bool.xor x.2 twist)

private theorem loopMove_involutive (t : Bool) : Function.Involutive (loopMove t) := by
  rintro ⟨b, c⟩
  cases t <;> cases b <;> cases c <;> rfl

/-- The two possible rooted flag maps on a single loop. -/
def bivalentLoop (twist : Bool) : FlagMap (Bool × Bool) where
  r0 := (loopMove_involutive twist).toPerm
  r1 := Equiv.prodCongr Equiv.boolNot (Equiv.refl _)
  r2 := Equiv.prodCongr (Equiv.refl _) Equiv.boolNot
  involutive0 := loopMove_involutive twist
  involutive1 := by rintro ⟨b, c⟩; cases b <;> rfl
  involutive2 := by rintro ⟨b, c⟩; cases c <;> rfl
  free0 := by cases twist <;> decide
  free1 := by decide
  free2 := by decide
  commute02 := by rintro ⟨b, c⟩; cases twist <;> cases c <;> rfl
  separated02 := by cases twist <;> decide

@[simp] theorem bivalentLoop_r0 (t b c : Bool) :
    (bivalentLoop t).r0 (b, c) = (!b, Bool.xor c t) := rfl

@[simp] theorem bivalentLoop_r1 (t b c : Bool) :
    (bivalentLoop t).r1 (b, c) = (!b, c) := rfl

@[simp] theorem bivalentLoop_r2 (t b c : Bool) :
    (bivalentLoop t).r2 (b, c) = (b, !c) := rfl

theorem bivalentLoop_face_iff (t : Bool) (x y : Bool × Bool) :
    (bivalentLoop t).faceSetoid x y ↔ t = true ∨ x.2 = y.2 := by
  cases t
  · simp only [Bool.false_eq_true, false_or]
    refine ⟨fun h => Setoid.eqvGen_le (s := Setoid.ker Prod.snd) ?_ h, ?_⟩
    · rintro ⟨b, c⟩ _ (rfl | rfl) <;> cases c <;> rfl
    · rintro h
      obtain ⟨b, c⟩ := x
      obtain ⟨d, e⟩ := y
      change c = e at h
      subst e
      cases b <;> cases d
      · exact (bivalentLoop false).faceSetoid.refl _
      · exact (bivalentLoop false).face_r1 _
      · exact (bivalentLoop false).face_r1 _
      · exact (bivalentLoop false).faceSetoid.refl _
  · simp only [true_or]
    let M := bivalentLoop true
    let root := (false, false)
    have h1 : M.faceSetoid root (true, false) := M.face_r1 root
    have h2 : M.faceSetoid root (true, true) := M.face_r0 root
    have h3 : M.faceSetoid root (false, true) :=
      M.faceSetoid.trans h2 (M.face_r1 (true, true))
    have hall (z : Bool × Bool) : M.faceSetoid root z := by
      rcases z with ⟨b, c⟩
      cases b <;> cases c
      · exact M.faceSetoid.refl _
      · exact h3
      · exact h1
      · exact h2
    exact iff_true_intro (M.faceSetoid.trans (M.faceSetoid.symm (hall x)) (hall y))

variable {α : Type} [Fintype α] (M : FlagMap α)

/-- A root fixes a literal chart of every bivalent flag map with four flags. -/
theorem exists_bivalentLoopIso (hcard : Fintype.card α = 4)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : α) :
    ∃ (t : Bool) (e : FlagIso (bivalentLoop t) M), e.equiv (false, false) = root := by
  classical
  let e : Bool × Bool ≃ α := Equiv.ofBijective (M.bivalentSquare root)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨M.bivalentSquare_injective root (hdegree _), by simp [hcard]⟩)
  obtain ⟨⟨b, c⟩, h⟩ := e.surjective (M.r0 root)
  change M.bivalentSquare root (b, c) = M.r0 root at h
  have hb : b = true := by
    cases b
    · cases c
      · exact False.elim (M.free0 root h.symm)
      · exact False.elim (M.separated02 root h.symm)
    · rfl
  subst b
  have hback :
      M.r0 (M.r1 root) = M.bivalentSquare root (false, c) := by
    cases c
    · simpa only [bivalentSquare, M.involutive0 root] using congrArg M.r0 h
    · simpa only [bivalentSquare, Function.comp_apply, M.involutive2 (M.r1 root),
        M.commute02 (M.r0 root), M.involutive0 root] using congrArg (M.r0 ∘ M.r2) h
  have hfront2 : M.r2 (M.r0 root) = M.bivalentSquare root (true, !c) := by
    rw [← h, M.bivalentSquare_r2]
  refine ⟨c, ⟨e, ?_, ?_, ?_⟩, rfl⟩
  · rintro ⟨b, d⟩
    change M.bivalentSquare root ((bivalentLoop c).r0 (b, d)) =
      M.r0 (M.bivalentSquare root (b, d))
    rw [bivalentLoop_r0]
    cases b <;> cases d <;> cases c <;>
      simp_all [bivalentSquare, M.commute02 _, M.involutive0 _]
  · rintro ⟨b, d⟩
    exact (M.bivalentSquare_r1 root b d (hdegree _)).symm
  · rintro ⟨b, d⟩
    exact (M.bivalentSquare_r2 root b d).symm

end GinibreProducts.Ribbon.FlagMap

namespace GinibreProducts.Ribbon.FlagMap

private def toggle : Equiv.Perm Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

/-- The two-vertex annulus has a vertex bit, a half-edge bit and a face bit. -/
def twoVertexAnnulus : FlagMap (Bool × Bool × Bool) where
  r0 := toggle.prodCongr (toggle.prodCongr (Equiv.refl Bool))
  r1 := (Equiv.refl Bool).prodCongr (toggle.prodCongr (Equiv.refl Bool))
  r2 := (Equiv.refl Bool).prodCongr ((Equiv.refl Bool).prodCongr toggle)
  involutive0 := by rintro ⟨a, b, c⟩; cases a <;> cases b <;> rfl
  involutive1 := by rintro ⟨a, b, c⟩; cases b <;> rfl
  involutive2 := by rintro ⟨a, b, c⟩; cases c <;> rfl
  free0 := by decide
  free1 := by decide
  free2 := by decide
  commute02 := by rintro ⟨a, b, c⟩; rfl
  separated02 := by decide

theorem twoVertexAnnulus_faceSetoid_iff (x y : Bool × Bool × Bool) :
    twoVertexAnnulus.faceSetoid x y ↔ x.2.2 = y.2.2 := by
  constructor
  · intro h
    exact Setoid.eqvGen_le
      (r := fun a b => twoVertexAnnulus.r0 a = b ∨ twoVertexAnnulus.r1 a = b)
      (s := Setoid.ker (fun z : Bool × Bool × Bool => z.2.2))
      (by rintro _ _ (rfl | rfl) <;> rfl) h
  · have h (a b c : Bool) : twoVertexAnnulus.faceSetoid (false, false, c) (a, b, c) := by
      cases a <;> cases b
      · exact twoVertexAnnulus.faceSetoid.refl _
      · exact twoVertexAnnulus.face_r1 _
      · exact twoVertexAnnulus.faceSetoid.trans (twoVertexAnnulus.face_r0 _)
          (twoVertexAnnulus.face_r1 (true, true, c))
      · exact twoVertexAnnulus.face_r0 _
    obtain ⟨a, b, c⟩ := x
    obtain ⟨d, e, f⟩ := y
    change c = f → _
    rintro rfl
    exact twoVertexAnnulus.faceSetoid.trans (twoVertexAnnulus.faceSetoid.symm (h a b c)) (h d e c)

theorem twoVertexAnnulus_connected : twoVertexAnnulus.system.IsConnected := by
  have h (x : Bool × Bool × Bool) : twoVertexAnnulus.system.Connected (false, false, false) x := by
    obtain ⟨a, b, c⟩ := x
    cases c
    · exact twoVertexAnnulus.system_connected_of_face ((twoVertexAnnulus_faceSetoid_iff _ _).mpr rfl)
    · exact twoVertexAnnulus.system.connected_trans
        (twoVertexAnnulus.system.connected_generator 2 (false, false, false))
        (twoVertexAnnulus.system_connected_of_face ((twoVertexAnnulus_faceSetoid_iff _ _).mpr rfl))
  intro x y
  exact twoVertexAnnulus.system.connected_trans (twoVertexAnnulus.system.connected_symm (h x)) (h y)

variable {α : Type} (M : FlagMap α)

theorem twoVertexAnnulus_iso_apply (e : FlagIso twoVertexAnnulus M) (a b c : Bool) :
    e.equiv (a, b, c) = M.bivalentSquare (e.equiv (a, false, false)) (b, c) := by
  cases b <;> cases c
  · rfl
  · exact e.map2 (a, false, false)
  · exact e.map1 (a, false, false)
  · exact (e.map2 (a, true, false)).trans (congrArg M.r2 (e.map1 (a, false, false)))

variable [Fintype α]

/-- A connected two-vertex bivalent map with two distinct boundary circuits
is a rooted annulus. The second base flag is the first corner after the root. -/
theorem exists_twoVertexAnnulusIso (hcard : Fintype.card α = 8)
    (hverts : Fintype.card M.toMultigraph.Vertex = 2)
    (hdeg : ∀ v, M.toMultigraph.degree v = 2) (hconn : M.system.IsConnected)
    (root : α) (hface : ¬ M.faceSetoid root (M.r2 root)) :
    ∃ e : FlagIso twoVertexAnnulus M,
      e.equiv (false, false, false) = root ∧
        e.equiv (true, false, false) = M.r1 (M.r0 root) := by
  classical
  letI : Nonempty α := ⟨root⟩
  let g := M.r1 (M.r0 root)
  let v (f : α) : M.toMultigraph.Vertex := Quotient.mk M.vertexSetoid f
  have hv1 (f : α) : v (M.r1 f) = v f := (Quotient.sound (M.vertex_r1 f)).symm
  have hmove (f : α) : v (M.r0 f) ≠ v f :=
    M.toMultigraph.external_of_degree_two_connected (v f) (hdeg _)
      (M.toMultigraph_connected hconn) (Fintype.exists_ne_of_one_lt_card (by omega) _)
      (Quotient.mk M.halfedgeSetoid f) rfl
  have hv : v g ≠ v root := by simpa only [g, hv1] using hmove root
  have hg1 : M.r1 g = M.r0 root := M.involutive1 _
  let base (a : Bool) : α := if a then g else root
  let chart (x : Bool × Bool × Bool) : α := M.bivalentSquare (base x.1) x.2
  have hvchart (x : Bool × Bool × Bool) : v (chart x) = v (base x.1) :=
    M.bivalentSquare_vertex _ _
  have hbase (a b : Bool) (h : v (base a) = v (base b)) : a = b := by
    cases a <;> cases b <;> first | rfl | exact (hv h).elim | exact (hv h.symm).elim
  have hbij : Function.Bijective chart := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [hcard]⟩
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    have hab := hbase a b (by simpa only [hvchart] using congrArg v h)
    subst b
    have hxy := M.bivalentSquare_injective (base a) (hdeg _) h
    exact congrArg (Prod.mk a) (show x = y from hxy)
  have hflip : M.r0 (M.r1 root) = g := by
    obtain ⟨⟨a, b, c⟩, hc⟩ := hbij.2 (M.r0 (M.r1 root))
    cases a
    · exact (hmove (M.r1 root) (by rw [← hc, hvchart, hv1]; rfl)).elim
    cases b
    · cases c
      · exact hc.symm
      · change M.r2 g = M.r0 (M.r1 root) at hc
        have hfg : M.faceSetoid (M.r2 root) (M.r2 g) :=
          M.bivalent_face_r2 hdeg (M.faceSetoid.trans (M.face_r0 _) (M.face_r1 _))
        have hfr : M.faceSetoid root (M.r2 g) := by
          rw [hc]
          exact M.faceSetoid.trans (M.face_r1 _) (M.face_r0 _)
        exact (hface (M.faceSetoid.trans hfr (M.faceSetoid.symm hfg))).elim
    · cases c
      · change M.r1 g = M.r0 (M.r1 root) at hc
        exact (M.free1 root (M.r0.injective (hc.symm.trans hg1))).elim
      · change M.r2 (M.r1 g) = M.r0 (M.r1 root) at hc
        rw [hg1, ← M.commute02 root] at hc
        exact (M.r1_ne_r2_of_degree_two root (hdeg _) (M.r0.injective hc.symm)).elim
  have hflip' : M.r0 g = M.r1 root :=
    (congrArg M.r0 hflip).symm.trans (M.involutive0 (M.r1 root))
  let e : FlagIso twoVertexAnnulus M := {
    equiv := Equiv.ofBijective chart hbij
    map0 := by
      rintro ⟨a, b, c⟩
      change chart (!a, !b, c) = M.r0 (chart (a, b, c))
      cases a <;> cases b <;> cases c <;>
        simp [chart, base, bivalentSquare, hg1, hflip, hflip', M.involutive0 root,
          M.commute02 root, M.commute02 (M.r1 root), M.commute02 g,
          M.commute02 (M.r0 root)]
    map1 := by
      rintro ⟨a, b, c⟩
      exact (M.bivalentSquare_r1 (base a) b c (hdeg _)).symm
    map2 := by
      rintro ⟨a, b, c⟩
      exact (M.bivalentSquare_r2 (base a) b c).symm }
  exact ⟨e, rfl, rfl⟩

end GinibreProducts.Ribbon.FlagMap

namespace GinibreProducts.Ribbon

theorem FlagIso.bivalent_faceSetoid_iff {α β : Type*} {M : FlagMap α} {N : FlagMap β}
    (e : FlagIso M N) (x y : α) :
    N.faceSetoid (e.equiv x) (e.equiv y) ↔ M.faceSetoid x y := by
  rw [← Quotient.eq, ← Quotient.eq, ← e.faceEquiv_mk, ← e.faceEquiv_mk,
    e.faceEquiv.injective.eq_iff]

private theorem FlagIso.bivalentLoop_twist_iff {α : Type} {M : FlagMap α} (t : Bool)
    (e : FlagIso (FlagMap.bivalentLoop t) M) :
    M.faceSetoid (e.equiv (false, false)) (M.r2 (e.equiv (false, false))) ↔ t = true := by
  rw [← e.map2, e.bivalent_faceSetoid_iff, FlagMap.bivalentLoop_face_iff]
  simp

theorem FlagMap.bivalentLoop_connected (t : Bool) :
    (bivalentLoop t).system.IsConnected := by
  let M := bivalentLoop t
  let root : Bool × Bool := (false, false)
  have hroot (x : Bool × Bool) : M.system.Connected root x := by
    obtain ⟨b, c⟩ := x
    cases c
    · exact M.system_connected_of_face ((bivalentLoop_face_iff t root (b, false)).mpr (Or.inr rfl))
    · exact M.system.connected_trans (M.system.connected_generator 2 root)
        (M.system_connected_of_face
          ((bivalentLoop_face_iff t (M.r2 root) (b, true)).mpr (Or.inr rfl)))
  intro x y
  exact M.system.connected_trans (M.system.connected_symm (hroot x)) (hroot y)
namespace ActualMapClass.RetainedMarkedMap

open FlagMap

private theorem face0_not_r2 {E : ℕ} (A : RetainedMarkedMap E 2 E) :
    ¬ A.map.faceSetoid (A.marks 0) (A.map.r2 (A.marks 0)) := by
  intro h
  exact A.distinctMarks 0 1 (by decide)
    (A.map.bivalent_faceSetoid_of_face_r2 A.bivalent_degree A.connected h (A.marks 1))

/-- A one-face defect-zero diagram is the twisted loop with its rooted flag. -/
theorem exists_bivalentLoopIso_one_face (A : RetainedMarkedMap 1 1 1) :
    ∃ e : FlagIso (bivalentLoop true) A.map, e.equiv (false, false) = A.marks 0 := by
  obtain ⟨t, e, he⟩ := A.map.exists_bivalentLoopIso (card_standardFlags 1) A.bivalent_degree (A.marks 0)
  have hface : A.map.faceSetoid (A.marks 0) (A.map.r2 (A.marks 0)) := by
    obtain ⟨j, hj⟩ := A.everyFaceMarked (A.map.r2 (A.marks 0))
    have hj0 : j = 0 := Subsingleton.elim _ _
    subst j
    exact A.map.faceSetoid.symm hj
  have ht := (e.bivalentLoop_twist_iff t).mp (by simpa only [he] using hface)
  subst t
  exact ⟨e, he⟩

/-- The second face mark of a one-vertex annulus has a single relative flag bit. -/
theorem exists_bivalentLoopIso_two_faces (A : RetainedMarkedMap 1 2 1) :
    ∃ (b : Bool) (e : FlagIso (bivalentLoop false) A.map),
      e.equiv (false, false) = A.marks 0 ∧ e.equiv (b, true) = A.marks 1 := by
  obtain ⟨t, e, he⟩ := A.map.exists_bivalentLoopIso (card_standardFlags 1) A.bivalent_degree (A.marks 0)
  have ht := Bool.eq_false_of_not_eq_true fun h =>
    A.face0_not_r2 (by simpa only [he] using (e.bivalentLoop_twist_iff t).mpr h)
  subst t
  obtain ⟨⟨b, c⟩, hc⟩ := e.equiv.surjective (A.marks 1)
  have hct : c = true := by
    cases c
    · exfalso
      apply A.distinctMarks 0 1 (by decide)
      rw [← he, ← hc, e.bivalent_faceSetoid_iff]
      exact (bivalentLoop_face_iff false _ _).mpr (Or.inr rfl)
    · rfl
  subst c
  exact ⟨b, e, he, hc⟩

end ActualMapClass.RetainedMarkedMap
end GinibreProducts.Ribbon

namespace GinibreProducts.Ribbon.ActualMapClass.RetainedMarkedMap

open FlagMap

/-- Rooting the first face fixes the two-vertex annulus chart. The mark on the
second face lies at the other vertex and retains its oriented half-edge. -/
theorem exists_twoVertexAnnulusIso_two_faces (A : RetainedMarkedMap 2 2 2) :
    ∃ (b : Bool) (e : FlagIso twoVertexAnnulus A.map),
      e.equiv (false, false, false) = A.marks 0 ∧ e.equiv (true, b, true) = A.marks 1 := by
  obtain ⟨e, he, _⟩ := A.map.exists_twoVertexAnnulusIso (card_standardFlags 2)
    A.vertexCount_eq A.bivalent_degree A.connected (A.marks 0) A.face0_not_r2
  obtain ⟨⟨a, b, c⟩, hc⟩ := e.equiv.surjective (A.marks 1)
  have hct : c = true := by
    cases c
    · exfalso
      apply A.distinctMarks 0 1 (by decide)
      rw [← he, ← hc, e.bivalent_faceSetoid_iff]
      exact (twoVertexAnnulus_faceSetoid_iff _ _).mpr rfl
    · rfl
  subst c
  have hat : a = true := by
    cases a
    · exfalso
      have hbij : Function.Bijective A.markVertex :=
        (Fintype.bijective_iff_surjective_and_card _).2
          ⟨fun v => A.degreeTwoMarked v (A.bivalent_degree v), by simp [A.vertexCount_eq]⟩
      apply (show (0 : Fin 2) ≠ 1 by decide)
      apply hbij.1
      unfold markVertex
      rw [← hc, A.map.twoVertexAnnulus_iso_apply e false b true, he]
      exact (A.map.bivalentSquare_vertex _ _).symm
    · rfl
  subst a
  exact ⟨b, e, he, hc⟩

end GinibreProducts.Ribbon.ActualMapClass.RetainedMarkedMap

/-! Cardinalities for the explicit Boolean models of marked cycles. -/

namespace GinibreProducts.Ribbon.FlagMap

variable {α I : Type} (M : FlagMap α) (chart : α ≃ I × Bool × Bool)
  (h1 : ∀ f, chart (M.r1 f) = ((chart f).1, !(chart f).2.1, (chart f).2.2))
  (h2 : ∀ f, chart (M.r2 f) = ((chart f).1, (chart f).2.1, !(chart f).2.2))

def bivalentVertexEquiv : M.Vertex ≃ I where
  toFun := Quotient.lift (fun f => (chart f).1) (by
    apply Setoid.eqvGen_le (r := fun f g => M.r1 f = g ∨ M.r2 f = g)
      (s := Setoid.ker (fun f => (chart f).1))
    rintro a _ (rfl | rfl)
    · exact (congrArg Prod.fst (h1 a)).symm
    · exact (congrArg Prod.fst (h2 a)).symm)
  invFun i := Quotient.mk _ (chart.symm (i, false, false))
  left_inv := by
    intro v
    induction v using Quotient.inductionOn with
    | h f =>
      rcases hf : chart f with ⟨i, b, c⟩
      change Quotient.mk M.vertexSetoid (chart.symm ((chart f).1, false, false)) = _
      rw [hf]
      let g := chart.symm (i, false, false)
      have hgf : M.bivalentSquare g (b, c) = f := chart.injective (by
        cases b <;> cases c <;> simp [bivalentSquare, h1, h2, g, hf])
      rw [← hgf]
      exact (M.bivalentSquare_vertex g (b, c)).symm
  right_inv i := congrArg Prod.fst (chart.apply_symm_apply (i, false, false))

def bivalentHalfedgeEquiv : M.Halfedge ≃ I × Bool where
  toFun := Quotient.lift (fun f => ((chart f).1, (chart f).2.1)) (by
    intro f _ h
    rcases h with rfl | rfl
    · rfl
    · rw [h2])
  invFun x := Quotient.mk _ (chart.symm (x.1, x.2, false))
  left_inv := by
    intro d
    induction d using Quotient.inductionOn with
    | h f =>
      rcases hf : chart f with ⟨i, b, c⟩
      change Quotient.mk M.halfedgeSetoid (chart.symm ((chart f).1, (chart f).2.1, false)) = _
      rw [hf]
      apply Quotient.sound
      let g := chart.symm (i, b, false)
      have hg : chart g = (i, b, false) := chart.apply_symm_apply _
      cases c
      · exact Or.inl (chart.injective (hg.trans hf.symm))
      · exact Or.inr (chart.injective (by rw [h2, hg, hf]; rfl))
  right_inv x :=
    congrArg (fun z : I × Bool × Bool => (z.1, z.2.1))
      (chart.apply_symm_apply (x.1, x.2, false))

private theorem bivalent_incidence (d : M.Halfedge) :
    M.bivalentVertexEquiv chart h1 h2 (M.halfedgeVertex d) =
      (M.bivalentHalfedgeEquiv chart h2 d).1 := by
  induction d using Quotient.inductionOn with
  | h f => rfl

include chart h1 h2 in
theorem bivalentCoordinate_degree [Fintype α] (v : M.toMultigraph.Vertex) :
    M.toMultigraph.degree v = 2 := by
  classical
  let e := M.bivalentVertexEquiv chart h1 h2
  let f := M.bivalentHalfedgeEquiv chart h2
  let incidence (d : M.Halfedge) :
      e (M.toMultigraph.vertex d) = (f d).1 :=
    M.bivalent_incidence chart h1 h2 d
  let B : Finset M.Halfedge := Finset.univ.filter fun d => M.toMultigraph.vertex d = v
  let fiber : ↥B ≃ {z : I × Bool // z.1 ∈ ({e v} : Set I)} := f.subtypeEquiv (by
    intro d
    rw [Set.mem_singleton_iff, ← incidence, e.injective.eq_iff]
    exact Finset.mem_filter_univ d)
  let singleton : ({e v} : Set I) ≃ PUnit.{1} := Equiv.Set.singleton (e v)
  let bij := fiber.trans <| Equiv.prodSubtypeFstEquivSubtypeProd.trans <|
    (singleton.prodCongr (Equiv.refl Bool)).trans (Equiv.punitProd Bool)
  exact (Fintype.card_coe B).symm.trans ((Fintype.card_congr bij).trans (by decide))

end GinibreProducts.Ribbon.FlagMap

namespace GinibreProducts.Ribbon.ActualMapClass

theorem exists_standardBivalentMarkedMap {α I : Type} [Fintype α] {E s : ℕ}
    (M : FlagMap α) (chart : α ≃ I × Bool × Bool)
    (h1 : ∀ f, chart (M.r1 f) = ((chart f).1, !(chart f).2.1, (chart f).2.2))
    (h2 : ∀ f, chart (M.r2 f) = ((chart f).1, (chart f).2.1, !(chart f).2.2))
    (hcard : Nat.card I = E) (marks : Fin s → α)
    (hconnected : M.system.IsConnected)
    (hdistinct : ∀ i j : Fin s, i ≠ j → ¬ M.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f : α, ∃ j : Fin s, M.faceSetoid f (marks j))
    (hmarked : ∀ i : I, ∃ j : Fin s, (chart (marks j)).1 = i) :
    ∃ A : RetainedMarkedMap E s E, ∃ e : FlagIso M A.map,
      ∀ j : Fin s, e.equiv (marks j) = A.marks j := by
  let v := M.bivalentVertexEquiv chart h1 h2
  refine exists_standardRetainedMarkedMap M marks hconnected
    ((Nat.card_congr v).trans hcard) ?_
    (fun w => (M.bivalentCoordinate_degree chart h1 h2 w).ge)
    hdistinct hexhaustive ?_
  · rw [Nat.card_congr (M.bivalentHalfedgeEquiv chart h2), Nat.card_prod, hcard]
    simp [Nat.mul_comm]
  · intro w _
    obtain ⟨j, hj⟩ := hmarked (v w)
    exact ⟨j, v.injective hj⟩

end GinibreProducts.Ribbon.ActualMapClass

/-! Standard marked representatives for the twisted loop and both annuli. -/

namespace GinibreProducts.Ribbon.ActualMapClass

open FlagMap

private abbrev loopChart : Bool × Bool ≃ PUnit × Bool × Bool :=
  (Equiv.punitProd _).symm

private def pairMarks {α : Type} (x y : α) (j : Fin 2) : α :=
  if j = 0 then x else y

private theorem pairMarks_distinct {α : Type} (M : FlagMap α) (side : α → Bool)
    (hface : ∀ f g, M.faceSetoid f g ↔ side f = side g) (x y : α)
    (hx : side x = false) (hy : side y = true) :
    ∀ i j : Fin 2, i ≠ j → ¬ M.faceSetoid (pairMarks x y i) (pairMarks x y j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pairMarks, hface, hx, hy]

private theorem pairMarks_exhaustive {α : Type} (M : FlagMap α) (side : α → Bool)
    (hface : ∀ f g, M.faceSetoid f g ↔ side f = side g) (x y : α)
    (hx : side x = false) (hy : side y = true) (f : α) :
    ∃ j : Fin 2, M.faceSetoid f (pairMarks x y j) := by
  cases h : side f
  · exact ⟨0, (hface _ _).mpr (h.trans hx.symm)⟩
  · exact ⟨1, (hface _ _).mpr (h.trans hy.symm)⟩

theorem exists_twistedLoopMarked :
    ∃ A : RetainedMarkedMap 1 1 1, ∃ e : FlagIso (bivalentLoop true) A.map,
      e.equiv (false, false) = A.marks 0 := by
  obtain ⟨A, e, he⟩ := exists_standardBivalentMarkedMap (E := 1) (s := 1)
    (bivalentLoop true) loopChart (fun _ => rfl) (fun _ => rfl) (by simp)
    (fun _ => (false, false)) (bivalentLoop_connected true)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun f => ⟨0, (bivalentLoop_face_iff true _ _).mpr (Or.inl rfl)⟩)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩)
  exact ⟨A, e, he 0⟩

theorem exists_annularLoopMarked (b : Bool) :
    ∃ A : RetainedMarkedMap 1 2 1, ∃ e : FlagIso (bivalentLoop false) A.map,
      e.equiv (false, false) = A.marks 0 ∧ e.equiv (b, true) = A.marks 1 := by
  have hf (f g : Bool × Bool) : (bivalentLoop false).faceSetoid f g ↔ f.2 = g.2 := by
    simp [bivalentLoop_face_iff]
  obtain ⟨A, e, he⟩ := exists_standardBivalentMarkedMap (E := 1)
    (bivalentLoop false) loopChart (fun _ => rfl) (fun _ => rfl) (by simp)
    (pairMarks (false, false) (b, true)) (bivalentLoop_connected false)
    (pairMarks_distinct _ Prod.snd hf _ _ rfl rfl)
    (pairMarks_exhaustive _ Prod.snd hf _ _ rfl rfl)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩)
  exact ⟨A, e, he 0, he 1⟩

theorem exists_twoVertexAnnulusMarked (b : Bool) :
    ∃ A : RetainedMarkedMap 2 2 2, ∃ e : FlagIso twoVertexAnnulus A.map,
      e.equiv (false, false, false) = A.marks 0 ∧ e.equiv (true, b, true) = A.marks 1 := by
  let side (f : Bool × Bool × Bool) := f.2.2
  obtain ⟨A, e, he⟩ := exists_standardBivalentMarkedMap (E := 2)
    twoVertexAnnulus (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (by simp)
    (pairMarks (false, false, false) (true, b, true)) twoVertexAnnulus_connected
    (pairMarks_distinct _ side twoVertexAnnulus_faceSetoid_iff _ _ rfl rfl)
    (pairMarks_exhaustive _ side twoVertexAnnulus_faceSetoid_iff _ _ rfl rfl)
    (by intro i; cases i; exacts [⟨0, rfl⟩, ⟨1, rfl⟩])
  exact ⟨A, e, he 0, he 1⟩

end GinibreProducts.Ribbon.ActualMapClass

namespace GinibreProducts.Ribbon.ActualMapClass

private theorem isomorphic_of_same_two_face_chart {E : ℕ} {α : Type}
    {M : FlagMap α} {A B : RetainedMarkedMap E 2 E} (root second : α)
    (e : FlagIso M A.map) (f : FlagIso M B.map)
    (he0 : e.equiv root = A.marks 0) (he1 : e.equiv second = A.marks 1)
    (hf0 : f.equiv root = B.marks 0) (hf1 : f.equiv second = B.marks 1) :
    A.Isomorphic B := by
  refine ⟨e.symm.trans f, ?_⟩
  change ∀ j, f.equiv (e.equiv.symm (A.marks j)) = B.marks j
  exact Fin.forall_fin_two.mpr
    ⟨by rw [← he0, Equiv.symm_apply_apply, hf0], by rw [← he1, Equiv.symm_apply_apply, hf1]⟩

/-- Marking one of two different flags on the second face distinguishes
exactly two classes when the first flag already roots the connected map. -/
private noncomputable def bivalentTwoFaceClassesEquiv {E : ℕ} {α : Type}
    {M : FlagMap α} (root : α) (second : Bool → α) (hsecond : Function.Injective second)
    (hexhaust : ∀ A : RetainedMarkedMap E 2 E,
      ∃ (b : Bool) (e : FlagIso M A.map),
        e.equiv root = A.marks 0 ∧ e.equiv (second b) = A.marks 1)
    (hwitness : ∀ b, ∃ (A : RetainedMarkedMap E 2 E) (e : FlagIso M A.map),
      e.equiv root = A.marks 0 ∧ e.equiv (second b) = A.marks 1) :
    Bool ≃ RetainedClasses E 2 E := by
  classical
  choose A e hroot hmark using hwitness
  let q (b : Bool) : RetainedClasses E 2 E := Quotient.mk _ (A b)
  have hconn : M.system.IsConnected := (e false).symm.isConnected_map (A false).connected
  refine Equiv.ofBijective q ⟨?_, ?_⟩
  · intro b c h
    obtain ⟨i, hi⟩ := Quotient.exact h
    let j : FlagIso M M := ((e b).trans i).trans (e c).symm
    have h0 : j.equiv root = root := by
      change (e c).equiv.symm (i.equiv ((e b).equiv root)) = root
      rw [hroot, hi, ← hroot c, Equiv.symm_apply_apply]
    have h1 : j.equiv (second b) = second c := by
      change (e c).equiv.symm (i.equiv ((e b).equiv (second b))) = second c
      rw [hmark, hi, ← hmark c, Equiv.symm_apply_apply]
    have hj : j = FlagIso.refl M := FlagIso.eq_of_apply_eq_of_connected hconn j
      (FlagIso.refl M) root h0
    apply hsecond
    rw [hj] at h1
    exact h1
  · intro p
    refine Quotient.inductionOn p ?_
    intro B
    obtain ⟨b, f, hf0, hf1⟩ := hexhaust B
    exact ⟨b, Quotient.sound (isomorphic_of_same_two_face_chart root (second b)
      (e b) f (hroot b) (hmark b) hf0 hf1)⟩

end GinibreProducts.Ribbon.ActualMapClass

namespace GinibreProducts.Ribbon.ActualMapClass

open FlagMap

/-- The one-face zero-defect index consists of the marked twisted loop. -/
noncomputable def retainedMapIndexZeroOneEquiv : PUnit.{1} ≃ RetainedMapIndex 1 0 := by
  classical
  choose A e he using exists_twistedLoopMarked
  let q : RetainedMapIndex 1 0 := ⟨⟨1, by decide⟩, Quotient.mk _ A⟩
  refine Equiv.ofBijective (fun _ => q) ⟨fun _ _ _ => Subsingleton.elim _ _, ?_⟩
  rintro ⟨⟨E, hE⟩, p⟩
  have hE' : E = 1 := by
    have h := Finset.mem_Icc.mp hE
    omega
  subst E
  refine Quotient.inductionOn p ?_
  intro B
  obtain ⟨f, hf⟩ := B.exists_bivalentLoopIso_one_face
  have hAB : A.Isomorphic B := by
    refine ⟨e.symm.trans f, fun j => ?_⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change f.equiv (e.equiv.symm (A.marks 0)) = B.marks 0
    rw [← he, e.equiv.symm_apply_apply, hf]
  exact ⟨PUnit.unit, congrArg
    (fun x : RetainedClasses 1 1 1 => (⟨⟨1, hE⟩, x⟩ : RetainedMapIndex 1 0))
    (Quotient.sound hAB)⟩

/-- In a two-face zero-defect diagram, the first bit records whether the marks
are at different vertices and the second records their relative direction. -/
noncomputable def retainedMapIndexZeroTwoEquiv : Bool × Bool ≃ RetainedMapIndex 2 0 := by
  let e₁ := bivalentTwoFaceClassesEquiv (false, false) (fun b => (b, true))
    (fun _ _ h => congrArg Prod.fst h) RetainedMarkedMap.exists_bivalentLoopIso_two_faces exists_annularLoopMarked
  let e₂ := bivalentTwoFaceClassesEquiv (false, false, false) (fun b => (true, b, true))
    (fun _ _ h => congrArg (fun x => x.2.1) h)
    RetainedMarkedMap.exists_twoVertexAnnulusIso_two_faces exists_twoVertexAnnulusMarked
  let edge : Bool ≃ ↥(Finset.Icc (1 : ℕ) 2) :=
    { toFun := fun b => if b then ⟨2, by decide⟩ else ⟨1, by decide⟩
      invFun := fun E => decide (E.val = 2)
      left_inv := by decide
      right_inv := by decide }
  exact (Equiv.sigmaEquivProd Bool Bool).symm.trans (Equiv.sigmaCongr edge (by
    intro b
    cases b
    · exact e₁
    · exact e₂))

theorem retainedMapIndexZeroOneEquiv_apply (x : PUnit.{1}) :
    retainedMapIndexZeroOneEquiv x = ⟨⟨1, by decide⟩,
      Quotient.mk _ (Classical.choose exists_twistedLoopMarked)⟩ := rfl

theorem retainedMapIndexZeroTwoEquiv_apply_false (b : Bool) :
    retainedMapIndexZeroTwoEquiv (false, b) = ⟨⟨1, by decide⟩,
      Quotient.mk _ (Classical.choose (exists_annularLoopMarked b))⟩ := rfl

theorem retainedMapIndexZeroTwoEquiv_apply_true (b : Bool) :
    retainedMapIndexZeroTwoEquiv (true, b) = ⟨⟨2, by decide⟩,
      Quotient.mk _ (Classical.choose (exists_twoVertexAnnulusMarked b))⟩ := rfl

theorem sum_retainedMapIndex_zero_one {β : Type*} [AddCommMonoid β]
    [Fintype (RetainedMapIndex 1 0)] (f : RetainedMapIndex 1 0 → β) :
    ∑ q, f q = f (retainedMapIndexZeroOneEquiv PUnit.unit) := by
  rw [← retainedMapIndexZeroOneEquiv.sum_comp f]
  simp

theorem sum_retainedMapIndex_zero_two {β : Type*} [AddCommMonoid β]
    [Fintype (RetainedMapIndex 2 0)] (f : RetainedMapIndex 2 0 → β) :
    ∑ q, f q = (∑ b, f (retainedMapIndexZeroTwoEquiv (false, b))) +
      (∑ b, f (retainedMapIndexZeroTwoEquiv (true, b))) := by
  rw [← retainedMapIndexZeroTwoEquiv.sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool]
  exact add_comm _ _

theorem card_retainedMapIndex_zero_one : Nat.card (RetainedMapIndex 1 0) = 1 := by
  rw [← Nat.card_congr retainedMapIndexZeroOneEquiv]
  simp

theorem card_retainedMapIndex_zero_two : Nat.card (RetainedMapIndex 2 0) = 4 := by
  rw [← Nat.card_congr retainedMapIndexZeroTwoEquiv, Nat.card_prod]
  simp

theorem isEmpty_retainedMapIndex_zero_of_three_le {s : ℕ} (hs : 3 ≤ s) :
    IsEmpty (RetainedMapIndex s 0) :=
  ⟨fun q => by have := faceCount_le_two_of_retainedMapIndex_zero q; omega⟩
end GinibreProducts.Ribbon.ActualMapClass

