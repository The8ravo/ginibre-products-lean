import GinibreProducts.Ribbon.FlagSuppression
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
The directed incidence walk of an actual degree-two ribbon graph. The turn
is induced by the old corner involution on actual halfedge classes. Its
composition with the edge involution has two opposite directed orbits;
each orbit visits every supporting vertex exactly once. Loops and parallel
edges retain their literal halfedges throughout.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

private theorem pow_reflection_pow {δ : Type} (p r : Equiv.Perm δ)
    (h : p * r * p = r) (n : ℕ) : p ^ n * r * p ^ n = r := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        p ^ (n + 1) * r * p ^ (n + 1) =
            (p ^ n * p) * r * (p * p ^ n) :=
          congrArg₂ (fun a b : Equiv.Perm δ => a * r * b)
            (pow_succ p n) (pow_succ' p n)
        _ = p ^ n * (p * r * p) * p ^ n := by simp only [mul_assoc]
        _ = p ^ n * r * p ^ n := by rw [h]
        _ = r := ih

private theorem even_power_ne_reflection {δ : Type} (p r : Equiv.Perm δ)
    (h : p * r * p = r) (hfree : ∀ d, r d ≠ d) (n : ℕ) (d : δ) :
    (p ^ (n + n)) d ≠ r d := by
  intro heq
  apply hfree ((p ^ n) d)
  apply (p ^ n).injective
  have hmid : (p ^ n) (r ((p ^ n) d)) = r d :=
    congrArg (fun q : Equiv.Perm δ => q d) (pow_reflection_pow p r h n)
  have hadd : (p ^ (n + n)) d = (p ^ n) ((p ^ n) d) := by
    rw [pow_add]; rfl
  exact hmid.trans (heq.symm.trans hadd)

private theorem sameCycle_reflection {δ : Type} [Finite δ]
    (p r : Equiv.Perm δ) (h : p * r * p = r) {d e : δ}
    (hde : p.SameCycle d e) : p.SameCycle (r d) (r e) := by
  obtain ⟨n, hn⟩ := hde.exists_nat_pow_eq
  have hback : p.SameCycle (r ((p ^ n) d)) (r d) := by
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    exact congrArg (fun q : Equiv.Perm δ => q d) (pow_reflection_pow p r h n)
  simpa only [hn] using hback.symm

namespace FlagMap

variable {α : Type} (M : FlagMap α) [Fintype α]

/-- At exact degree two, `r1` induces the other actual incidence at a vertex. -/
def degreeTwoTurn (hdegree : ∀ v, M.toMultigraph.degree v = 2) :
    Equiv.Perm M.Halfedge where
  toFun := Quotient.map M.r1 (by
    intro f g h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (M.commute12_of_degree_two f (hdegree _)).symm)
  invFun := Quotient.map M.r1 (by
    intro f g h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (M.commute12_of_degree_two f (hdegree _)).symm)
  left_inv d := by
    induction d using Quotient.inductionOn with
    | h f =>
      change Quotient.mk M.halfedgeSetoid (M.r1 (M.r1 f)) =
        Quotient.mk M.halfedgeSetoid f
      rw [M.involutive1]
  right_inv d := by
    induction d using Quotient.inductionOn with
    | h f =>
      change Quotient.mk M.halfedgeSetoid (M.r1 (M.r1 f)) =
        Quotient.mk M.halfedgeSetoid f
      rw [M.involutive1]

@[simp] theorem degreeTwoTurn_mk (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (f : α) :
    M.degreeTwoTurn hdegree (Quotient.mk M.halfedgeSetoid f) =
      Quotient.mk M.halfedgeSetoid (M.r1 f) := rfl

theorem degreeTwoTurn_involutive (hdegree : ∀ v, M.toMultigraph.degree v = 2) :
    Function.Involutive (M.degreeTwoTurn hdegree) :=
  (M.degreeTwoTurn hdegree).left_inv

theorem degreeTwoTurn_free (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (d : M.Halfedge) : M.degreeTwoTurn hdegree d ≠ d := by
  induction d using Quotient.inductionOn with
  | h f =>
    intro heq
    have hh := Quotient.exact heq
    change M.r1 f = f ∨ M.r2 (M.r1 f) = f at hh
    rcases hh with hh | hh
    · exact M.free1 f hh
    · have hsep := M.r1_ne_r2_of_degree_two f (hdegree _)
      apply hsep
      have ht := congrArg M.r2 hh
      rw [M.involutive2] at ht
      exact ht

@[simp] theorem degreeTwoTurn_vertex
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (d : M.Halfedge) :
    M.halfedgeVertex (M.degreeTwoTurn hdegree d) = M.halfedgeVertex d := by
  induction d using Quotient.inductionOn with
  | h f => exact Quotient.sound (M.vertexSetoid.symm (M.vertex_r1 f))

/-- These are the two literal incidences over a supporting vertex. -/
theorem degreeTwo_incident_iff_pair
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (d e : M.Halfedge) :
    M.halfedgeVertex d = M.halfedgeVertex e ↔
      d = e ∨ d = M.degreeTwoTurn hdegree e := by
  induction e using Quotient.inductionOn with
  | h f => exact M.incident_iff_pair_of_degree_two f (hdegree _) d

/-- Cross the current edge and choose the other incidence at its endpoint. -/
def degreeTwoNext (hdegree : ∀ v, M.toMultigraph.degree v = 2) :
    Equiv.Perm M.Halfedge :=
  M.degreeTwoTurn hdegree * M.halfedgeFlip

@[simp] theorem degreeTwoNext_mk (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (f : α) :
    M.degreeTwoNext hdegree (Quotient.mk M.halfedgeSetoid f) =
      Quotient.mk M.halfedgeSetoid (M.r1 (M.r0 f)) := rfl

@[simp] theorem degreeTwoNext_flip
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (d : M.Halfedge) :
    M.degreeTwoNext hdegree (M.halfedgeFlip d) = M.degreeTwoTurn hdegree d := by
  change M.degreeTwoTurn hdegree (M.halfedgeFlip (M.halfedgeFlip d)) = _
  rw [M.halfedgeFlip_involutive]

@[simp] theorem degreeTwoNext_vertex
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (d : M.Halfedge) :
    M.halfedgeVertex (M.degreeTwoNext hdegree d) =
      M.halfedgeVertex (M.halfedgeFlip d) :=
  M.degreeTwoTurn_vertex hdegree _

theorem degreeTwoNext_turn_next
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) :
    M.degreeTwoNext hdegree * M.degreeTwoTurn hdegree * M.degreeTwoNext hdegree =
      M.degreeTwoTurn hdegree := by
  apply Equiv.ext
  intro d
  change M.degreeTwoTurn hdegree (M.halfedgeFlip
    (M.degreeTwoTurn hdegree (M.degreeTwoTurn hdegree (M.halfedgeFlip d)))) = _
  rw [M.degreeTwoTurn_involutive, M.halfedgeFlip_involutive]

theorem degreeTwoNext_flip_next
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) :
    M.degreeTwoNext hdegree * M.halfedgeFlip * M.degreeTwoNext hdegree =
      M.halfedgeFlip := by
  apply Equiv.ext
  intro d
  change M.degreeTwoTurn hdegree (M.halfedgeFlip (M.halfedgeFlip
    (M.degreeTwoTurn hdegree (M.halfedgeFlip d)))) = _
  rw [M.halfedgeFlip_involutive, M.degreeTwoTurn_involutive]

/-- An oriented orbit cannot contain the reverse incidence at its root.
The midpoint of an alleged relation would fix one of the two involutions. -/
theorem degreeTwoNext_not_sameCycle_turn
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (d : M.Halfedge) :
    ¬ (M.degreeTwoNext hdegree).SameCycle d (M.degreeTwoTurn hdegree d) := by
  letI : Fintype M.Halfedge := M.toMultigraph.dartFintype
  intro h
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hpar : n = n / 2 + n / 2 ∨ n = n / 2 + n / 2 + 1 := by omega
  rcases hpar with hpar | hpar
  · apply even_power_ne_reflection (M.degreeTwoNext hdegree) (M.degreeTwoTurn hdegree)
      (M.degreeTwoNext_turn_next hdegree) (M.degreeTwoTurn_free hdegree) (n / 2) d
    exact (congrArg (fun k : ℕ => ((M.degreeTwoNext hdegree) ^ k) d) hpar).symm.trans hn
  · have heq : ((M.degreeTwoNext hdegree) ^ (n / 2 + n / 2)) d =
        M.halfedgeFlip d := by
      apply (M.degreeTwoNext hdegree).injective
      calc
        M.degreeTwoNext hdegree
            (((M.degreeTwoNext hdegree) ^ (n / 2 + n / 2)) d) =
            ((M.degreeTwoNext hdegree) ^ (n / 2 + n / 2 + 1)) d := by
          rw [pow_succ']; rfl
        _ = M.degreeTwoTurn hdegree d :=
          (congrArg (fun k : ℕ => ((M.degreeTwoNext hdegree) ^ k) d) hpar).symm.trans hn
        _ = M.degreeTwoNext hdegree (M.halfedgeFlip d) :=
          (M.degreeTwoNext_flip hdegree d).symm
    exact even_power_ne_reflection (M.degreeTwoNext hdegree) M.halfedgeFlip
      (M.degreeTwoNext_flip_next hdegree) M.halfedgeFlip_free (n / 2) d heq

theorem degreeTwoNext_not_sameCycle_flip
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (d : M.Halfedge) :
    ¬ (M.degreeTwoNext hdegree).SameCycle d (M.halfedgeFlip d) := by
  intro h
  apply M.degreeTwoNext_not_sameCycle_turn hdegree d
  simpa only [M.degreeTwoNext_flip] using h.apply_right

/-- Edge reversal reverses a directed orbit, rather than making a second
visit within the same directed orbit. -/
theorem degreeTwoNext_sameCycle_flip_iff
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (d e : M.Halfedge) :
    (M.degreeTwoNext hdegree).SameCycle d e ↔
      (M.degreeTwoNext hdegree).SameCycle (M.halfedgeFlip d) (M.halfedgeFlip e) := by
  letI : Fintype M.Halfedge := M.toMultigraph.dartFintype
  constructor
  · exact sameCycle_reflection _ _ (M.degreeTwoNext_flip_next hdegree)
  · intro h
    have hh := sameCycle_reflection _ _ (M.degreeTwoNext_flip_next hdegree) h
    rw [M.halfedgeFlip_involutive d, M.halfedgeFlip_involutive e] at hh
    exact hh

/-- Reversing an actual incidence reverses every literal directed step. -/
theorem degreeTwoNext_flip_pow
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (n : ℕ) (d : M.Halfedge) :
    M.halfedgeFlip (((M.degreeTwoNext hdegree) ^ n) d) =
      ((M.degreeTwoNext hdegree) ^ n).symm (M.halfedgeFlip d) := by
  apply ((M.degreeTwoNext hdegree) ^ n).injective
  rw [Equiv.apply_symm_apply]
  exact congrArg (fun q : Equiv.Perm M.Halfedge => q d)
    (pow_reflection_pow _ _ (M.degreeTwoNext_flip_next hdegree) n)

/-- Actual graph connectivity exhausts the two directed incidence orbits. -/
theorem degreeTwoNext_sameCycle_or_turn
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root d : M.Halfedge) :
    (M.degreeTwoNext hdegree).SameCycle root d ∨
      (M.degreeTwoNext hdegree).SameCycle (M.degreeTwoTurn hdegree root) d := by
  letI : Fintype M.Halfedge := M.toMultigraph.dartFintype
  let p := M.degreeTwoNext hdegree
  let t := M.degreeTwoTurn hdegree
  let P : M.Halfedge → Prop := fun e => p.SameCycle root e ∨ p.SameCycle (t root) e
  let PV : M.Vertex → Prop := fun v => ∀ e, M.halfedgeVertex e = v → P e
  have ht : ∀ e, P e → P (t e) := by
    intro e he
    rcases he with he | he
    · exact Or.inr (sameCycle_reflection p t (M.degreeTwoNext_turn_next hdegree) he)
    · have hh := sameCycle_reflection p t (M.degreeTwoNext_turn_next hdegree) he
      rw [M.degreeTwoTurn_involutive hdegree root] at hh
      exact Or.inl hh
  have hf : ∀ e, P e → P (M.halfedgeFlip e) := by
    intro e he
    have hstep : p (M.halfedgeFlip e) = t e := M.degreeTwoNext_flip hdegree e
    have hh : P (p (M.halfedgeFlip e)) := by
      rw [hstep]
      exact ht e he
    simpa only [P, Equiv.Perm.sameCycle_apply_right] using hh
  have hroot : PV (M.halfedgeVertex root) := by
    intro e he
    rcases (M.degreeTwo_incident_iff_pair hdegree e root).mp he with he | he
    · rw [he]
      exact Or.inl (Equiv.Perm.SameCycle.refl p root)
    · rw [he]
      exact Or.inr (Equiv.Perm.SameCycle.refl p (t root))
  have hstep : ∀ v w : M.toMultigraph.Vertex,
      PV v → M.toMultigraph.Adjacent v w → PV w := by
    intro v w hv hadj
    rcases hadj with ⟨e, he, hfe⟩
    have hPe : P e := hv e he
    have hPfe : P (M.halfedgeFlip e) := hf e hPe
    intro q hq
    rcases (M.degreeTwo_incident_iff_pair hdegree q (M.halfedgeFlip e)).mp
        (hq.trans hfe.symm) with h | h
    · rw [h]
      exact hPfe
    · rw [h]
      exact ht _ hPfe
  have hreach : ∀ {v w : M.toMultigraph.Vertex},
      M.toMultigraph.Reachable v w → PV v → PV w := by
    intro v w h
    change Relation.ReflTransGen M.toMultigraph.Adjacent v w at h
    induction h with
    | refl => exact fun hv => hv
    | tail h hadj ih => exact fun hv => hstep _ _ (ih hv) hadj
  exact hreach (hconn.2 (M.halfedgeVertex root) (M.halfedgeVertex d)) hroot d rfl

theorem degreeTwoNext_sameCycle_or_flip
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root d : M.Halfedge) :
    (M.degreeTwoNext hdegree).SameCycle root d ∨
      (M.degreeTwoNext hdegree).SameCycle (M.halfedgeFlip root) d := by
  rcases M.degreeTwoNext_sameCycle_or_turn hdegree hconn root d with h | h
  · exact Or.inl h
  · have hstep : (M.degreeTwoNext hdegree).SameCycle (M.halfedgeFlip root)
        (M.degreeTwoTurn hdegree root) := by
      have hh := (Equiv.Perm.SameCycle.refl (M.degreeTwoNext hdegree)
        (M.halfedgeFlip root)).apply_right
      simpa only [M.degreeTwoNext_flip] using hh
    exact Or.inr (hstep.trans h)

/-- The actual directed orbit, including its one-loop singleton case. -/
abbrev DegreeTwoOrbit (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (root : M.Halfedge) :=
  {d : M.Halfedge // (M.degreeTwoNext hdegree).SameCycle root d}

noncomputable instance degreeTwoOrbitFintype
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : M.Halfedge) :
    Fintype (M.DegreeTwoOrbit hdegree root) := by
  classical
  letI : Fintype M.Halfedge := M.toMultigraph.dartFintype
  exact inferInstance

/-- Literal edge reversal gives the opposite directed circuit, with itself
as inverse; the two circuits are distinct by `degreeTwoNext_not_sameCycle_flip`. -/
def degreeTwoOrbitReverseEquiv
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : M.Halfedge) :
    M.DegreeTwoOrbit hdegree root ≃
      M.DegreeTwoOrbit hdegree (M.halfedgeFlip root) where
  toFun d := ⟨M.halfedgeFlip d.val,
    (M.degreeTwoNext_sameCycle_flip_iff hdegree root d.val).mp d.property⟩
  invFun d := ⟨M.halfedgeFlip d.val, by
    have hh := (M.degreeTwoNext_sameCycle_flip_iff hdegree
      (M.halfedgeFlip root) d.val).mp d.property
    rw [M.halfedgeFlip_involutive root] at hh
    exact hh⟩
  left_inv d := Subtype.ext (M.halfedgeFlip_involutive d.val)
  right_inv d := Subtype.ext (M.halfedgeFlip_involutive d.val)

/-- Each supporting vertex occurs exactly once on the actual directed orbit. -/
noncomputable def degreeTwoOrbitVertexEquiv
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : M.Halfedge) :
    M.DegreeTwoOrbit hdegree root ≃ M.toMultigraph.Vertex := by
  letI : Fintype M.Halfedge := M.toMultigraph.dartFintype
  refine Equiv.ofBijective
    (fun d : M.DegreeTwoOrbit hdegree root => M.halfedgeVertex d.val) ⟨?_, ?_⟩
  · intro d e heq
    apply Subtype.ext
    rcases (M.degreeTwo_incident_iff_pair hdegree d.val e.val).mp heq with h | h
    · exact h
    · exfalso
      apply M.degreeTwoNext_not_sameCycle_turn hdegree e.val
      have hh := e.property.symm.trans d.property
      simpa only [h] using hh
  · intro v
    obtain ⟨c, hc⟩ := Quotient.exists_rep (show M.Vertex from v)
    let d : M.Halfedge := Quotient.mk M.halfedgeSetoid c
    have hd : M.halfedgeVertex d = v := hc
    rcases M.degreeTwoNext_sameCycle_or_turn hdegree hconn root d with h | h
    · exact ⟨⟨d, h⟩, hd⟩
    · have hh := sameCycle_reflection _ _ (M.degreeTwoNext_turn_next hdegree) h
      have hroot : (M.degreeTwoNext hdegree).SameCycle root
          (M.degreeTwoTurn hdegree d) := by
        rw [M.degreeTwoTurn_involutive hdegree root] at hh
        exact hh
      exact ⟨⟨M.degreeTwoTurn hdegree d, hroot⟩,
        (M.degreeTwoTurn_vertex hdegree d).trans hd⟩

@[simp] theorem degreeTwoOrbitVertexEquiv_apply
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : M.Halfedge)
    (d : M.DegreeTwoOrbit hdegree root) :
    M.degreeTwoOrbitVertexEquiv hdegree hconn root d = M.halfedgeVertex d.val := rfl

/-- Each actual edge occurs once as well: its other incidence belongs to
the opposite directed orbit. -/
noncomputable def degreeTwoOrbitEdgeEquiv
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : M.Halfedge) :
    M.DegreeTwoOrbit hdegree root ≃ M.toMultigraph.Edge := by
  refine Equiv.ofBijective
    (fun d : M.DegreeTwoOrbit hdegree root => M.toMultigraph.edge d.val) ⟨?_, ?_⟩
  · intro d e heq
    apply Subtype.ext
    rcases (M.toMultigraph.edge_eq_iff d.val e.val).mp heq with h | h
    · exact h
    · exfalso
      apply M.degreeTwoNext_not_sameCycle_flip hdegree e.val
      have hh := e.property.symm.trans d.property
      change d.val = M.halfedgeFlip e.val at h
      rw [h] at hh
      exact hh
  · intro q
    induction q using Quotient.inductionOn with
    | h d =>
      rcases M.degreeTwoNext_sameCycle_or_flip hdegree hconn root d with h | h
      · exact ⟨⟨d, h⟩, rfl⟩
      · have hh := (M.degreeTwoNext_sameCycle_flip_iff hdegree
          (M.halfedgeFlip root) d).mp h
        have hr : (M.degreeTwoNext hdegree).SameCycle root (M.halfedgeFlip d) := by
          rw [M.halfedgeFlip_involutive root] at hh
          exact hh
        exact ⟨⟨M.halfedgeFlip d, hr⟩, M.toMultigraph.edge_flip d⟩

@[simp] theorem degreeTwoOrbitEdgeEquiv_apply
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : M.Halfedge)
    (d : M.DegreeTwoOrbit hdegree root) :
    M.degreeTwoOrbitEdgeEquiv hdegree hconn root d = M.toMultigraph.edge d.val := rfl

/-- The order-preserving orbit coordinates are literal powers of the actual
incidence successor, with no assumed cyclic-word representation. -/
noncomputable def degreeTwoPeriodOrbitEquiv
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : M.Halfedge) :
    Fin (Function.minimalPeriod (M.degreeTwoNext hdegree) root) ≃
      M.DegreeTwoOrbit hdegree root := by
  letI : Fintype M.Halfedge := M.toMultigraph.dartFintype
  let p := M.degreeTwoNext hdegree
  have hpos : 0 < Function.minimalPeriod p root :=
    Function.minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts root)
  let f : Fin (Function.minimalPeriod p root) → M.DegreeTwoOrbit hdegree root :=
    fun i => ⟨(p ^ i.val) root, ⟨(i.val : ℤ), by rw [zpow_natCast]⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    have hh : p^[i.val] root = p^[j.val] root := congrArg Subtype.val hij
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp hh
  · intro d
    obtain ⟨n, hn⟩ := d.property.exists_nat_pow_eq
    refine ⟨⟨n % Function.minimalPeriod p root, Nat.mod_lt n hpos⟩, ?_⟩
    apply Subtype.ext
    change (p ^ (n % Function.minimalPeriod p root)) root = d.val
    calc
      _ = (p ^ n) root :=
        Function.iterate_mod_minimalPeriod_eq (f := p) (x := root) (n := n)
      _ = d.val := hn

@[simp] theorem degreeTwoPeriodOrbitEquiv_apply
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : M.Halfedge)
    (i : Fin (Function.minimalPeriod (M.degreeTwoNext hdegree) root)) :
    (M.degreeTwoPeriodOrbitEquiv hdegree root i).val =
      ((M.degreeTwoNext hdegree) ^ i.val) root := rfl

/-- A full directed circuit has exactly the actual number of vertices. -/
theorem degreeTwoNext_period_eq_vertexCard
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : M.Halfedge) :
    Function.minimalPeriod (M.degreeTwoNext hdegree) root =
      Fintype.card M.toMultigraph.Vertex := by
  have hh := Fintype.card_congr ((M.degreeTwoPeriodOrbitEquiv hdegree root).trans
    (M.degreeTwoOrbitVertexEquiv hdegree hconn root))
  simpa only [Fintype.card_fin] using hh

/-- The actual ordered walk, with one index for each original supporting vertex. -/
noncomputable def degreeTwoVertexWalkEquiv
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : M.Halfedge) :
    Fin (Fintype.card M.toMultigraph.Vertex) ≃ M.toMultigraph.Vertex :=
  (finCongr (M.degreeTwoNext_period_eq_vertexCard hdegree hconn root).symm).trans
    ((M.degreeTwoPeriodOrbitEquiv hdegree root).trans
      (M.degreeTwoOrbitVertexEquiv hdegree hconn root))

@[simp] theorem degreeTwoVertexWalkEquiv_apply
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : M.Halfedge)
    (i : Fin (Fintype.card M.toMultigraph.Vertex)) :
    M.degreeTwoVertexWalkEquiv hdegree hconn root i =
      M.halfedgeVertex (((M.degreeTwoNext hdegree) ^ i.val) root) := rfl

/-- The literal power walk returns to its root after one visit per vertex. -/
theorem degreeTwoNext_pow_vertexCard
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : M.Halfedge) :
    ((M.degreeTwoNext hdegree) ^ Fintype.card M.toMultigraph.Vertex) root = root := by
  have hh := Function.iterate_minimalPeriod (f := M.degreeTwoNext hdegree) (x := root)
  rw [M.degreeTwoNext_period_eq_vertexCard hdegree hconn root] at hh
  exact hh

/-- The directed incidence powers are projections of the literal old
flag-boundary powers. -/
theorem degreeTwoNext_pow_mk
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (n : ℕ) (f : α) :
    ((M.degreeTwoNext hdegree) ^ n) (Quotient.mk M.halfedgeSetoid f) =
      Quotient.mk M.halfedgeSetoid (((M.r1 * M.r0) ^ n) f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      calc
        ((M.degreeTwoNext hdegree) ^ (n + 1))
            (Quotient.mk M.halfedgeSetoid f) =
            M.degreeTwoNext hdegree (((M.degreeTwoNext hdegree) ^ n)
              (Quotient.mk M.halfedgeSetoid f)) := by
          rw [pow_succ']; rfl
        _ = M.degreeTwoNext hdegree
            (Quotient.mk M.halfedgeSetoid (((M.r1 * M.r0) ^ n) f)) :=
          congrArg (M.degreeTwoNext hdegree) ih
        _ = Quotient.mk M.halfedgeSetoid
            ((M.r1 * M.r0) (((M.r1 * M.r0) ^ n) f)) := rfl
        _ = Quotient.mk M.halfedgeSetoid (((M.r1 * M.r0) ^ (n + 1)) f) := by
          rw [pow_succ']; rfl

/-- One pass of the actual core returns to the starting strip incidence.
Its literal flag is either the original flag or its other strip-side flag.
This leaves the possible doubled face traversal explicit. -/
theorem degreeTwoFlagNext_pow_vertexCard
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (f : α) :
    ((M.r1 * M.r0) ^ Fintype.card M.toMultigraph.Vertex) f = f ∨
      ((M.r1 * M.r0) ^ Fintype.card M.toMultigraph.Vertex) f = M.r2 f := by
  have hh := M.degreeTwoNext_pow_vertexCard hdegree hconn
    (Quotient.mk M.halfedgeSetoid f)
  rw [M.degreeTwoNext_pow_mk] at hh
  rcases (M.halfedge_mk_eq_iff _ f).mp hh with h | h
  · exact Or.inl h
  · apply Or.inr
    have ht := congrArg M.r2 h
    rw [M.involutive2] at ht
    exact ht

end FlagMap
end GinibreProducts.Ribbon
