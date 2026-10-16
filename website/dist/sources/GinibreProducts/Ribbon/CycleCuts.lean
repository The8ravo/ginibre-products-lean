import GinibreProducts.Ribbon.FlagSuppression
import GinibreProducts.Ribbon.FlagConnectivity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma

/-!
# Actual corner cuts on degree-two ribbon cores

At each degree-two vertex the two corner occurrences are distinct.  On a
connected two-face ribbon they lie on different faces; on a one-face ribbon
both lie on that face.  The resulting cut equivalences count occurrences
and do not assume that a cyclic colour word is aperiodic.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.FlagMap

noncomputable section
attribute [local instance] Classical.propDecidable

variable {α : Type} (M : FlagMap α) [Fintype α]

local instance : Fintype M.Vertex := Quotient.fintype M.vertexSetoid
local instance : Fintype M.Corner := Quotient.fintype M.cornerSetoid
local instance : Fintype M.Face := Quotient.fintype M.faceSetoid

theorem degreeTwo_corner_ne (c : α)
    (hc : M.toMultigraph.degree (Quotient.mk M.vertexSetoid c) = 2) :
    (Quotient.mk M.cornerSetoid c : M.Corner) ≠
      Quotient.mk M.cornerSetoid (M.r2 c) := by
  intro h
  have hr := Quotient.exact h
  change c = M.r2 c ∨ M.r1 c = M.r2 c at hr
  rcases hr with h | h
  · exact M.free2 c h.symm
  · exact M.r1_ne_r2_of_degree_two c hc h

/-- The corner fibre at one actual degree-two vertex has exactly the two
displayed occurrences, even if their faces or supporting vertices repeat. -/
theorem degreeTwo_corner_at_vertex_pair (c : α)
    (hc : M.toMultigraph.degree (Quotient.mk M.vertexSetoid c) = 2)
    (q : M.Corner) :
    M.cornerVertex q = Quotient.mk M.vertexSetoid c ↔
      q = Quotient.mk M.cornerSetoid c ∨
        q = Quotient.mk M.cornerSetoid (M.r2 c) := by
  induction q using Quotient.inductionOn with
  | h f =>
    constructor
    · intro hv
      have hd : M.toMultigraph.vertex (Quotient.mk M.halfedgeSetoid f) =
          Quotient.mk M.vertexSetoid c := hv
      rcases (M.incident_iff_pair_of_degree_two c hc _).mp hd with h | h
      · rcases (M.halfedge_mk_eq_iff f c).mp h with h | h
        · exact Or.inl (congrArg (Quotient.mk M.cornerSetoid) h)
        · have hf : f = M.r2 c := by
            have hh := congrArg M.r2 h
            rw [M.involutive2 f] at hh
            exact hh
          exact Or.inr (congrArg (Quotient.mk M.cornerSetoid) hf)
      · rcases (M.halfedge_mk_eq_iff f (M.r1 c)).mp h with h | h
        · apply Or.inl
          rw [h]
          exact Quotient.sound (Or.inr (M.involutive1 c))
        · have hf : f = M.r1 (M.r2 c) := by
            have hh := congrArg M.r2 h
            rw [M.involutive2 f,
              ← M.commute12_of_degree_two c hc] at hh
            exact hh
          apply Or.inr
          rw [hf]
          exact Quotient.sound (Or.inr (M.involutive1 (M.r2 c)))
    · rintro (h | h)
      · rw [h]
        rfl
      · rw [h]
        exact Quotient.sound (M.vertexSetoid.symm (M.vertex_r2 c))

def degreeTwo_vertexCornerEquivBool (v : M.Vertex)
    (hv : M.toMultigraph.degree v = 2) :
    Bool ≃ {q : M.Corner // M.cornerVertex q = v} := by
  let c : α := Quotient.out v
  have hc : (Quotient.mk M.vertexSetoid c : M.Vertex) = v := Quotient.out_eq v
  have hcdeg : M.toMultigraph.degree (Quotient.mk M.vertexSetoid c) = 2 := by
    rw [hc]
    exact hv
  let f : Bool → {q : M.Corner // M.cornerVertex q = v} := fun b =>
    if b then ⟨Quotient.mk M.cornerSetoid (M.r2 c),
      (Quotient.sound (M.vertexSetoid.symm (M.vertex_r2 c))).trans hc⟩
    else ⟨Quotient.mk M.cornerSetoid c, hc⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro b d h
    cases b <;> cases d
    · rfl
    · exact (M.degreeTwo_corner_ne c hcdeg (congrArg Subtype.val h)).elim
    · exact (M.degreeTwo_corner_ne c hcdeg (congrArg Subtype.val h).symm).elim
    · rfl
  · rintro ⟨q, hq⟩
    have hqc : M.cornerVertex q = Quotient.mk M.vertexSetoid c := hq.trans hc.symm
    rcases (M.degreeTwo_corner_at_vertex_pair c hcdeg q).mp hqc with h | h
    · exact ⟨false, Subtype.ext h.symm⟩
    · exact ⟨true, Subtype.ext h.symm⟩

theorem face_r2_of_all_degree_two
    (hdegree : ∀ v : M.toMultigraph.Vertex, M.toMultigraph.degree v = 2)
    {f g : α} (h : M.faceSetoid f g) :
    M.faceSetoid (M.r2 f) (M.r2 g) := by
  change Relation.EqvGen (fun f g => M.r0 f = g ∨ M.r1 f = g) f g at h
  induction h with
  | rel f g h =>
      rcases h with rfl | rfl
      · rw [← M.commute02 f]
        exact M.face_r0 (M.r2 f)
      · rw [← M.commute12_of_degree_two f (hdegree _)]
        exact M.face_r1 (M.r2 f)
  | refl f => exact M.faceSetoid.refl _
  | symm f g _ ih => exact M.faceSetoid.symm ih
  | trans f g h _ _ hfg hgh => exact M.faceSetoid.trans hfg hgh

/-- The strip move acts on the actual face quotient of a degree-two core. -/
def cycleFaceDeck
    (hdegree : ∀ v : M.toMultigraph.Vertex, M.toMultigraph.degree v = 2) :
    Equiv.Perm M.Face where
  toFun := Quotient.map M.r2 (fun _ _ h => M.face_r2_of_all_degree_two hdegree h)
  invFun := Quotient.map M.r2 (fun _ _ h => M.face_r2_of_all_degree_two hdegree h)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h f =>
        change Quotient.mk M.faceSetoid (M.r2 (M.r2 f)) = _
        rw [M.involutive2 f]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h f =>
        change Quotient.mk M.faceSetoid (M.r2 (M.r2 f)) = _
        rw [M.involutive2 f]

/-- A fixed face of the deck involution already contains every flag. -/
theorem cycleFaceDeck_fixed_subsingleton
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v : M.toMultigraph.Vertex, M.toMultigraph.degree v = 2)
    (c : α) (hfix :
      (Quotient.mk M.faceSetoid (M.r2 c) : M.Face) = Quotient.mk M.faceSetoid c) :
    Subsingleton M.Face := by
  let P : α → Prop := fun f =>
    (Quotient.mk M.faceSetoid f : M.Face) = Quotient.mk M.faceSetoid c
  have h2 : ∀ f, P f → P (M.r2 f) := by
    intro f hf
    exact (congrArg (M.cycleFaceDeck hdegree) hf).trans hfix
  have hstep : ∀ {f g : α}, M.system.Step f g → (P f ↔ P g) := by
    intro f g h
    rcases h with ⟨i, rfl⟩
    refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) i
    · have hface : (Quotient.mk M.faceSetoid f : M.Face) =
          Quotient.mk M.faceSetoid (M.r0 f) := Quotient.sound (M.face_r0 f)
      exact ⟨fun h => hface.symm.trans h, fun h => hface.trans h⟩
    · have hface : (Quotient.mk M.faceSetoid f : M.Face) =
          Quotient.mk M.faceSetoid (M.r1 f) := Quotient.sound (M.face_r1 f)
      exact ⟨fun h => hface.symm.trans h, fun h => hface.trans h⟩
    · constructor
      · exact h2 f
      · intro hf
        have hh := h2 (M.r2 f) hf
        rw [M.involutive2 f] at hh
        exact hh
  have hpres : ∀ {f g : α}, M.system.Connected f g → (P f ↔ P g) := by
    intro f g hfull
    change Relation.EqvGen M.system.Step f g at hfull
    induction hfull with
    | rel f g h => exact hstep h
    | refl f => exact Iff.rfl
    | symm f g _ ih => exact ih.symm
    | trans f g h _ _ hfg hgh => exact hfg.trans hgh
  have hall : ∀ f : α, P f := by
    intro f
    exact (hpres (M.system_connected_of_toMultigraph_connected hconn c f)).mp rfl
  refine ⟨?_⟩
  intro q r
  induction q using Quotient.inductionOn with
  | h f =>
    induction r using Quotient.inductionOn with
    | h g => exact (hall f).trans (hall g).symm

theorem degreeTwo_corner_faces_ne_of_twoFaces
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v : M.toMultigraph.Vertex, M.toMultigraph.degree v = 2)
    (e : M.Face ≃ Bool) (c : α) :
    (Quotient.mk M.faceSetoid c : M.Face) ≠ Quotient.mk M.faceSetoid (M.r2 c) := by
  intro h
  have hs := M.cycleFaceDeck_fixed_subsingleton hconn hdegree c h.symm
  have hh : e.symm false = e.symm true := hs.elim _ _
  exact Bool.false_ne_true (e.symm.injective hh)

/-- For two faces, each actual vertex has exactly one corner on either face. -/
def degreeTwo_vertexCornerFaceEquiv
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v : M.toMultigraph.Vertex, M.toMultigraph.degree v = 2)
    (e : M.Face ≃ Bool) (v : M.Vertex) :
    {q : M.Corner // M.cornerVertex q = v} ≃ M.Face := by
  let f : {q : M.Corner // M.cornerVertex q = v} → M.Face := fun q => M.cornerFace q.val
  have hinj : Function.Injective f := by
    intro q r h
    let c : α := Quotient.out v
    have hc : (Quotient.mk M.vertexSetoid c : M.Vertex) = v := Quotient.out_eq v
    have hdeg : M.toMultigraph.degree (Quotient.mk M.vertexSetoid c) = 2 := by
      rw [hc]
      exact hdegree _
    have hq := (M.degreeTwo_corner_at_vertex_pair c hdeg q.val).mp (q.property.trans hc.symm)
    have hr := (M.degreeTwo_corner_at_vertex_pair c hdeg r.val).mp (r.property.trans hc.symm)
    apply Subtype.ext
    rcases hq with hq | hq <;> rcases hr with hr | hr
    · exact hq.trans hr.symm
    · have hn := M.degreeTwo_corner_faces_ne_of_twoFaces hconn hdegree e c
      exact (hn (by simpa only [f, hq, hr, FlagMap.cornerFace, Quotient.lift_mk] using h)).elim
    · have hn := M.degreeTwo_corner_faces_ne_of_twoFaces hconn hdegree e c
      exact (hn (by simpa only [f, hq, hr, FlagMap.cornerFace, Quotient.lift_mk] using h.symm)).elim
    · exact hq.trans hr.symm
  have hcard : Fintype.card {q : M.Corner // M.cornerVertex q = v} = Fintype.card M.Face := by
    rw [← Fintype.card_congr (M.degreeTwo_vertexCornerEquivBool v (hdegree v)),
      Fintype.card_congr e]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

/-- Actual lower-turn vertices: both incident edges lead one level higher. -/
def IsLowerVertex (level : M.Vertex → ℕ) (v : M.Vertex) : Prop :=
  ∀ d : M.toMultigraph.Dart, M.toMultigraph.vertex d = v →
    level (M.toMultigraph.vertex (M.toMultigraph.edgeFlip d)) = level v + 1

/-- The vertex predicate is exactly the lower-turn test on either actual
corner, using its two incident edge-side traversals. -/
theorem isLowerVertex_iff_corner_neighbors (level : M.Vertex → ℕ) (c : α)
    (hc : M.toMultigraph.degree (Quotient.mk M.vertexSetoid c) = 2) :
    M.IsLowerVertex level (Quotient.mk M.vertexSetoid c) ↔
      level (Quotient.mk M.vertexSetoid (M.r0 c)) =
          level (Quotient.mk M.vertexSetoid c) + 1 ∧
      level (Quotient.mk M.vertexSetoid (M.r0 (M.r1 c))) =
          level (Quotient.mk M.vertexSetoid c) + 1 := by
  constructor
  · intro h
    exact ⟨h (Quotient.mk M.halfedgeSetoid c) rfl,
      h (Quotient.mk M.halfedgeSetoid (M.r1 c))
        (Quotient.sound (M.vertexSetoid.symm (M.vertex_r1 c)))⟩
  · intro h d hd
    rcases (M.incident_iff_pair_of_degree_two c hc d).mp hd with he | he
    · rw [he]
      exact h.1
    · rw [he]
      exact h.2

abbrev LowerVertices (level : M.Vertex → ℕ) := {v : M.Vertex // M.IsLowerVertex level v}

abbrev LowerCornerCuts (level : M.Vertex → ℕ) :=
  {q : M.Corner // M.IsLowerVertex level (M.cornerVertex q)}

abbrev LowerCornerCutsOnFace (level : M.Vertex → ℕ) (r : M.Face) :=
  {q : M.Corner // M.IsLowerVertex level (M.cornerVertex q) ∧ M.cornerFace q = r}

/-- The two corner occurrences at each actual lower vertex remain separate
cut choices, including on a one-edge loop and for periodic colour words. -/
def lowerCornerCutsEquiv
    (hdegree : ∀ v : M.toMultigraph.Vertex, M.toMultigraph.degree v = 2)
    (level : M.Vertex → ℕ) :
    M.LowerCornerCuts level ≃ (Σ _v : M.LowerVertices level, Bool) :=
  (Equiv.sigmaSubtypeFiberEquivSubtype M.cornerVertex (fun _ => Iff.rfl)).symm.trans
    (Equiv.sigmaCongrRight fun v => (M.degreeTwo_vertexCornerEquivBool v.val (hdegree v.val)).symm)

theorem card_lowerCornerCuts
    (hdegree : ∀ v : M.toMultigraph.Vertex, M.toMultigraph.degree v = 2)
    (level : M.Vertex → ℕ) :
    Fintype.card (M.LowerCornerCuts level) = 2 * Fintype.card (M.LowerVertices level) := by
  rw [Fintype.card_congr (M.lowerCornerCutsEquiv hdegree level)]
  simp [Fintype.card_sigma, Nat.mul_comm]

/-- On the unique face the cut set is the full two-occurrence set. -/
def oneFaceLowerCutsEquiv (e : M.Face ≃ PUnit) (level : M.Vertex → ℕ) (r : M.Face) :
    M.LowerCornerCutsOnFace level r ≃ M.LowerCornerCuts level where
  toFun q := ⟨q.val, q.property.1⟩
  invFun q := ⟨q.val, q.property, e.injective (Subsingleton.elim _ _)⟩
  left_inv _q := Subtype.ext rfl
  right_inv _q := Subtype.ext rfl

/-- On either of two faces each actual lower vertex supplies one cut. -/
def twoFaceLowerCutsEquiv
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v : M.toMultigraph.Vertex, M.toMultigraph.degree v = 2)
    (e : M.Face ≃ Bool) (level : M.Vertex → ℕ) (r : M.Face) :
    M.LowerCornerCutsOnFace level r ≃ M.LowerVertices level where
  toFun q := ⟨M.cornerVertex q.val, q.property.1⟩
  invFun v := by
    let E := M.degreeTwo_vertexCornerFaceEquiv hconn hdegree e v.val
    let q := E.symm r
    refine ⟨q.val, ?_, ?_⟩
    · rw [q.property]
      exact v.property
    · exact E.apply_symm_apply r
  left_inv q := by
    apply Subtype.ext
    let E := M.degreeTwo_vertexCornerFaceEquiv hconn hdegree e (M.cornerVertex q.val)
    change (E.symm r).val = q.val
    have hh : E.symm r = (⟨q.val, rfl⟩ : {c : M.Corner // M.cornerVertex c = M.cornerVertex q.val}) := by
      apply E.injective
      rw [E.apply_symm_apply]
      exact q.property.2.symm
    exact congrArg (fun z : {c : M.Corner // M.cornerVertex c = M.cornerVertex q.val} => z.val) hh
  right_inv v := by
    apply Subtype.ext
    exact ((M.degreeTwo_vertexCornerFaceEquiv hconn hdegree e v.val).symm r).property

theorem card_oneFaceLowerCuts
    (hdegree : ∀ v : M.toMultigraph.Vertex, M.toMultigraph.degree v = 2)
    (e : M.Face ≃ PUnit) (level : M.Vertex → ℕ) (r : M.Face) :
    Fintype.card (M.LowerCornerCutsOnFace level r) =
      2 * Fintype.card (M.LowerVertices level) := by
  rw [Fintype.card_congr (M.oneFaceLowerCutsEquiv e level r),
    M.card_lowerCornerCuts hdegree level]

theorem card_twoFaceLowerCuts
    (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v : M.toMultigraph.Vertex, M.toMultigraph.degree v = 2)
    (e : M.Face ≃ Bool) (level : M.Vertex → ℕ) (r : M.Face) :
    Fintype.card (M.LowerCornerCutsOnFace level r) =
      Fintype.card (M.LowerVertices level) :=
  Fintype.card_congr (M.twoFaceLowerCutsEquiv hconn hdegree e level r)

theorem exists_lowerVertex_of_unit_levels (level : M.Vertex → ℕ)
    (hne : Nonempty M.Vertex)
    (hunit : ∀ d : M.toMultigraph.Dart,
      level (M.toMultigraph.vertex d) + 1 =
          level (M.toMultigraph.vertex (M.toMultigraph.edgeFlip d)) ∨
      level (M.toMultigraph.vertex (M.toMultigraph.edgeFlip d)) + 1 =
          level (M.toMultigraph.vertex d)) :
    ∃ v : M.Vertex, M.IsLowerVertex level v := by
  have hex : ∃ m : ℕ, ∃ v : M.Vertex, level v = m := by
    obtain ⟨v⟩ := hne
    exact ⟨level v, v, rfl⟩
  let m := Nat.find hex
  obtain ⟨v, hv⟩ := Nat.find_spec hex
  have hmin : ∀ w : M.Vertex, m ≤ level w :=
    fun w => Nat.find_min' hex ⟨w, rfl⟩
  refine ⟨v, ?_⟩
  intro d hd
  have hs := hunit d
  rw [hd] at hs
  rcases hs with hs | hs
  · exact hs.symm
  · have hl := hmin (M.toMultigraph.vertex (M.toMultigraph.edgeFlip d))
    change level v = m at hv
    omega

/-- In a nonempty level-labelled cycle the number `r` of lower vertices is
positive, so the exact cut multiplicities `2r` and `r` are nonzero. -/
theorem lowerVertexCount_pos (hconn : M.toMultigraph.Connected) (level : M.Vertex → ℕ)
    (hunit : ∀ d : M.toMultigraph.Dart,
      level (M.toMultigraph.vertex d) + 1 =
          level (M.toMultigraph.vertex (M.toMultigraph.edgeFlip d)) ∨
      level (M.toMultigraph.vertex (M.toMultigraph.edgeFlip d)) + 1 =
          level (M.toMultigraph.vertex d)) :
    0 < Fintype.card (M.LowerVertices level) := by
  obtain ⟨v, hv⟩ := M.exists_lowerVertex_of_unit_levels level hconn.1 hunit
  exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩

end
end GinibreProducts.Ribbon.FlagMap
