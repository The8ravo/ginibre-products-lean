import GinibreProducts.Ribbon.Core
import Mathlib.Data.Fintype.Sum
import GinibreProducts.Ribbon.FlagDegreeOne

set_option autoImplicit false

/-! The two darts removed at a degree-two vertex, and the cardinality
identities for the surviving vertices and darts. -/


namespace GinibreProducts.Ribbon
namespace FiniteMultigraph

/-- Data for a legal single degree-two suppression.  The external hypotheses
exclude the connected component consisting of one isolated loop. -/
structure SuppressionData (G : FiniteMultigraph) where
  center : G.Vertex
  left : G.Dart
  right : G.Dart
  distinct : left ≠ right
  incident : ∀ d, G.vertex d = center ↔ d = left ∨ d = right
  left_external : G.vertex (G.edgeFlip left) ≠ center
  right_external : G.vertex (G.edgeFlip right) ≠ center

/-- In a connected graph with another vertex, a degree-two vertex cannot
carry a loop: its two incidences would exhaust its degree and isolate it. -/
theorem external_of_degree_two_connected (G : FiniteMultigraph) (v : G.Vertex)
    (hdegree : G.degree v = 2) (hconn : G.Connected)
    (hother : ∃ w : G.Vertex, w ≠ v) :
    ∀ d : G.Dart, G.vertex d = v → G.vertex (G.edgeFlip d) ≠ v := by
  classical
  intro d hd hfd
  let t := Finset.univ.filter fun e : G.Dart => G.vertex e = v
  have ht : t.card = 2 := hdegree
  have hpair : ({d, G.edgeFlip d} : Finset G.Dart) = t :=
    Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, t, hd, hfd])
      (by simp [ht, (G.fixedpointfree d).symm])
  have hclosed : ∀ x : G.Vertex, G.Adjacent v x → x = v := by
    rintro x ⟨e, he, rfl⟩
    have hemem : e ∈ t := by simp [t, he]
    rw [← hpair] at hemem
    rcases Finset.mem_insert.mp hemem with rfl | h
    · exact hfd
    · rw [Finset.mem_singleton.mp h, G.edgeFlip_edgeFlip]
      exact hd
  obtain ⟨w, hw⟩ := hother
  apply hw
  have hpath := hconn.2 v w
  clear hw
  induction hpath with
  | refl => rfl
  | @tail x y _ hxy ih => exact hclosed y (ih ▸ hxy)

/-- The suppression data can be extracted from the actual degree-two fiber. -/
theorem exists_suppressionData_of_degree_two (G : FiniteMultigraph)
    (v : G.Vertex) (hdegree : G.degree v = 2)
    (hexternal : ∀ d : G.Dart, G.vertex d = v →
      G.vertex (G.edgeFlip d) ≠ v) :
    ∃ D : SuppressionData G, D.center = v := by
  classical
  obtain ⟨a, b, hab, hfiber⟩ := Finset.card_eq_two.mp hdegree
  have hi : ∀ d : G.Dart, G.vertex d = v ↔ d = a ∨ d = b := by
    intro d
    have hm := Finset.ext_iff.mp hfiber d
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] using hm
  refine ⟨{
    center := v
    left := a
    right := b
    distinct := hab
    incident := hi
    left_external := hexternal a ((hi a).mpr (Or.inl rfl))
    right_external := hexternal b ((hi b).mpr (Or.inr rfl)) }, rfl⟩

/-- Any degree-two vertex in a connected graph with a vertex of degree at
least three admits the faithful suppression operation above. -/
theorem exists_suppressionData_of_degree_two_connected_high
    (G : FiniteMultigraph) (v : G.Vertex) (hdegree : G.degree v = 2)
    (hconn : G.Connected) (hhigh : ∃ w : G.Vertex, 3 ≤ G.degree w) :
    ∃ D : SuppressionData G, D.center = v := by
  apply G.exists_suppressionData_of_degree_two v hdegree
  apply G.external_of_degree_two_connected v hdegree hconn
  obtain ⟨w, hw⟩ := hhigh
  refine ⟨w, ?_⟩
  intro heq
  rw [heq, hdegree] at hw
  omega

/-- Removing the chosen vertex removes exactly one vertex. -/
theorem card_vertex_ne_add_one (G : FiniteMultigraph) (v : G.Vertex) :
    Fintype.card {w : G.Vertex // w ≠ v} + 1 = Fintype.card G.Vertex := by
  classical
  simpa [Fintype.card_sum, Fintype.card_subtype_eq, Nat.add_comm] using
    Fintype.card_congr (Equiv.sumCompl (fun w : G.Vertex => w = v))

/-- The incident fiber of a vertex with two specified, distinct darts has size two. -/
theorem card_incident_eq_two (G : FiniteMultigraph) (v : G.Vertex)
    (a b : G.Dart) (hab : a ≠ b)
    (hincident : ∀ d : G.Dart, G.vertex d = v ↔ d = a ∨ d = b) :
    Fintype.card {d : G.Dart // G.vertex d = v} = 2 := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hincident)]
  exact Fintype.card_subtype_eq_or_eq_of_ne hab

/-- Removing all incidences at a degree-two vertex removes exactly two darts. -/
theorem card_dart_vertex_ne_add_two (G : FiniteMultigraph) (v : G.Vertex)
    (a b : G.Dart) (hab : a ≠ b)
    (hincident : ∀ d : G.Dart, G.vertex d = v ↔ d = a ∨ d = b) :
    Fintype.card {d : G.Dart // G.vertex d ≠ v} + 2 = Fintype.card G.Dart := by
  classical
  simpa [Fintype.card_sum, G.card_incident_eq_two v a b hab hincident, Nat.add_comm] using
    Fintype.card_congr (Equiv.sumCompl (fun d : G.Dart => G.vertex d = v))

/-- A fixed-point-free edge involution converts a loss of two darts to one edge. -/
theorem edgeCount_add_one_of_card_dart_add_two (G H : FiniteMultigraph)
    (hD : Fintype.card H.Dart + 2 = Fintype.card G.Dart) :
    H.edgeCount + 1 = G.edgeCount := by
  have hG := G.card_dart_eq_two_mul_edgeCount
  have hH := H.card_dart_eq_two_mul_edgeCount
  omega

/-- Losing one vertex and two darts preserves the edge--vertex defect. -/
theorem defect_eq_of_card_vertex_add_one_of_card_dart_add_two (G H : FiniteMultigraph)
    (hV : Fintype.card H.Vertex + 1 = Fintype.card G.Vertex)
    (hD : Fintype.card H.Dart + 2 = Fintype.card G.Dart) :
    H.defect = G.defect := by
  have hE := G.edgeCount_add_one_of_card_dart_add_two H hD
  unfold defect
  omega

end FiniteMultigraph
end GinibreProducts.Ribbon

section

/-!
Faithful flag-map suppression. `LocalSuppressionData` records the local
square algebra at the vertex being removed. The retained involutions and
explicit inverse face quotient maps are constructed from these hypotheses.
-/


namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type*} (M : FlagMap α)

/-- `center` is the entire vertex orbit removed by the splice.  At a degree-two
vertex, the four flags form an alternating square under `r1` and `r2`. -/
structure LocalSuppressionData where
  center : α → Prop
  stable1 : ∀ f, center (M.r1 f) ↔ center f
  stable2 : ∀ f, center (M.r2 f) ↔ center f
  external : ∀ f, center f → ¬ center (M.r0 f)
  commute12 : ∀ f, center f → M.r1 (M.r2 f) = M.r2 (M.r1 f)
  separated12 : ∀ f, center f → M.r1 f ≠ M.r2 f

namespace LocalSuppressionData

variable {M} (D : M.LocalSuppressionData)

abbrev Alive := {f : α // ¬ D.center f}

/-- Replace a two-edge passage through the center by one edge. -/
noncomputable def raw0 (f : α) : α := by
  classical
  exact if D.center (M.r0 f) then M.r0 (M.r1 (M.r0 f)) else M.r0 f

theorem raw0_of_center (f : α) (h : D.center (M.r0 f)) :
    D.raw0 f = M.r0 (M.r1 (M.r0 f)) := by
  classical
  simp only [raw0, if_pos h]

theorem raw0_of_not_center (f : α) (h : ¬ D.center (M.r0 f)) :
    D.raw0 f = M.r0 f := by
  classical
  simp only [raw0, if_neg h]

theorem raw0_survives (f : α) (_hf : ¬ D.center f) :
    ¬ D.center (D.raw0 f) := by
  classical
  by_cases hc : D.center (M.r0 f)
  · rw [D.raw0_of_center f hc]
    exact D.external _ ((D.stable1 _).mpr hc)
  · rw [D.raw0_of_not_center f hc]
    exact hc

theorem raw0_involutive (f : α) (hf : ¬ D.center f) :
    D.raw0 (D.raw0 f) = f := by
  classical
  by_cases hc : D.center (M.r0 f)
  · have hback : M.r0 (D.raw0 f) = M.r1 (M.r0 f) := by
      rw [D.raw0_of_center f hc, M.involutive0]
    have hcenter : D.center (M.r0 (D.raw0 f)) := by
      rw [hback]
      exact (D.stable1 _).mpr hc
    rw [D.raw0_of_center _ hcenter, hback, M.involutive1, M.involutive0]
  · have hback : M.r0 (D.raw0 f) = f := by
      rw [D.raw0_of_not_center f hc, M.involutive0]
    have hcenter : ¬ D.center (M.r0 (D.raw0 f)) := by
      rw [hback]
      exact hf
    rw [D.raw0_of_not_center _ hcenter, hback]

theorem raw0_free (f : α) : D.raw0 f ≠ f := by
  classical
  intro heq
  by_cases hc : D.center (M.r0 f)
  · rw [D.raw0_of_center f hc] at heq
    have hfix : M.r1 (M.r0 f) = M.r0 f := by
      have hh := congrArg M.r0 heq
      rw [M.involutive0] at hh
      exact hh
    exact M.free1 _ hfix
  · rw [D.raw0_of_not_center f hc] at heq
    exact M.free0 _ heq

theorem raw0_commute2 (f : α) :
    D.raw0 (M.r2 f) = M.r2 (D.raw0 f) := by
  classical
  by_cases hc : D.center (M.r0 f)
  · have hc2 : D.center (M.r0 (M.r2 f)) := by
      rw [M.commute02 f]
      exact (D.stable2 _).mpr hc
    rw [D.raw0_of_center _ hc2, D.raw0_of_center _ hc,
      M.commute02 f, D.commute12 _ hc]
    exact M.commute02 _
  · have hc2 : ¬ D.center (M.r0 (M.r2 f)) := by
      rw [M.commute02 f, D.stable2]
      exact hc
    rw [D.raw0_of_not_center _ hc2, D.raw0_of_not_center _ hc]
    exact M.commute02 _

theorem raw0_separated2 (f : α) : D.raw0 f ≠ M.r2 f := by
  classical
  intro heq
  by_cases hc : D.center (M.r0 f)
  · rw [D.raw0_of_center f hc] at heq
    have hbad : M.r1 (M.r0 f) = M.r2 (M.r0 f) := by
      have hh := congrArg M.r0 heq
      rw [M.involutive0, M.commute02 f] at hh
      exact hh
    exact D.separated12 _ hc hbad
  · rw [D.raw0_of_not_center f hc] at heq
    exact M.separated02 f heq

def r1 : Equiv.Perm D.Alive where
  toFun f := ⟨M.r1 f.val, fun hc => f.property ((D.stable1 _).mp hc)⟩
  invFun f := ⟨M.r1 f.val, fun hc => f.property ((D.stable1 _).mp hc)⟩
  left_inv f := Subtype.ext (M.involutive1 f.val)
  right_inv f := Subtype.ext (M.involutive1 f.val)

def r2 : Equiv.Perm D.Alive where
  toFun f := ⟨M.r2 f.val, fun hc => f.property ((D.stable2 _).mp hc)⟩
  invFun f := ⟨M.r2 f.val, fun hc => f.property ((D.stable2 _).mp hc)⟩
  left_inv f := Subtype.ext (M.involutive2 f.val)
  right_inv f := Subtype.ext (M.involutive2 f.val)

noncomputable def r0 : Equiv.Perm D.Alive where
  toFun f := ⟨D.raw0 f.val, D.raw0_survives f.val f.property⟩
  invFun f := ⟨D.raw0 f.val, D.raw0_survives f.val f.property⟩
  left_inv f := Subtype.ext (D.raw0_involutive f.val f.property)
  right_inv f := Subtype.ext (D.raw0_involutive f.val f.property)

/-- The actual suppressed flag map, retaining all flags outside the center. -/
noncomputable def map : FlagMap D.Alive where
  r0 := D.r0
  r1 := D.r1
  r2 := D.r2
  involutive0 f := Subtype.ext (D.raw0_involutive f.val f.property)
  involutive1 f := Subtype.ext (M.involutive1 f.val)
  involutive2 f := Subtype.ext (M.involutive2 f.val)
  free0 f h := D.raw0_free f.val (congrArg Subtype.val h)
  free1 f h := M.free1 f.val (congrArg Subtype.val h)
  free2 f h := M.free2 f.val (congrArg Subtype.val h)
  commute02 f := Subtype.ext (D.raw0_commute2 f.val)
  separated02 f h := D.raw0_separated2 f.val (congrArg Subtype.val h)

/-- Every new edge step is an explicit old face path. -/
theorem old_face_raw0 (f : α) : M.faceSetoid f (D.raw0 f) := by
  classical
  by_cases hc : D.center (M.r0 f)
  · rw [D.raw0_of_center f hc]
    exact M.faceSetoid.trans (M.face_r0 f)
      (M.faceSetoid.trans (M.face_r1 (M.r0 f))
        (M.face_r0 (M.r1 (M.r0 f))))
  · rw [D.raw0_of_not_center f hc]
    exact M.face_r0 f

/-- Move each removed flag across its old edge.  This is the concrete
retraction used to identify face quotients and full connectivity systems. -/
noncomputable def retract (f : α) : D.Alive := by
  classical
  exact if hf : D.center f then ⟨M.r0 f, D.external f hf⟩ else ⟨f, hf⟩

theorem retract_val_of_center (f : α) (hf : D.center f) :
    (D.retract f).val = M.r0 f := by
  classical
  simp only [retract, dif_pos hf]

theorem retract_val_of_not_center (f : α) (hf : ¬ D.center f) :
    (D.retract f).val = f := by
  classical
  simp only [retract, dif_neg hf]

theorem retract_alive (f : D.Alive) : D.retract f.val = f := by
  apply Subtype.ext
  exact D.retract_val_of_not_center f.val f.property

theorem old_face_retract (f : α) : M.faceSetoid f (D.retract f).val := by
  classical
  by_cases hf : D.center f
  · rw [D.retract_val_of_center f hf]
    exact M.face_r0 f
  · simpa only [D.retract_val_of_not_center f hf] using M.faceSetoid.refl f

theorem old_face_of_new_face {f g : D.Alive}
    (h : D.map.faceSetoid f g) : M.faceSetoid f.val g.val := by
  refine Setoid.eqvGen_le (s := Setoid.comap Subtype.val M.faceSetoid) ?_ h
  rintro a b (rfl | rfl)
  · exact D.old_face_raw0 a.val
  · exact M.face_r1 a.val

/-- An old edge step either remains an edge step or retracts to one flag. -/
theorem retract_face_r0 (f : α) :
    D.map.faceSetoid (D.retract f) (D.retract (M.r0 f)) := by
  classical
  by_cases hf : D.center f
  · have hg : ¬ D.center (M.r0 f) := D.external f hf
    have heq : D.retract (M.r0 f) = D.retract f := by
      apply Subtype.ext
      rw [D.retract_val_of_not_center _ hg, D.retract_val_of_center _ hf]
    simpa only [heq] using D.map.faceSetoid.refl (D.retract f)
  · by_cases hg : D.center (M.r0 f)
    · have heq : D.retract (M.r0 f) = D.retract f := by
        apply Subtype.ext
        rw [D.retract_val_of_center _ hg,
          D.retract_val_of_not_center _ hf, M.involutive0]
      simpa only [heq] using D.map.faceSetoid.refl (D.retract f)
    · have heq : D.map.r0 (D.retract f) = D.retract (M.r0 f) := by
        apply Subtype.ext
        change D.raw0 (D.retract f).val = (D.retract (M.r0 f)).val
        rw [D.retract_val_of_not_center _ hf,
          D.raw0_of_not_center _ hg, D.retract_val_of_not_center _ hg]
      rw [← heq]
      exact D.map.face_r0 _

/-- At the removed vertex, an old corner retracts to the new edge. -/
theorem retract_face_r1 (f : α) :
    D.map.faceSetoid (D.retract f) (D.retract (M.r1 f)) := by
  classical
  by_cases hf : D.center f
  · have hg : D.center (M.r1 f) := (D.stable1 f).mpr hf
    have hback : D.center (M.r0 (M.r0 f)) := by
      rw [M.involutive0]
      exact hf
    have heq : D.map.r0 (D.retract f) = D.retract (M.r1 f) := by
      apply Subtype.ext
      change D.raw0 (D.retract f).val = (D.retract (M.r1 f)).val
      rw [D.retract_val_of_center _ hf, D.raw0_of_center _ hback,
        M.involutive0, D.retract_val_of_center _ hg]
    rw [← heq]
    exact D.map.face_r0 _
  · have hg : ¬ D.center (M.r1 f) := fun h => hf ((D.stable1 f).mp h)
    have heq : D.map.r1 (D.retract f) = D.retract (M.r1 f) := by
      apply Subtype.ext
      change M.r1 (D.retract f).val = (D.retract (M.r1 f)).val
      rw [D.retract_val_of_not_center _ hf, D.retract_val_of_not_center _ hg]
    rw [← heq]
    exact D.map.face_r1 _

theorem new_face_of_old_face {f g : α} (h : M.faceSetoid f g) :
    D.map.faceSetoid (D.retract f) (D.retract g) := by
  refine Setoid.eqvGen_le (s := Setoid.comap D.retract D.map.faceSetoid) ?_ h
  rintro a b (rfl | rfl)
  · exact D.retract_face_r0 a
  · exact D.retract_face_r1 a

/-- Inclusion of surviving flags induces a map from new to old faces. -/
noncomputable def faceToOld : D.map.Face → M.Face :=
  Quotient.lift (fun f => Quotient.mk M.faceSetoid f.val) (by
    intro f g h
    exact Quotient.sound (D.old_face_of_new_face h))

/-- The explicit retraction induces a map from old to new faces. -/
noncomputable def faceFromOld : M.Face → D.map.Face :=
  Quotient.lift (fun f => Quotient.mk D.map.faceSetoid (D.retract f)) (by
    intro f g h
    exact Quotient.sound (D.new_face_of_old_face h))

/-- Suppression preserves the actual face quotient, by inverse quotient maps. -/
noncomputable def faceEquiv : M.Face ≃ D.map.Face where
  toFun := D.faceFromOld
  invFun := D.faceToOld
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h f =>
      change Quotient.mk M.faceSetoid (D.retract f).val =
        Quotient.mk M.faceSetoid f
      exact Quotient.sound (M.faceSetoid.symm (D.old_face_retract f))
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h f =>
      change Quotient.mk D.map.faceSetoid (D.retract f.val) =
        Quotient.mk D.map.faceSetoid f
      rw [D.retract_alive f]

/-!
Full flag connectivity uses the same retraction: the `r0` and `r1` cases are
the two lemmas above, now regarded as full-system paths. An old `r2` step
outside the center remains `r2`; inside it becomes `r2`, because
`r0 (r2 f) = r2 (r0 f)`. Surjectivity of `retract` is `retract_alive`.

No orientability, genus, or surface-homeomorphism claim is assumed here.
-/

end LocalSuppressionData
end GinibreProducts.Ribbon.FlagMap



namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type} (M : FlagMap α) [Fintype α]

theorem r1_ne_r2_of_degree_two (c : α)
    (hdegree : M.toMultigraph.degree
      (Quotient.mk M.vertexSetoid c) = 2) :
    M.r1 c ≠ M.r2 c := by
  intro h
  have hd1 := M.degree_eq_one_of_r1_eq_r2 c h
  rw [hdegree] at hd1
  omega

/-- The two actual halfedges at a degree-two vertex, with the second chosen by
crossing one polygon corner from the first. -/
theorem incident_iff_pair_of_degree_two (c : α)
    (hdegree : M.toMultigraph.degree
      (Quotient.mk M.vertexSetoid c) = 2) (d : M.toMultigraph.Dart) :
    M.toMultigraph.vertex d = Quotient.mk M.vertexSetoid c ↔
      d = Quotient.mk M.halfedgeSetoid c ∨
      d = Quotient.mk M.halfedgeSetoid (M.r1 c) := by
  classical
  let d₀ : M.toMultigraph.Dart := Quotient.mk M.halfedgeSetoid c
  let d₁ : M.toMultigraph.Dart := Quotient.mk M.halfedgeSetoid (M.r1 c)
  let S : Finset M.toMultigraph.Dart := Finset.univ.filter fun e =>
    M.toMultigraph.vertex e = Quotient.mk M.vertexSetoid c
  have hvertex : M.toMultigraph.vertex d₁ = Quotient.mk M.vertexSetoid c :=
    Quotient.sound (M.vertexSetoid.symm (M.vertex_r1 c))
  have hne : d₀ ≠ d₁ := by
    intro h
    rcases (M.halfedge_mk_eq_iff c (M.r1 c)).mp h with h | h
    · exact M.free1 c h.symm
    · exact M.r1_ne_r2_of_degree_two c hdegree h.symm
  have hsub : ({d₀, d₁} : Finset M.toMultigraph.Dart) ⊆ S := by
    simp [Finset.insert_subset_iff, S, d₀, hvertex]
  change S.card = 2 at hdegree
  have hS : S = {d₀, d₁} :=
    (Finset.eq_of_subset_of_card_le hsub (by simp [hne, hdegree])).symm
  simpa only [S, d₀, d₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] using Iff.of_eq (congrArg (d ∈ ·) hS)

theorem commute12_of_degree_two (c : α)
    (hdegree : M.toMultigraph.degree
      (Quotient.mk M.vertexSetoid c) = 2) :
    M.r1 (M.r2 c) = M.r2 (M.r1 c) := by
  have hvertex : M.toMultigraph.vertex (Quotient.mk M.halfedgeSetoid (M.r1 (M.r2 c))) =
      Quotient.mk M.vertexSetoid c :=
    Quotient.sound (M.vertexSetoid.symm
      (M.vertexSetoid.trans (M.vertex_r2 c) (M.vertex_r1 (M.r2 c))))
  rcases (M.incident_iff_pair_of_degree_two c hdegree _).mp hvertex with h | h
  · rcases (M.halfedge_mk_eq_iff _ _).mp h with h | h
    · have he : M.r2 c = M.r1 c := by
        simpa only [M.involutive1 (M.r2 c)] using congrArg M.r1 h
      exact (M.r1_ne_r2_of_degree_two c hdegree he.symm).elim
    · exact (M.free1 (M.r2 c) (by
        simpa only [M.involutive2 (M.r1 (M.r2 c))] using congrArg M.r2 h)).elim
  · rcases (M.halfedge_mk_eq_iff _ _).mp h with h | h
    · exact (M.free2 c (M.r1.injective h)).elim
    · simpa only [M.involutive2 (M.r1 (M.r2 c))] using congrArg M.r2 h

/-- Connectivity and a surviving high-degree vertex rule out center loops,
so every center flag leaves the vertex under `r0`. -/
theorem flag_exit_of_degree_two_connected_high (v : M.Vertex)
    (hdegree : M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected)
    (hhigh : ∃ w : M.toMultigraph.Vertex, 3 ≤ M.toMultigraph.degree w) :
    ∀ f : α, (Quotient.mk M.vertexSetoid f : M.Vertex) = v →
      (Quotient.mk M.vertexSetoid (M.r0 f) : M.Vertex) ≠ v := by
  have hother : ∃ w : M.toMultigraph.Vertex, w ≠ v := by
    obtain ⟨w, hw⟩ := hhigh
    refine ⟨w, ?_⟩
    intro heq
    rw [heq, hdegree] at hw
    omega
  have hexternal := M.toMultigraph.external_of_degree_two_connected
    v hdegree hconn hother
  intro f hf
  exact hexternal (Quotient.mk M.halfedgeSetoid f) hf

/-- Pointwise degree-two algebra supplies all local splice hypotheses.  The
externality premise is exactly the conclusion of the previous theorem. -/
noncomputable def localSuppressionDataOfDegreeTwo (v : M.Vertex)
    (hdegree : M.toMultigraph.degree v = 2)
    (hexternal : ∀ f : α,
      (Quotient.mk M.vertexSetoid f : M.Vertex) = v →
      (Quotient.mk M.vertexSetoid (M.r0 f) : M.Vertex) ≠ v) :
    M.LocalSuppressionData where
  center f := (Quotient.mk M.vertexSetoid f : M.Vertex) = v
  stable1 f := by
    have heq : (Quotient.mk M.vertexSetoid (M.r1 f) : M.Vertex) =
        Quotient.mk M.vertexSetoid f :=
      Quotient.sound (M.vertexSetoid.symm (M.vertex_r1 f))
    rw [heq]
  stable2 f := by
    have heq : (Quotient.mk M.vertexSetoid (M.r2 f) : M.Vertex) =
        Quotient.mk M.vertexSetoid f :=
      Quotient.sound (M.vertexSetoid.symm (M.vertex_r2 f))
    rw [heq]
  external := hexternal
  commute12 f hf := by
    apply M.commute12_of_degree_two f
    rw [hf]
    exact hdegree
  separated12 f hf := by
    apply M.r1_ne_r2_of_degree_two f
    rw [hf]
    exact hdegree

noncomputable def localSuppressionDataOfDegreeTwoConnectedHigh (v : M.Vertex)
    (hdegree : M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected)
    (hhigh : ∃ w : M.toMultigraph.Vertex, 3 ≤ M.toMultigraph.degree w) :
    M.LocalSuppressionData :=
  M.localSuppressionDataOfDegreeTwo v hdegree
    (M.flag_exit_of_degree_two_connected_high v hdegree hconn hhigh)

end GinibreProducts.Ribbon.FlagMap

namespace GinibreProducts.Ribbon.FlagMap

variable {α : Type*} (M : FlagMap α)

theorem system_connected_of_face {f g : α} (h : M.faceSetoid f g) :
    M.system.Connected f g := by
  refine Setoid.eqvGen_le (s := Relation.EqvGen.setoid M.system.Step) ?_ h
  rintro a b (rfl | rfl)
  · exact M.system.connected_generator 0 a
  · exact M.system.connected_generator 1 a

namespace LocalSuppressionData

variable {M} (D : M.LocalSuppressionData)

theorem retract_r2 (f : α) : D.map.r2 (D.retract f) = D.retract (M.r2 f) := by
  classical
  apply Subtype.ext
  change M.r2 (D.retract f).val = (D.retract (M.r2 f)).val
  by_cases hf : D.center f
  · have h2 := (D.stable2 f).mpr hf
    rw [D.retract_val_of_center _ hf, D.retract_val_of_center _ h2]
    exact (M.commute02 f).symm
  · have h2 : ¬ D.center (M.r2 f) := fun h => hf ((D.stable2 f).mp h)
    rw [D.retract_val_of_not_center _ hf, D.retract_val_of_not_center _ h2]

theorem retract_system_connected {f g : α} (h : M.system.Connected f g) :
    D.map.system.Connected (D.retract f) (D.retract g) := by
  refine Setoid.eqvGen_le
    (s := Setoid.comap D.retract (Relation.EqvGen.setoid D.map.system.Step)) ?_ h
  rintro a b ⟨i, rfl⟩
  refine Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)) i
  · exact D.map.system_connected_of_face (D.retract_face_r0 a)
  · exact D.map.system_connected_of_face (D.retract_face_r1 a)
  · change D.map.system.Connected (D.retract a) (D.retract (M.r2 a))
    rw [← D.retract_r2 a]
    exact D.map.system.connected_generator 2 (D.retract a)

theorem map_system_connected (hM : M.system.IsConnected) : D.map.system.IsConnected := by
  intro f g
  have h := D.retract_system_connected (hM f.val g.val)
  rw [D.retract_alive f, D.retract_alive g] at h
  exact h

end LocalSuppressionData
end GinibreProducts.Ribbon.FlagMap

end
