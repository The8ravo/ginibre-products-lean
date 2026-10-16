import GinibreProducts.Ribbon.Core
import Mathlib.Data.Fintype.Sum

/-! Suppression of one degree-two vertex in a finite incidence multigraph.
The two distinct incidences at the vertex are removed, and the two external
ports are paired directly.  Neither parallel edges nor loops at surviving
vertices are identified. -/

set_option autoImplicit false
open scoped BigOperators
open scoped BigOperators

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

namespace SuppressionData

variable {G : FiniteMultigraph} (D : SuppressionData G)

theorem left_incident : G.vertex D.left = D.center :=
  (D.incident D.left).mpr (Or.inl rfl)

theorem right_incident : G.vertex D.right = D.center :=
  (D.incident D.right).mpr (Or.inr rfl)

theorem ne_left_of_survives (d : G.Dart)
    (hd : G.vertex d ≠ D.center) : d ≠ D.left := by
  intro h
  apply hd
  simpa only [h] using D.left_incident

theorem ne_right_of_survives (d : G.Dart)
    (hd : G.vertex d ≠ D.center) : d ≠ D.right := by
  intro h
  apply hd
  simpa only [h] using D.right_incident

/-- Splice the external ports of the two edges meeting the removed vertex. -/
def rawFlip (d : G.Dart) : G.Dart :=
  if G.edgeFlip d = D.left then G.edgeFlip D.right
  else if G.edgeFlip d = D.right then G.edgeFlip D.left
  else G.edgeFlip d

theorem rawFlip_survives (d : G.Dart)
    (_hd : G.vertex d ≠ D.center) :
    G.vertex (D.rawFlip d) ≠ D.center := by
  by_cases hl : G.edgeFlip d = D.left
  · simpa only [rawFlip, if_pos hl] using D.right_external
  · by_cases hr : G.edgeFlip d = D.right
    · simpa only [rawFlip, if_neg hl, if_pos hr] using D.left_external
    · simp only [rawFlip, if_neg hl, if_neg hr]
      intro h
      exact ((D.incident (G.edgeFlip d)).mp h).elim hl hr

theorem rawFlip_involutive (d : G.Dart)
    (hd : G.vertex d ≠ D.center) :
    D.rawFlip (D.rawFlip d) = d := by
  by_cases hl : G.edgeFlip d = D.left
  · have hback : G.edgeFlip D.left = d := by
      rw [← hl, G.edgeFlip_edgeFlip]
    simp [rawFlip, hl, D.distinct.symm, hback]
  · by_cases hr : G.edgeFlip d = D.right
    · have hback : G.edgeFlip D.right = d := by
        rw [← hr, G.edgeFlip_edgeFlip]
      simp [rawFlip, hr, D.distinct.symm, hback]
    · have hdl := D.ne_left_of_survives d hd
      have hdr := D.ne_right_of_survives d hd
      simp [rawFlip, hl, hr, hdl, hdr]

theorem rawFlip_fixedpointfree (d : G.Dart)
    (_hd : G.vertex d ≠ D.center) : D.rawFlip d ≠ d := by
  intro heq
  by_cases hl : G.edgeFlip d = D.left
  · rw [rawFlip, if_pos hl] at heq
    have hrl : D.right = D.left := calc
      D.right = G.edgeFlip (G.edgeFlip D.right) :=
        (G.involutive D.right).symm
      _ = G.edgeFlip d := congrArg G.edgeFlip heq
      _ = D.left := hl
    exact D.distinct hrl.symm
  · by_cases hr : G.edgeFlip d = D.right
    · rw [rawFlip, if_neg hl, if_pos hr] at heq
      have hlr : D.left = D.right := calc
        D.left = G.edgeFlip (G.edgeFlip D.left) :=
          (G.involutive D.left).symm
        _ = G.edgeFlip d := congrArg G.edgeFlip heq
        _ = D.right := hr
      exact D.distinct hlr
    · rw [rawFlip, if_neg hl, if_neg hr] at heq
      exact G.fixedpointfree d heq

/-- The graph obtained by the actual incidence splice. -/
def graph : FiniteMultigraph where
  Vertex := {w : G.Vertex // w ≠ D.center}
  Dart := {d : G.Dart // G.vertex d ≠ D.center}
  vertexFintype := inferInstance
  dartFintype := inferInstance
  vertexDecidableEq := inferInstance
  dartDecidableEq := inferInstance
  edgeFlip :=
    { toFun := fun d => ⟨D.rawFlip d.val, D.rawFlip_survives d.val d.property⟩
      invFun := fun d => ⟨D.rawFlip d.val, D.rawFlip_survives d.val d.property⟩
      left_inv := fun d => Subtype.ext (D.rawFlip_involutive d.val d.property)
      right_inv := fun d => Subtype.ext (D.rawFlip_involutive d.val d.property) }
  involutive := fun d => Subtype.ext (D.rawFlip_involutive d.val d.property)
  fixedpointfree := fun d h =>
    D.rawFlip_fixedpointfree d.val d.property (congrArg Subtype.val h)
  vertex := fun d => ⟨G.vertex d.val, d.property⟩

@[simp] theorem graph_vertex_val (d : D.graph.Dart) :
    (D.graph.vertex d).val = G.vertex d.val := rfl

@[simp] theorem graph_edgeFlip_val (d : D.graph.Dart) :
    (D.graph.edgeFlip d).val = D.rawFlip d.val := rfl

/-- Suppression preserves every surviving incidence degree exactly. -/
theorem graph_degree (w : D.graph.Vertex) :
    D.graph.degree w = G.degree w.val := by
  classical
  unfold degree
  apply Finset.card_bij (fun d _ => d.val)
  · intro d hd
    have heq : D.graph.vertex d = w := (Finset.mem_filter.mp hd).2
    have hv : G.vertex d.val = w.val := congrArg Subtype.val heq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  · intro d _ e _ hde
    exact Subtype.ext hde
  · intro d hd
    have hd' : G.vertex d = w.val := (Finset.mem_filter.mp hd).2
    let e : D.graph.Dart := ⟨d, by rw [hd']; exact w.property⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact Subtype.ext hd'

/-- In particular, suppressing a degree-two vertex in a two-core keeps minimum
degree two. -/
theorem graph_minDegree_two (h : ∀ w, 2 ≤ G.degree w) :
    ∀ w, 2 ≤ D.graph.degree w := by
  intro w
  rw [D.graph_degree]
  exact h w.val

end SuppressionData
end FiniteMultigraph
end GinibreProducts.Ribbon

namespace GinibreProducts.Ribbon.SuppressionPath

/-- A path can bypass a removed vertex if both ordinary surviving edges and
each two-edge passage through that vertex have surviving replacements. -/
theorem reflTransGen_bypass_vertex
    {α : Type*} {r s : α → α → Prop} {v a b : α}
    (hkeep : ∀ x y, r x y → x ≠ v → y ≠ v → Relation.ReflTransGen s x y)
    (hbridge : ∀ x y, r x v → r v y → x ≠ v → y ≠ v →
      Relation.ReflTransGen s x y)
    (hab : Relation.ReflTransGen r a b) (ha : a ≠ v) (hb : b ≠ v) :
    Relation.ReflTransGen s a b := by
  have hstrong :
      (b = v ∧ ∃ z, Relation.ReflTransGen s a z ∧ r z v ∧ z ≠ v) ∨
        (b ≠ v ∧ Relation.ReflTransGen s a b) := by
    clear hb
    induction hab with
    | refl => exact Or.inr ⟨ha, Relation.ReflTransGen.refl⟩
    | @tail x y hax hxy ih =>
        by_cases hy : y = v
        · apply Or.inl
          refine ⟨hy, ?_⟩
          by_cases hx : x = v
          · rcases ih with ih | ih
            · exact ih.2
            · exact (ih.1 hx).elim
          · rcases ih with ih | ih
            · exact (hx ih.1).elim
            · exact ⟨x, ih.2, by simpa only [hy] using hxy, hx⟩
        · apply Or.inr
          refine ⟨hy, ?_⟩
          by_cases hx : x = v
          · rcases ih with ih | ih
            · rcases ih.2 with ⟨z, haz, hzv, hz⟩
              have hvy : r v y := by simpa only [hx] using hxy
              exact haz.trans (hbridge z y hzv hvy hz hy)
            · exact (ih.1 hx).elim
          · rcases ih with ih | ih
            · exact (hx ih.1).elim
            · exact ih.2.trans (hkeep x y hxy hx hy)
  rcases hstrong with hbad | hgood
  · exact (hb hbad.1).elim
  · exact hgood.2

end GinibreProducts.Ribbon.SuppressionPath

namespace GinibreProducts.Ribbon
namespace FiniteMultigraph
namespace SuppressionData

variable {G : FiniteMultigraph} (D : SuppressionData G)

/-- Surviving adjacency, viewed on the old vertex type for path normalization. -/
def SurvivingAdjacent (x y : G.Vertex) : Prop :=
  ∃ d : D.graph.Dart,
    G.vertex d.val = x ∧ G.vertex (D.rawFlip d.val) = y

theorem survivingAdjacent_of_adjacent {x y : G.Vertex}
    (hxy : G.Adjacent x y) (hx : x ≠ D.center) (hy : y ≠ D.center) :
    D.SurvivingAdjacent x y := by
  rcases hxy with ⟨d, hdx, hdy⟩
  have hd : G.vertex d ≠ D.center := by
    intro h
    exact hx (hdx.symm.trans h)
  have hl : G.edgeFlip d ≠ D.left := by
    intro h
    apply hy
    calc
      y = G.vertex (G.edgeFlip d) := hdy.symm
      _ = G.vertex D.left := congrArg G.vertex h
      _ = D.center := D.left_incident
  have hr : G.edgeFlip d ≠ D.right := by
    intro h
    apply hy
    calc
      y = G.vertex (G.edgeFlip d) := hdy.symm
      _ = G.vertex D.right := congrArg G.vertex h
      _ = D.center := D.right_incident
  refine ⟨⟨d, hd⟩, hdx, ?_⟩
  simpa only [rawFlip, if_neg hl, if_neg hr] using hdy

theorem survivingPath_through_center {x y : G.Vertex}
    (hxv : G.Adjacent x D.center) (hvy : G.Adjacent D.center y)
    (hx : x ≠ D.center) (_hy : y ≠ D.center) :
    Relation.ReflTransGen D.SurvivingAdjacent x y := by
  rcases hxv with ⟨d, hdx, hdv⟩
  rcases hvy with ⟨e, hev, hey⟩
  have hd : G.vertex d ≠ D.center := by
    intro h
    exact hx (hdx.symm.trans h)
  rcases (D.incident (G.edgeFlip d)).mp hdv with hdl | hdr
  · rcases (D.incident e).mp hev with hel | her
    · subst e
      have hback : G.edgeFlip D.left = d := by
        rw [← hdl, G.edgeFlip_edgeFlip]
      have hxy : x = y := hdx.symm.trans ((congrArg G.vertex hback).symm.trans hey)
      exact hxy ▸ Relation.ReflTransGen.refl
    · subst e
      apply Relation.ReflTransGen.single
      refine ⟨⟨d, hd⟩, hdx, ?_⟩
      simpa only [rawFlip, if_pos hdl] using hey
  · rcases (D.incident e).mp hev with hel | her
    · subst e
      apply Relation.ReflTransGen.single
      refine ⟨⟨d, hd⟩, hdx, ?_⟩
      have hdl : G.edgeFlip d ≠ D.left := by
        simpa only [hdr] using D.distinct.symm
      simpa only [rawFlip, if_neg hdl, if_pos hdr] using hey
    · subst e
      have hback : G.edgeFlip D.right = d := by
        rw [← hdr, G.edgeFlip_edgeFlip]
      have hxy : x = y := hdx.symm.trans ((congrArg G.vertex hback).symm.trans hey)
      exact hxy ▸ Relation.ReflTransGen.refl

/-- A total vertex map used only to transport paths.  Its value at the removed
vertex is irrelevant after the bypass normalization. -/
def liftVertex (x : G.Vertex) : D.graph.Vertex :=
  if hx : x ≠ D.center then ⟨x, hx⟩
  else ⟨G.vertex (G.edgeFlip D.left), D.left_external⟩

theorem survivingAdjacent_lift {x y : G.Vertex}
    (hxy : D.SurvivingAdjacent x y) :
    D.graph.Adjacent (D.liftVertex x) (D.liftVertex y) := by
  rcases hxy with ⟨d, hdx, hdy⟩
  have hx : x ≠ D.center := by
    intro h
    exact d.property (hdx.trans h)
  have hy : y ≠ D.center := by
    intro h
    exact D.rawFlip_survives d.val d.property (hdy.trans h)
  refine ⟨d, ?_, ?_⟩
  · apply Subtype.ext
    change G.vertex d.val = (D.liftVertex x).val
    simpa only [liftVertex, dif_pos hx] using hdx
  · apply Subtype.ext
    change G.vertex (D.rawFlip d.val) = (D.liftVertex y).val
    simpa only [liftVertex, dif_pos hy] using hdy

/-- The actual splice preserves connectivity. -/
theorem graph_connected (hconn : G.Connected) : D.graph.Connected := by
  refine ⟨⟨⟨G.vertex (G.edgeFlip D.left), D.left_external⟩⟩, ?_⟩
  intro x y
  change Relation.ReflTransGen D.graph.Adjacent x y
  have hpath := hconn.2 x.val y.val
  change Relation.ReflTransGen G.Adjacent x.val y.val at hpath
  have havoid : Relation.ReflTransGen D.SurvivingAdjacent x.val y.val :=
    SuppressionPath.reflTransGen_bypass_vertex
      (fun a b hab ha hb => Relation.ReflTransGen.single
        (D.survivingAdjacent_of_adjacent hab ha hb))
      (fun a b hab hbc ha hb => D.survivingPath_through_center hab hbc ha hb)
      hpath x.property y.property
  have hlift := Relation.ReflTransGen.lift D.liftVertex
    (fun _ _ h => D.survivingAdjacent_lift h) _ _ havoid
  change Relation.ReflTransGen D.graph.Adjacent
    (D.liftVertex x.val) (D.liftVertex y.val) at hlift
  have hx : D.liftVertex x.val = x := by
    apply Subtype.ext
    simp only [liftVertex, dif_pos x.property]
  have hy : D.liftVertex y.val = y := by
    apply Subtype.ext
    simp only [liftVertex, dif_pos y.property]
  rw [hx, hy] at hlift
  exact hlift

end SuppressionData

/-- In a connected graph with another vertex, a degree-two vertex cannot
carry a loop: its two incidences would exhaust its degree and isolate it. -/
theorem external_of_degree_two_connected (G : FiniteMultigraph) (v : G.Vertex)
    (hdegree : G.degree v = 2) (hconn : G.Connected)
    (hother : ∃ w : G.Vertex, w ≠ v) :
    ∀ d : G.Dart, G.vertex d = v → G.vertex (G.edgeFlip d) ≠ v := by
  classical
  intro d hd hfd
  let t : Finset G.Dart := Finset.univ.filter fun e => G.vertex e = v
  have ht : t.card = 2 := hdegree
  have hpair : ({d, G.edgeFlip d} : Finset G.Dart).card = 2 := by
    simp [(G.fixedpointfree d).symm]
  have hsub : ({d, G.edgeFlip d} : Finset G.Dart) ⊆ t := by
    intro e he
    rcases Finset.mem_insert.mp he with he | he
    · subst e
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
    · have he' := Finset.mem_singleton.mp he
      subst e
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfd⟩
  have heq : ({d, G.edgeFlip d} : Finset G.Dart) = t :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hexhaust : ∀ e : G.Dart, G.vertex e = v → e = d ∨ e = G.edgeFlip d := by
    intro e he
    have hemem : e ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    rw [← heq] at hemem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hemem
  have hclosed : ∀ x : G.Vertex, G.Adjacent v x → x = v := by
    intro x hx
    rcases hx with ⟨e, he, hfx⟩
    rcases hexhaust e he with he | he
    · subst e
      exact hfx.symm.trans hfd
    · subst e
      rw [G.edgeFlip_edgeFlip] at hfx
      exact hfx.symm.trans hd
  obtain ⟨w, hw⟩ := hother
  have hpath := hconn.2 v w
  change Relation.ReflTransGen G.Adjacent v w at hpath
  apply hw
  clear hw
  induction hpath with
  | refl => rfl
  | @tail x y hvx hxy ih =>
      apply hclosed y
      simpa only [ih] using hxy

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

end FiniteMultigraph
end GinibreProducts.Ribbon

namespace GinibreProducts.Ribbon
namespace FiniteMultigraph

/-- Removing the chosen vertex removes exactly one vertex. -/
theorem card_vertex_ne_add_one (G : FiniteMultigraph) (v : G.Vertex) :
    Fintype.card {w : G.Vertex // w ≠ v} + 1 = Fintype.card G.Vertex := by
  classical
  have hle := Fintype.card_subtype_le (fun w : G.Vertex => w = v)
  have hcard := Fintype.card_subtype_compl (fun w : G.Vertex => w = v)
  rw [Fintype.card_subtype_eq] at hle hcard
  change Fintype.card {w : G.Vertex // w ≠ v} = Fintype.card G.Vertex - 1 at hcard
  omega

/-- The incident fiber of a vertex with two specified, distinct darts has size two. -/
theorem card_incident_eq_two (G : FiniteMultigraph) (v : G.Vertex)
    (a b : G.Dart) (hab : a ≠ b)
    (hincident : ∀ d : G.Dart, G.vertex d = v ↔ d = a ∨ d = b) :
    Fintype.card {d : G.Dart // G.vertex d = v} = 2 := by
  classical
  calc
    Fintype.card {d : G.Dart // G.vertex d = v} =
        Fintype.card {d : G.Dart // d = a ∨ d = b} :=
      Fintype.card_congr (Equiv.subtypeEquivRight hincident)
    _ = 2 := Fintype.card_subtype_eq_or_eq_of_ne hab

/-- Removing all incidences at a degree-two vertex removes exactly two darts. -/
theorem card_dart_vertex_ne_add_two (G : FiniteMultigraph) (v : G.Vertex)
    (a b : G.Dart) (hab : a ≠ b)
    (hincident : ∀ d : G.Dart, G.vertex d = v ↔ d = a ∨ d = b) :
    Fintype.card {d : G.Dart // G.vertex d ≠ v} + 2 = Fintype.card G.Dart := by
  classical
  have hle := Fintype.card_subtype_le (fun d : G.Dart => G.vertex d = v)
  have hcard := Fintype.card_subtype_compl (fun d : G.Dart => G.vertex d = v)
  have hfiber := G.card_incident_eq_two v a b hab hincident
  rw [hfiber] at hle hcard
  change Fintype.card {d : G.Dart // G.vertex d ≠ v} = Fintype.card G.Dart - 2 at hcard
  omega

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

namespace GinibreProducts.Ribbon
namespace FiniteMultigraph
namespace SuppressionData

variable {G : FiniteMultigraph} (D : SuppressionData G)

theorem graph_card_vertex_add_one :
    Fintype.card D.graph.Vertex + 1 = Fintype.card G.Vertex := by
  change Fintype.card {w : G.Vertex // w ≠ D.center} + 1 = _
  exact G.card_vertex_ne_add_one D.center

theorem graph_card_dart_add_two :
    Fintype.card D.graph.Dart + 2 = Fintype.card G.Dart := by
  change Fintype.card {d : G.Dart // G.vertex d ≠ D.center} + 2 = _
  exact G.card_dart_vertex_ne_add_two D.center D.left D.right D.distinct D.incident

theorem graph_edgeCount_add_one :
    D.graph.edgeCount + 1 = G.edgeCount :=
  G.edgeCount_add_one_of_card_dart_add_two D.graph D.graph_card_dart_add_two

theorem graph_defect : D.graph.defect = G.defect :=
  G.defect_eq_of_card_vertex_add_one_of_card_dart_add_two D.graph
    D.graph_card_vertex_add_one D.graph_card_dart_add_two

end SuppressionData

/-- A finite sequence of actual incidence splices. -/
inductive SuppressionReduction : FiniteMultigraph → FiniteMultigraph → Prop
  | refl (G : FiniteMultigraph) : SuppressionReduction G G
  | step {G H : FiniteMultigraph} (D : SuppressionData G)
      (tail : SuppressionReduction D.graph H) : SuppressionReduction G H

namespace SuppressionReduction

theorem defect_eq {G H : FiniteMultigraph} (red : SuppressionReduction G H) :
    H.defect = G.defect := by
  induction red with
  | refl G => rfl
  | step D tail ih => exact ih.trans D.graph_defect

theorem edgeVertex_balance {G H : FiniteMultigraph}
    (red : SuppressionReduction G H) :
    H.edgeCount + Fintype.card G.Vertex =
      G.edgeCount + Fintype.card H.Vertex := by
  induction red with
  | refl G => rfl
  | step D tail ih =>
      have hv := D.graph_card_vertex_add_one
      have he := D.graph_edgeCount_add_one
      omega

theorem connected_result {G H : FiniteMultigraph}
    (red : SuppressionReduction G H) (hconn : G.Connected) : H.Connected := by
  induction red with
  | refl G => exact hconn
  | step D tail ih => exact ih (D.graph_connected hconn)

end SuppressionReduction

/-- Positive edge--vertex defect forces an actual vertex of degree at least
three, solely by the incidence handshaking identity. -/
theorem exists_highDegree_of_edgeCount_gt_vertexCard (G : FiniteMultigraph)
    (hmore : Fintype.card G.Vertex < G.edgeCount) :
    ∃ w : G.Vertex, 3 ≤ G.degree w := by
  classical
  by_contra hhigh
  have hdegree : ∀ w : G.Vertex, G.degree w ≤ 2 := by
    intro w
    have hn : ¬3 ≤ G.degree w := fun hw => hhigh ⟨w, hw⟩
    omega
  have hsum : (∑ w : G.Vertex, G.degree w) ≤ Fintype.card G.Vertex * 2 := by
    calc
      (∑ w : G.Vertex, G.degree w) ≤ ∑ _w : G.Vertex, (2 : ℕ) :=
        Finset.sum_le_sum (fun w _ => hdegree w)
      _ = Fintype.card G.Vertex * 2 := by simp
  have hhand := G.handshaking
  omega

/-- A connected graph of minimum degree two and positive defect has a finite
faithful suppression reduction to minimum degree three. -/
theorem exists_suppression_to_minDegree_three (G : FiniteMultigraph)
    (hconn : G.Connected) (hmin : ∀ w : G.Vertex, 2 ≤ G.degree w)
    (hmore : Fintype.card G.Vertex < G.edgeCount) :
    ∃ H : FiniteMultigraph, SuppressionReduction G H ∧
      H.Connected ∧ (∀ w : H.Vertex, 3 ≤ H.degree w) := by
  classical
  by_cases hthree : ∀ w : G.Vertex, 3 ≤ G.degree w
  · exact ⟨G, .refl G, hconn, hthree⟩
  · have hexact : ∃ v : G.Vertex, G.degree v = 2 := by
      by_contra hn
      apply hthree
      intro w
      have hne : G.degree w ≠ 2 := fun hw => hn ⟨w, hw⟩
      have hw := hmin w
      omega
    obtain ⟨v, hv⟩ := hexact
    obtain ⟨D, _hD⟩ := G.exists_suppressionData_of_degree_two_connected_high
      v hv hconn (G.exists_highDegree_of_edgeCount_gt_vertexCard hmore)
    have _hvcard := D.graph_card_vertex_add_one
    have hecard := D.graph_edgeCount_add_one
    have hmore' : Fintype.card D.graph.Vertex < D.graph.edgeCount := by omega
    obtain ⟨H, hred, hconnH, hminH⟩ := exists_suppression_to_minDegree_three
      D.graph (D.graph_connected hconn) (D.graph_minDegree_two hmin) hmore'
    exact ⟨H, .step D hred, hconnH, hminH⟩
termination_by Fintype.card G.Vertex
decreasing_by
  have _hvcard := D.graph_card_vertex_add_one
  omega

/-- Prune the actual incidences and then apply finitely many actual splices.
The result is connected, has minimum degree three, and retains the defect
of the original graph. This statement does not assert a surface contraction. -/
theorem exists_core_suppression (G : FiniteMultigraph) (hconn : G.Connected)
    (hmore : Fintype.card G.Vertex < G.edgeCount) :
    ∃ H : FiniteMultigraph,
      SuppressionReduction (G.inducedGraph G.twoCoreVertices) H ∧
      H.Connected ∧ (∀ v, 3 ≤ H.degree v) ∧ H.defect = G.defect := by
  have hc := G.connected_iff_isInducedConnected_univ.mp hconn
  have hn := G.twoCoreVertices_nonempty_of_connected_edgeCard_ge_vertexCard hc
    (Nat.le_of_lt hmore)
  have hcoreConn := G.inducedGraph_connected G.twoCoreVertices
    (G.twoCore_isInducedConnected hc hn)
  have hd := G.inducedGraph_twoCore_defect hc hn
  have hcoreMore :
      Fintype.card (G.inducedGraph G.twoCoreVertices).Vertex <
        (G.inducedGraph G.twoCoreVertices).edgeCount := by
    unfold defect at hd
    omega
  obtain ⟨H, red, hH, hmin⟩ :=
    (G.inducedGraph G.twoCoreVertices).exists_suppression_to_minDegree_three
      hcoreConn G.inducedGraph_twoCore_minDegree hcoreMore
  exact ⟨H, red, hH, hmin, red.defect_eq.trans hd⟩

/-- The reduced graph satisfies the manuscript's incidence bounds. -/
theorem exists_core_suppression_with_bounds (G : FiniteMultigraph)
    (hconn : G.Connected) (hmore : Fintype.card G.Vertex < G.edgeCount) :
    ∃ H : FiniteMultigraph,
      SuppressionReduction (G.inducedGraph G.twoCoreVertices) H ∧
      H.Connected ∧ (∀ v, 3 ≤ H.degree v) ∧ H.defect = G.defect ∧
      (Fintype.card H.Vertex : ℤ) ≤ 2 * G.defect ∧
      (H.edgeCount : ℤ) ≤ 3 * G.defect := by
  obtain ⟨H, red, hc, hm, hd⟩ := G.exists_core_suppression hconn hmore
  let D := H.reducedDegreeData hm
  have hD : D.defect = G.defect := hd
  have hv := D.vertex_le_two_defect
  have he := D.edge_le_three_defect
  rw [hD] at hv he
  exact ⟨H, red, hc, hm, hd, hv, he⟩

end FiniteMultigraph
end GinibreProducts.Ribbon

