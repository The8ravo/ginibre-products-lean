import GinibreProducts.Ribbon.CycleOrientationCoordinates
import GinibreProducts.Ribbon.OrientedPresentation

/-!
# A standalone cyclic ribbon and its literal closure

The three flag moves are constructed from a cyclic successor and a strip
return bit.  The construction needs no existing ribbon.  The comparison
with a connected degree-two ribbon preserves every original flag move.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CycleClosure

abbrev Flag (I : Type) := I × Bool × Bool

def move0 {I : Type} (p : Equiv.Perm I) (twist : I → Bool) (x : Flag I) : Flag I :=
  if x.2.1 then
    (p.symm x.1, false, Bool.xor x.2.2 (twist (p.symm x.1)))
  else
    (p x.1, true, Bool.xor x.2.2 (twist x.1))

def move1 {I : Type} (x : Flag I) : Flag I := (x.1, !x.2.1, x.2.2)

def move2 {I : Type} (x : Flag I) : Flag I := (x.1, x.2.1, !x.2.2)

theorem move0_involutive {I : Type} (p : Equiv.Perm I) (twist : I → Bool) :
    Function.Involutive (move0 p twist) := by
  rintro ⟨i, b, c⟩
  cases b
  · cases ht : twist i <;> cases c <;> simp [move0, ht]
  · cases ht : twist (p.symm i) <;> cases c <;> simp [move0, ht]

theorem move1_involutive {I : Type} : Function.Involutive (@move1 I) := by
  rintro ⟨i, b, c⟩
  cases b <;> rfl

theorem move2_involutive {I : Type} : Function.Involutive (@move2 I) := by
  rintro ⟨i, b, c⟩
  cases c <;> rfl

/-- A permutation of vertices, with an independent strip bit on each
forward edge, defines an actual flag map. -/
def flagMap {I : Type} (p : Equiv.Perm I) (twist : I → Bool) : FlagMap (Flag I) where
  r0 :=
    { toFun := move0 p twist
      invFun := move0 p twist
      left_inv := move0_involutive p twist
      right_inv := move0_involutive p twist }
  r1 :=
    { toFun := move1
      invFun := move1
      left_inv := move1_involutive
      right_inv := move1_involutive }
  r2 :=
    { toFun := move2
      invFun := move2
      left_inv := move2_involutive
      right_inv := move2_involutive }
  involutive0 := move0_involutive p twist
  involutive1 := move1_involutive
  involutive2 := move2_involutive
  free0 := by
    rintro ⟨i, b, c⟩ h
    have hb := congrArg (fun x : Flag I => x.2.1) h
    cases b <;> simp [move0] at hb
  free1 := by
    rintro ⟨i, b, c⟩ h
    have hb := congrArg (fun x : Flag I => x.2.1) h
    cases b <;> simp [move1] at hb
  free2 := by
    rintro ⟨i, b, c⟩ h
    have hc := congrArg (fun x : Flag I => x.2.2) h
    cases c <;> simp [move2] at hc
  commute02 := by
    rintro ⟨i, b, c⟩
    cases b
    · cases c <;> cases ht : twist i <;> simp [move0, move2, ht]
    · cases c <;> cases ht : twist (p.symm i) <;> simp [move0, move2, ht]
  separated02 := by
    rintro ⟨i, b, c⟩ h
    have hb := congrArg (fun x : Flag I => x.2.1) h
    cases b <;> simp [move0, move2] at hb

variable {I : Type} (p : Equiv.Perm I) (twist : I → Bool)

private theorem vertex_index_invariant {f g : Flag I}
    (h : (flagMap p twist).vertexSetoid f g) : f.1 = g.1 := by
  change Relation.EqvGen
    (fun f g => (flagMap p twist).r1 f = g ∨ (flagMap p twist).r2 f = g) f g at h
  induction h with
  | rel f g h => rcases h with rfl | rfl <;> rfl
  | refl f => rfl
  | symm f g _ ih => exact ih.symm
  | trans f g h _ _ hfg hgh => exact hfg.trans hgh

/-- Forgetting the two endpoint bits identifies the actual vertex quotient. -/
def vertexEquiv : (flagMap p twist).Vertex ≃ I where
  toFun := Quotient.lift (fun f : Flag I => f.1)
    (fun _ _ h => vertex_index_invariant p twist h)
  invFun i := Quotient.mk _ (i, false, false)
  left_inv v := by
    induction v using Quotient.inductionOn with
    | h f =>
      rcases f with ⟨i, b, c⟩
      cases b <;> cases c
      · rfl
      · exact Quotient.sound ((flagMap p twist).vertex_r2 (i, false, false))
      · exact Quotient.sound ((flagMap p twist).vertex_r1 (i, false, false))
      · exact Quotient.sound ((flagMap p twist).vertexSetoid.trans
          ((flagMap p twist).vertex_r1 (i, false, false))
          ((flagMap p twist).vertex_r2 (i, true, false)))
  right_inv _ := rfl

@[simp] theorem vertexEquiv_mk (i : I) (b c : Bool) :
    vertexEquiv p twist (Quotient.mk _ (i, b, c)) = i := rfl

/-- The two half-edges at every vertex remain distinct. -/
def halfedgeEquiv : (flagMap p twist).Halfedge ≃ I × Bool where
  toFun := Quotient.lift (fun f : Flag I => (f.1, f.2.1)) (by
    intro f g h
    rcases h with rfl | rfl <;> rfl)
  invFun x := Quotient.mk _ (x.1, x.2, false)
  left_inv d := by
    induction d using Quotient.inductionOn with
    | h f =>
      rcases f with ⟨i, b, c⟩
      cases c
      · rfl
      · exact Quotient.sound (Or.inr rfl)
  right_inv _ := rfl

@[simp] theorem halfedgeEquiv_mk (i : I) (b c : Bool) :
    halfedgeEquiv p twist (Quotient.mk _ (i, b, c)) = (i, b) := rfl

theorem halfedgeVertex_index (d : (flagMap p twist).Halfedge) :
    vertexEquiv p twist ((flagMap p twist).halfedgeVertex d) =
      (halfedgeEquiv p twist d).1 := by
  induction d using Quotient.inductionOn with
  | h f => rfl

theorem degree_two [Fintype I] (v : (flagMap p twist).toMultigraph.Vertex) :
    (flagMap p twist).toMultigraph.degree v = 2 := by
  classical
  unfold FiniteMultigraph.degree
  calc
    _ = (Finset.univ : Finset Bool).card := by
      apply Finset.card_bij (fun d _ => (halfedgeEquiv p twist d).2)
      · intro d hd
        exact Finset.mem_univ _
      · intro d hd e he hde
        apply (halfedgeEquiv p twist).injective
        apply Prod.ext ?_ hde
        have hdv := (Finset.mem_filter.mp hd).2
        have hev := (Finset.mem_filter.mp he).2
        rw [← halfedgeVertex_index p twist d, ← halfedgeVertex_index p twist e]
        exact congrArg (vertexEquiv p twist) (hdv.trans hev.symm)
      · intro b hb
        let d := (halfedgeEquiv p twist).symm (vertexEquiv p twist v, b)
        refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · apply (vertexEquiv p twist).injective
          change vertexEquiv p twist ((flagMap p twist).halfedgeVertex d) =
            vertexEquiv p twist v
          rw [halfedgeVertex_index]
          exact congrArg Prod.fst ((halfedgeEquiv p twist).apply_symm_apply
            (vertexEquiv p twist v, b))
        · exact congrArg Prod.snd ((halfedgeEquiv p twist).apply_symm_apply
            (vertexEquiv p twist v, b))
    _ = 2 := by decide

theorem adjacent_forward [Fintype I] (i : I) :
    (flagMap p twist).toMultigraph.Adjacent
      ((vertexEquiv p twist).symm i) ((vertexEquiv p twist).symm (p i)) := by
  refine ⟨Quotient.mk _ (i, false, false), rfl, ?_⟩
  apply (vertexEquiv p twist).injective
  rfl

def rawRole (q : I → Bool) (x : Flag I) : Bool :=
  if x.2.1 then !(q (p.symm x.1)) else q x.1

/-- Raw row/column roles are chosen on each literal forward edge.  They
are independent of the prescribed face direction and of the strip bit. -/
def rawColoring (q : I → Bool) : RawEndpointColoring (flagMap p twist) where
  raw := rawRole p q
  along := by
    rintro ⟨i, b, c⟩
    change rawRole p q (move0 p twist (i, b, c)) = !(rawRole p q (i, b, c))
    cases b <;> simp [rawRole, move0]
  strip _ := rfl

@[simp] theorem rawColoring_forward (q : I → Bool) (i : I) (c : Bool) :
    (rawColoring p twist q).raw (i, false, c) = q i := rfl

@[simp] theorem rawColoring_reverse (q : I → Bool) (i : I) (c : Bool) :
    (rawColoring p twist q).raw (i, true, c) = !(q (p.symm i)) := rfl

theorem rawColoring_strip_bit (q : I → Bool) (i : I) (b c : Bool) :
    (rawColoring p twist q).raw (i, b, c) =
      (rawColoring p twist q).raw (i, b, false) := rfl

/-- Choosing the original raw roles on the actual forward representatives
recovers the original coloring on every flag. -/
theorem rawColoring_agrees {α : Type} {M : FlagMap α}
    (e : FlagIso (flagMap p twist) M) (R : RawEndpointColoring M) (x : Flag I) :
    (rawColoring p twist (fun i => R.raw (e.equiv (i, false, false)))).raw x =
      R.raw (e.equiv x) := by
  have hc (i : I) (b c : Bool) :
      R.raw (e.equiv (i, b, c)) = R.raw (e.equiv (i, b, false)) := by
    cases c
    · rfl
    · change R.raw (e.equiv ((flagMap p twist).r2 (i, b, false))) = _
      rw [e.map2, R.strip]
  rcases x with ⟨i, b, c⟩
  cases b
  · exact (hc i false c).symm
  · change (!(R.raw (e.equiv (p.symm i, false, false)))) = R.raw (e.equiv (i, true, c))
    have ha : R.raw (e.equiv ((flagMap p twist).r0 (i, true, c))) =
        !(R.raw (e.equiv (i, true, c))) := by
      rw [e.map0, R.along]
    change R.raw (e.equiv (p.symm i, false, Bool.xor c (twist (p.symm i)))) =
      !(R.raw (e.equiv (i, true, c))) at ha
    rw [hc] at ha
    simpa only [Bool.not_not] using congrArg Bool.not ha

private theorem reachable_symm (G : FiniteMultigraph) {v w : G.Vertex}
    (h : G.Reachable v w) : G.Reachable w v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      rcases hstep with ⟨d, hd, hd'⟩
      exact ih.head ⟨G.edgeFlip d, hd', by simpa only [G.edgeFlip_edgeFlip] using hd⟩

theorem next_val {N : ℕ} (hN : 0 < N) (i : Fin N) :
    (CycleFlagCoordinates.next hN i).val = if i.val + 1 < N then i.val + 1 else 0 := by
  unfold CycleFlagCoordinates.next
  split_ifs <;> rfl

theorem prev_val {N : ℕ} (hN : 0 < N) (i : Fin N) :
    (CycleFlagCoordinates.prev hN i).val = if i.val = 0 then N - 1 else i.val - 1 := by
  unfold CycleFlagCoordinates.prev
  split_ifs <;> rfl

theorem next_prev {N : ℕ} (hN : 0 < N) (i : Fin N) :
    CycleFlagCoordinates.next hN (CycleFlagCoordinates.prev hN i) = i := by
  apply Fin.ext
  simp only [next_val, prev_val]
  split_ifs <;> omega

theorem prev_next {N : ℕ} (hN : 0 < N) (i : Fin N) :
    CycleFlagCoordinates.prev hN (CycleFlagCoordinates.next hN i) = i := by
  have hs : Function.Surjective (CycleFlagCoordinates.next hN) :=
    fun j => ⟨CycleFlagCoordinates.prev hN j, next_prev hN j⟩
  have hi : Function.Injective (CycleFlagCoordinates.next hN) :=
    Finite.injective_iff_surjective.mpr hs
  apply hi
  exact next_prev hN (CycleFlagCoordinates.next hN i)

/-- The successor and predecessor are fixed independently of an existing map. -/
def cyclePermutation {N : ℕ} (hN : 0 < N) : Equiv.Perm (Fin N) where
  toFun := CycleFlagCoordinates.next hN
  invFun := CycleFlagCoordinates.prev hN
  left_inv := prev_next hN
  right_inv := next_prev hN

def cutTwist {N : ℕ} (τ : Bool) (i : Fin N) : Bool :=
  if i.val + 1 = N then τ else false

/-- The independently constructed cyclic ribbon, with its sole return bit. -/
def cycleMap {N : ℕ} (hN : 0 < N) (τ : Bool) : FlagMap (CycleFlagCoordinates.Flag N) :=
  flagMap (cyclePermutation hN) (cutTwist τ)

def cycleRawColoring {N : ℕ} (hN : 0 < N) (τ : Bool) (q : Fin N → Bool) :
    RawEndpointColoring (cycleMap hN τ) :=
  rawColoring (cyclePermutation hN) (cutTwist τ) q

@[simp] theorem cycleRawColoring_forward {N : ℕ} (hN : 0 < N) (τ : Bool)
    (q : Fin N → Bool) (i : Fin N) (c : Bool) :
    (cycleRawColoring hN τ q).raw (i, false, c) = q i := rfl

@[simp] theorem cycleRawColoring_reverse {N : ℕ} (hN : 0 < N) (τ : Bool)
    (q : Fin N → Bool) (i : Fin N) (c : Bool) :
    (cycleRawColoring hN τ q).raw (i, true, c) =
      !(q (CycleFlagCoordinates.prev hN i)) := rfl

theorem xor_cutTwist {N : ℕ} (τ c : Bool) (i : Fin N) :
    Bool.xor c (cutTwist τ i) =
      if i.val + 1 = N then CycleFlagCoordinates.toggle τ c else c := by
  by_cases h : i.val + 1 = N <;> cases τ <;> cases c <;>
    simp [cutTwist, CycleFlagCoordinates.toggle, h]

theorem prev_last_iff {N : ℕ} (hN : 0 < N) (i : Fin N) :
    (CycleFlagCoordinates.prev hN i).val + 1 = N ↔ i.val = 0 := by
  unfold CycleFlagCoordinates.prev
  split_ifs <;> simp_all <;> omega

theorem cycleMap_r0 {N : ℕ} (hN : 0 < N) (τ : Bool)
    (x : CycleFlagCoordinates.Flag N) :
    (cycleMap hN τ).r0 x = CycleFlagCoordinates.move0 hN τ x := by
  rcases x with ⟨i, b, c⟩
  cases b
  · change (CycleFlagCoordinates.next hN i, true, Bool.xor c (cutTwist τ i)) = _
    rw [xor_cutTwist]
    rfl
  · change (CycleFlagCoordinates.prev hN i, false,
      Bool.xor c (cutTwist τ (CycleFlagCoordinates.prev hN i))) = _
    rw [xor_cutTwist]
    simp only [prev_last_iff, CycleFlagCoordinates.move0, ↓reduceIte]

theorem cycleMap_r1 {N : ℕ} (hN : 0 < N) (τ : Bool)
    (x : CycleFlagCoordinates.Flag N) :
    (cycleMap hN τ).r1 x = CycleFlagCoordinates.move1 x := rfl

theorem cycleMap_r2 {N : ℕ} (hN : 0 < N) (τ : Bool)
    (x : CycleFlagCoordinates.Flag N) :
    (cycleMap hN τ).r2 x = CycleFlagCoordinates.move2 x := rfl

def cycleVertexEquiv {N : ℕ} (hN : 0 < N) (τ : Bool) :
    (cycleMap hN τ).Vertex ≃ Fin N :=
  vertexEquiv (cyclePermutation hN) (cutTwist τ)

theorem cycleMap_degree_two {N : ℕ} (hN : 0 < N) (τ : Bool)
    (v : (cycleMap hN τ).toMultigraph.Vertex) :
    (cycleMap hN τ).toMultigraph.degree v = 2 :=
  degree_two (cyclePermutation hN) (cutTwist τ) v

theorem cycleMap_connected {N : ℕ} (hN : 0 < N) (τ : Bool) :
    (cycleMap hN τ).toMultigraph.Connected := by
  let e := cycleVertexEquiv hN τ
  have hfrom : ∀ (n : ℕ) (hn : n < N),
      (cycleMap hN τ).toMultigraph.Reachable (e.symm ⟨0, hN⟩) (e.symm ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero => intro hn; exact Relation.ReflTransGen.refl
    | succ n ih =>
        intro hn
        have hn' : n < N := by omega
        have hs : cyclePermutation hN (⟨n, hn'⟩ : Fin N) = ⟨n + 1, hn⟩ := by
          simp [cyclePermutation, CycleFlagCoordinates.next, hn]
        apply (ih hn').tail
        have ha := adjacent_forward (cyclePermutation hN) (cutTwist τ) (⟨n, hn'⟩ : Fin N)
        change (cycleMap hN τ).toMultigraph.Adjacent
          (e.symm ⟨n, hn'⟩) (e.symm (cyclePermutation hN (⟨n, hn'⟩ : Fin N))) at ha
        rw [hs] at ha
        exact ha
  have hv (v : (cycleMap hN τ).toMultigraph.Vertex) :
      (cycleMap hN τ).toMultigraph.Reachable (e.symm ⟨0, hN⟩) v := by
    have hp := hfrom (e v).val (e v).isLt
    change (cycleMap hN τ).toMultigraph.Reachable (e.symm ⟨0, hN⟩) (e.symm (e v)) at hp
    rw [e.symm_apply_apply] at hp
    exact hp
  exact ⟨⟨e.symm ⟨0, hN⟩⟩, fun v w => (reachable_symm _ (hv v)).trans (hv w)⟩

theorem cycleMap_vertex_card {N : ℕ} (hN : 0 < N) (τ : Bool) :
    Fintype.card (cycleMap hN τ).toMultigraph.Vertex = N := by
  letI : Fintype (cycleMap hN τ).Vertex := (cycleMap hN τ).toMultigraph.vertexFintype
  exact (Fintype.card_congr (cycleVertexEquiv hN τ)).trans (Fintype.card_fin N)

def cycleRoot {N : ℕ} (hN : 0 < N) : CycleFlagCoordinates.Flag N :=
  (⟨0, hN⟩, false, false)

theorem cycleMap_forward_power {N : ℕ} (hN : 0 < N) (τ c : Bool)
    (n : ℕ) (hn : n < N) :
    (((cycleMap hN τ).r1 * (cycleMap hN τ).r0) ^ n) (⟨0, hN⟩, false, c) =
      ((⟨n, hn⟩ : Fin N), false, c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hn' : n < N := by omega
      have hcut : n + 1 ≠ N := by omega
      rw [pow_succ']
      change (cycleMap hN τ).r1 ((cycleMap hN τ).r0
        ((((cycleMap hN τ).r1 * (cycleMap hN τ).r0) ^ n)
          (⟨0, hN⟩, false, c))) = _
      rw [ih hn', cycleMap_r0, cycleMap_r1]
      simp [CycleFlagCoordinates.move0, CycleFlagCoordinates.move1,
        CycleFlagCoordinates.next, hn, hcut]

/-- The chosen return bit is a literal original-flag equation. -/
theorem cycleMap_forward_return {N : ℕ} (hN : 0 < N) (τ c : Bool) :
    (((cycleMap hN τ).r1 * (cycleMap hN τ).r0) ^ N) (⟨0, hN⟩, false, c) =
      ((⟨0, hN⟩ : Fin N), false, CycleFlagCoordinates.toggle τ c) := by
  have hlast : N - 1 + 1 = N := by omega
  have hn : N - 1 < N := by omega
  have hp : ((cycleMap hN τ).r1 * (cycleMap hN τ).r0) ^ N =
      ((cycleMap hN τ).r1 * (cycleMap hN τ).r0) *
        ((cycleMap hN τ).r1 * (cycleMap hN τ).r0) ^ (N - 1) :=
    (congrArg (fun n => ((cycleMap hN τ).r1 * (cycleMap hN τ).r0) ^ n)
      hlast.symm).trans (pow_succ' _ _)
  rw [hp]
  change (cycleMap hN τ).r1 ((cycleMap hN τ).r0
    ((((cycleMap hN τ).r1 * (cycleMap hN τ).r0) ^ (N - 1))
      (⟨0, hN⟩, false, c))) = _
  rw [cycleMap_forward_power hN τ c (N - 1) hn, cycleMap_r0, cycleMap_r1]
  simp [CycleFlagCoordinates.move0, CycleFlagCoordinates.move1,
    CycleFlagCoordinates.next, hlast]

theorem cycleMap_holonomy {N : ℕ} (hN : 0 < N) (τ : Bool) :
    (cycleMap hN τ).degreeTwoCycleHolonomy (cycleRoot hN) = τ := by
  classical
  unfold FlagMap.degreeTwoCycleHolonomy
  simp only [cycleMap_vertex_card, cycleRoot, cycleMap_forward_return]
  cases τ <;> simp [CycleFlagCoordinates.toggle]

theorem cycleMap_edgeCount {N : ℕ} (hN : 0 < N) (τ : Bool) :
    (cycleMap hN τ).toMultigraph.edgeCount = N :=
  ((cycleMap hN τ).toMultigraph.edgeCount_eq_vertexCard_of_all_degree_two
    (cycleMap_degree_two hN τ)).trans (cycleMap_vertex_card hN τ)

theorem cycleMap_defect {N : ℕ} (hN : 0 < N) (τ : Bool) :
    (cycleMap hN τ).toMultigraph.defect = 0 := by
  unfold FiniteMultigraph.defect
  rw [cycleMap_edgeCount, cycleMap_vertex_card]
  omega

theorem cycleMap_face_card {N : ℕ} (hN : 0 < N) (τ : Bool) :
    Nat.card (cycleMap hN τ).Face = if τ then 1 else 2 := by
  simpa only [cycleMap_holonomy] using
    (cycleMap hN τ).degreeTwoCycleFace_card (cycleMap_degree_two hN τ)
      (cycleMap_connected hN τ) (cycleRoot hN)

noncomputable def cycleFaceEquivBool {N : ℕ} (hN : 0 < N) :
    (cycleMap hN false).Face ≃ Bool :=
  (cycleMap hN false).degreeTwoCycleFaceEquivBool (cycleMap_degree_two hN false)
    (cycleMap_connected hN false) (cycleRoot hN) (cycleMap_holonomy hN false)

noncomputable def cycleFaceEquivPUnit {N : ℕ} (hN : 0 < N) :
    (cycleMap hN true).Face ≃ PUnit.{1} :=
  (cycleMap hN true).degreeTwoCycleFaceEquivPUnit (cycleMap_degree_two hN true)
    (cycleMap_connected hN true) (cycleRoot hN) (cycleMap_holonomy hN true)

theorem cycleMap_flag_period {N : ℕ} (hN : 0 < N) (τ : Bool) :
    Function.minimalPeriod ((cycleMap hN τ).r1 * (cycleMap hN τ).r0) (cycleRoot hN) =
      if τ then 2 * N else N := by
  simpa only [cycleMap_holonomy, cycleMap_vertex_card] using
    (cycleMap hN τ).degreeTwoCycleFlagNext_period (cycleMap_degree_two hN τ)
      (cycleMap_connected hN τ) (cycleRoot hN)

def cycleEndpoint {N : ℕ} (δ : Bool) (x : CycleFlagCoordinates.Flag N) : Bool :=
  Bool.xor x.2.1 (x.2.2 && δ)

/-- The prescribed face direction is independent data.  An other-side
return requires the two strip sides to have equal endpoint roles. -/
def cycleOrientation {N : ℕ} (hN : 0 < N) (τ δ : Bool)
    (hcompat : τ = true → δ = false) : FaceOrientation (cycleMap hN τ) where
  endpoint := cycleEndpoint δ
  along := by
    intro x
    rw [cycleMap_r0]
    rcases x with ⟨i, b, c⟩
    cases τ <;> cases δ <;> cases b <;> cases c <;>
      simp_all [cycleEndpoint, CycleFlagCoordinates.move0, CycleFlagCoordinates.toggle]
  corner := by
    intro x
    rw [cycleMap_r1]
    rcases x with ⟨i, b, c⟩
    cases δ <;> cases b <;> cases c <;> rfl

@[simp] theorem cycleOrientation_endpoint {N : ℕ} (hN : 0 < N) (τ δ : Bool)
    (hcompat : τ = true → δ = false) (x : CycleFlagCoordinates.Flag N) :
    (cycleOrientation hN τ δ hcompat).endpoint x = Bool.xor x.2.1 (x.2.2 && δ) := rfl

def orientedCycleRoot {N : ℕ} (hN : 0 < N) (τ δ : Bool)
    (hcompat : τ = true → δ = false) : (cycleOrientation hN τ δ hcompat).StartFlag :=
  ⟨cycleRoot hN, by cases δ <;> rfl⟩

@[simp] theorem cycleOrientation_stripRoleDifference {N : ℕ} (hN : 0 < N) (τ δ : Bool)
    (hcompat : τ = true → δ = false) :
    (cycleOrientation hN τ δ hcompat).stripRoleDifference (cycleRoot hN) = δ := by
  cases δ <;> rfl

/-- Each vertex and strip-side bit picks exactly one prescribed side start. -/
def cycleStartFlagEquiv {N : ℕ} (hN : 0 < N) (τ δ : Bool)
    (hcompat : τ = true → δ = false) :
    (Fin N × Bool) ≃ (cycleOrientation hN τ δ hcompat).StartFlag where
  toFun x := ⟨(x.1, x.2 && δ, x.2), by cases x.2 <;> cases δ <;> rfl⟩
  invFun f := (f.val.1, f.val.2.2)
  left_inv _ := rfl
  right_inv f := by
    rcases f with ⟨⟨i, b, c⟩, hf⟩
    apply Subtype.ext
    have hb : b = (c && δ) := by
      change Bool.xor b (c && δ) = false at hf
      cases b <;> cases c <;> cases δ <;> simp_all
    subst b
    rfl

@[simp] theorem cycleStartFlagEquiv_val {N : ℕ} (hN : 0 < N) (τ δ : Bool)
    (hcompat : τ = true → δ = false) (x : Fin N × Bool) :
    (cycleStartFlagEquiv hN τ δ hcompat x).val = (x.1, x.2 && δ, x.2) := rfl

@[simp] theorem cycleStartFlagEquiv_vertex {N : ℕ} (hN : 0 < N) (τ δ : Bool)
    (hcompat : τ = true → δ = false) (x : Fin N × Bool) :
    cycleVertexEquiv hN τ (Quotient.mk (cycleMap hN τ).vertexSetoid
      (cycleStartFlagEquiv hN τ δ hcompat x).val) = x.1 := rfl

theorem cycleStartFlagEquiv_boundaryStep {N : ℕ} (hN : 0 < N) (τ δ : Bool)
    (hcompat : τ = true → δ = false) (x : Fin N × Bool) :
    (cycleOrientation hN τ δ hcompat).boundaryStep (cycleStartFlagEquiv hN τ δ hcompat x) =
      cycleStartFlagEquiv hN τ δ hcompat (CycleOrientationCoordinates.step hN δ τ x) := by
  apply Subtype.ext
  change (cycleMap hN τ).r1 ((cycleMap hN τ).r0 (x.1, x.2 && δ, x.2)) =
    ((CycleOrientationCoordinates.step hN δ τ x).1,
      (CycleOrientationCoordinates.step hN δ τ x).2 && δ,
      (CycleOrientationCoordinates.step hN δ τ x).2)
  rw [cycleMap_r0, cycleMap_r1]
  rcases x with ⟨i, c⟩
  cases τ <;> cases δ <;> cases c <;>
    simp_all [CycleOrientationCoordinates.step, CycleOrientationCoordinates.forward,
      CycleOrientationCoordinates.mixed, CycleFlagCoordinates.move0,
      CycleFlagCoordinates.move1, CycleFlagCoordinates.toggle]

theorem cycleStartFlagEquiv_boundaryStep_forward {N : ℕ} (hN : 0 < N) (τ : Bool)
    (hcompat : τ = true → false = false) (x : Fin N × Bool) :
    (cycleOrientation hN τ false hcompat).boundaryStep
        (cycleStartFlagEquiv hN τ false hcompat x) =
      cycleStartFlagEquiv hN τ false hcompat (CycleOrientationCoordinates.forward hN τ x) := by
  simpa only [CycleOrientationCoordinates.step, Bool.false_eq_true, ↓reduceIte] using
    cycleStartFlagEquiv_boundaryStep hN τ false hcompat x

/-- The transpose sign is evaluated on the literal oriented side start. -/
theorem cycleSideTranspose {N : ℕ} (hN : 0 < N) (τ δ : Bool)
    (hcompat : τ = true → δ = false) (q : Fin N → Bool) (x : Fin N × Bool) :
    ((cycleOrientation hN τ δ hcompat).signedPairing (cycleRawColoring hN τ q)).transpose
        ((cycleOrientation hN τ δ hcompat).sideStartEquiv.symm
          (cycleStartFlagEquiv hN τ δ hcompat x)) =
      if x.2 && δ then !(q (CycleFlagCoordinates.prev hN x.1)) else q x.1 := by
  change (cycleRawColoring hN τ q).raw
    ((cycleOrientation hN τ δ hcompat).sideStartEquiv
      ((cycleOrientation hN τ δ hcompat).sideStartEquiv.symm
        (cycleStartFlagEquiv hN τ δ hcompat x))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem cycleSideTranspose_forward {N : ℕ} (hN : 0 < N) (τ : Bool)
    (hcompat : τ = true → false = false) (q : Fin N → Bool) (x : Fin N × Bool) :
    ((cycleOrientation hN τ false hcompat).signedPairing (cycleRawColoring hN τ q)).transpose
        ((cycleOrientation hN τ false hcompat).sideStartEquiv.symm
          (cycleStartFlagEquiv hN τ false hcompat x)) = q x.1 := by
  rw [cycleSideTranspose]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- The standalone closure agrees move by move with the actual rooted
coordinate model of any connected degree-two ribbon. -/
noncomputable def actualModelFlagIso {α : Type} (M : FlagMap α) [Fintype α]
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) :
    FlagIso
      (cycleMap (M.degreeTwoCycle_vertexCard_pos root) (M.degreeTwoCycleHolonomy root))
      (M.degreeTwoCycleModel hdegree hconn root) where
  equiv := Equiv.refl _
  map0 x := (cycleMap_r0 (M.degreeTwoCycle_vertexCard_pos root)
      (M.degreeTwoCycleHolonomy root) x).trans (M.degreeTwoCycleModel_r0 hdegree hconn root x).symm
  map1 x := (cycleMap_r1 (M.degreeTwoCycle_vertexCard_pos root)
      (M.degreeTwoCycleHolonomy root) x).trans (M.degreeTwoCycleModel_r1 hdegree hconn root x).symm
  map2 x := (cycleMap_r2 (M.degreeTwoCycle_vertexCard_pos root)
      (M.degreeTwoCycleHolonomy root) x).trans (M.degreeTwoCycleModel_r2 hdegree hconn root x).symm

/-- Closing the actual rooted coordinates reconstructs the original flag
map, including every endpoint, corner, and strip move. -/
noncomputable def actualFlagIso {α : Type} (M : FlagMap α) [Fintype α]
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) :
    FlagIso
      (cycleMap (M.degreeTwoCycle_vertexCard_pos root) (M.degreeTwoCycleHolonomy root)) M :=
  (actualModelFlagIso M hdegree hconn root).trans (M.degreeTwoCycleModelIso hdegree hconn root)

@[simp] theorem actualFlagIso_equiv_apply {α : Type} (M : FlagMap α) [Fintype α]
    (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) (x : M.DegreeTwoCycleFlag) :
    (actualFlagIso M hdegree hconn root).equiv x =
      M.degreeTwoCycleFlagEquiv hdegree hconn root x := rfl

noncomputable def actualForwardRawRoles {α : Type} (M : FlagMap α) [Fintype α]
    (R : RawEndpointColoring M) (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) :
    Fin (Fintype.card M.toMultigraph.Vertex) → Bool :=
  fun i => R.raw ((actualFlagIso M hdegree hconn root).equiv (i, false, false))

theorem actualFlagIso_raw {α : Type} (M : FlagMap α) [Fintype α]
    (R : RawEndpointColoring M) (hdegree : ∀ v, M.toMultigraph.degree v = 2)
    (hconn : M.toMultigraph.Connected) (root : α) (x : M.DegreeTwoCycleFlag) :
    R.raw ((actualFlagIso M hdegree hconn root).equiv x) =
      (cycleRawColoring (M.degreeTwoCycle_vertexCard_pos root) (M.degreeTwoCycleHolonomy root)
        (actualForwardRawRoles M R hdegree hconn root)).raw x :=
  (rawColoring_agrees _ _ (actualFlagIso M hdegree hconn root) R x).symm

noncomputable def actualOrientation {α : Type} {M : FlagMap α} [Fintype α]
    (O : FaceOrientation M) (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : O.StartFlag) :
    FaceOrientation
      (cycleMap (M.degreeTwoCycle_vertexCard_pos root.val) (M.degreeTwoCycleHolonomy root.val)) :=
  cycleOrientation _ _ (O.stripRoleDifference root.val)
    (O.cycle_holonomy_forces_relativeRole_false hconn hdegree root)

theorem actualFlagIso_endpoint {α : Type} {M : FlagMap α} [Fintype α]
    (O : FaceOrientation M) (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : O.StartFlag)
    (x : M.DegreeTwoCycleFlag) :
    O.endpoint ((actualFlagIso M hdegree hconn root.val).equiv x) =
      (actualOrientation O hconn hdegree root).endpoint x := by
  rw [actualFlagIso_equiv_apply]
  simpa only [actualOrientation, cycleOrientation, cycleEndpoint] using
    O.cycleFlag_endpoint hconn hdegree root x

/-- The inverse preserves the prescribed start occurrences, and therefore
their actual oriented boundary permutation. -/
noncomputable def actualStartFlagEquiv {α : Type} {M : FlagMap α} [Fintype α]
    (O : FaceOrientation M) (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : O.StartFlag) :
    (actualOrientation O hconn hdegree root).StartFlag ≃ O.StartFlag :=
  (actualFlagIso M hdegree hconn root.val).equiv.subtypeEquiv (fun x => by
    rw [actualFlagIso_endpoint O hconn hdegree root])

theorem actualStartFlagEquiv_boundaryStep {α : Type} {M : FlagMap α} [Fintype α]
    (O : FaceOrientation M) (hconn : M.toMultigraph.Connected)
    (hdegree : ∀ v, M.toMultigraph.degree v = 2) (root : O.StartFlag)
    (f : (actualOrientation O hconn hdegree root).StartFlag) :
    actualStartFlagEquiv O hconn hdegree root
        ((actualOrientation O hconn hdegree root).boundaryStep f) =
      O.boundaryStep (actualStartFlagEquiv O hconn hdegree root f) := by
  apply Subtype.ext
  exact ((actualFlagIso M hdegree hconn root.val).map1 _).trans
    (congrArg M.r1 ((actualFlagIso M hdegree hconn root.val).map0 f.val))

end GinibreProducts.Ribbon.CycleClosure
