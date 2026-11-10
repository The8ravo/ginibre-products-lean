import GinibreProducts.Ribbon.EdgeSubdivisionEndpointColors
import GinibreProducts.Series.EdgePathWord

/-! # Endpoint assignments for a retained diagram

An assignment records one color per vertex and one outward state per actual
half-edge. The two incidences of a loop have independent outward states.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.EdgeSubdivisionColors

open ColorChain OpenChainBlocks

noncomputable section

/-- A nonempty unit color word, including its two endpoints. -/
abbrev PositiveEdgeWord (K : ℕ) :=
  Σ L : {L : ℕ // 0 < L}, UnitWords K L.val

namespace PositiveEdgeWord

variable {K : ℕ} (w : PositiveEdgeWord K)

def firstState : EdgeState K :=
  unitWordEdgeState w.2 ⟨0, w.1.property⟩

def lastState : EdgeState K :=
  reverseEdgeState (unitWordEdgeState w.2 ⟨w.1.val - 1, by have := w.1.property; omega⟩)

@[simp] theorem firstState_sourceColor : w.firstState.sourceColor = w.2.val 0 := by
  exact unitWordEdgeState_sourceColor w.2 ⟨0, w.1.property⟩

@[simp] theorem lastState_sourceColor :
    w.lastState.sourceColor = w.2.val (Fin.last w.1.val) := by
  rw [lastState, EdgeState.sourceColor_reverse, unitWordEdgeState_targetColor]
  apply congrArg w.2.val
  apply Fin.ext
  change w.1.val - 1 + 1 = w.1.val
  have := w.1.property
  omega

theorem firstState_targetColor_val :
    w.firstState.targetColor.val = w.2.val.extend 1 := by
  rw [firstState, unitWordEdgeState_targetColor]
  exact (w.2.val.extend_fin (⟨0, w.1.property⟩ : Fin w.1.val).succ).symm

theorem lastState_targetColor_val :
    w.lastState.targetColor.val = w.2.val.extend (w.1.val - 1) := by
  rw [lastState, EdgeState.targetColor_reverse, unitWordEdgeState_sourceColor]
  exact (w.2.val.extend_fin
    (⟨w.1.val - 1, by have := w.1.property; omega⟩ : Fin w.1.val).castSucc).symm

end PositiveEdgeWord

/-- The unit color words with the two specified outward states. -/
abbrev EndpointPath (K : ℕ) (s t : EdgeState K) :=
  {w : PositiveEdgeWord K // w.firstState = s ∧ w.lastState = t}

/-- A bounded path has fewer than B internal transitions. -/
abbrev BoundedEndpointPath (K B : ℕ) (s t : EdgeState K) :=
  {w : EndpointPath K s t // w.val.1.val - 1 < B}

private theorem reverse_reverse {K : ℕ} (t : EdgeState K) :
    reverseEdgeState (reverseEdgeState t) = t := by
  rcases t with ⟨i, b⟩
  cases b <;> rfl

private def boundedEndpointPathWords (K B : ℕ) (s t : EdgeState K) :
    BoundedEndpointPath K B s t ≃
      Σ m : Fin B, EdgePathWords K m.val s (reverseEdgeState t) where
  toFun := by
    rintro ⟨⟨⟨⟨L, hL⟩, w⟩, hw⟩, hB⟩
    cases L with
    | zero => omega
    | succ m =>
        refine ⟨⟨m, hB⟩, ⟨w, hw.1, ?_⟩⟩
        have hl : reverseEdgeState (unitWordEdgeState w (Fin.last m)) = t := hw.2
        exact (reverse_reverse _).symm.trans (congrArg reverseEdgeState hl)
  invFun W := ⟨⟨⟨⟨W.1.val + 1, Nat.succ_pos _⟩, W.2.val⟩, W.2.property.1, by
    change reverseEdgeState (unitWordEdgeState W.2.val (Fin.last W.1.val)) = t
    rw [W.2.property.2, reverse_reverse]⟩, W.1.isLt⟩
  left_inv := by
    rintro ⟨⟨⟨⟨L, hL⟩, w⟩, hw⟩, hB⟩
    cases L with
    | zero => omega
    | succ m => rfl
  right_inv := by rintro ⟨⟨m, hm⟩, ⟨w, hf, hl⟩⟩; rfl

/-- The summation bound agrees with the matrix power indexing. -/
def boundedEndpointPathEquiv (K B : ℕ) (s t : EdgeState K) :
    BoundedEndpointPath K B s t ≃
      Σ m : Fin B, EdgePath K m.val s (reverseEdgeState t) :=
  (boundedEndpointPathWords K B s t).trans
    (Equiv.sigmaCongrRight fun _ => (edgePathWordEquiv s (reverseEdgeState t)).symm)

instance {K B : ℕ} {s t : EdgeState K} : Fintype (BoundedEndpointPath K B s t) :=
  Fintype.ofEquiv _ (boundedEndpointPathEquiv K B s t).symm

@[simp] theorem boundedEndpointPathEquiv_symm_word (K B : ℕ) (s t : EdgeState K)
    (p : Σ m : Fin B, EdgePath K m.val s (reverseEdgeState t)) :
    ((boundedEndpointPathEquiv K B s t).symm p).val.val =
      (⟨⟨p.1.val + 1, Nat.succ_pos _⟩, p.2.word⟩ : PositiveEdgeWord K) := by
  rcases p with ⟨m, p⟩
  rfl

/-- A sufficiently large common bound gives the full kernel coefficient. -/
theorem sum_boundedEndpointPath_eq_edgeKernel {R : Type*} [CommRing R]
    (K B x y : ℕ) (s t : EdgeState K) (hB : (K + K) * (x + 1) ≤ B) :
    (∑ w : BoundedEndpointPath K B s t,
      bivariateCoeff x y (edgePathWeight (R := R) ((boundedEndpointPathEquiv K B s t) w).2)) =
      bivariateCoeff x y (edgeKernel K s t) := by
  rw [bivariateCoeff_edgeKernel_eq_sum_paths_of_le K x y B s t hB,
    ← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_equiv (boundedEndpointPathEquiv K B s t) _ _ (fun _ => rfl)).trans
    (Fintype.sum_sigma' (ι := Fin B) (α := fun m => EdgePath K m.val s (reverseEdgeState t))
      (fun _ p => bivariateCoeff x y (edgePathWeight (R := R) p)))

variable {Dart : Type} {P : VertexPresentation.Data Dart} {K : ℕ}

structure EndpointAssignment (P : VertexPresentation.Data Dart) (K : ℕ) where
  colors : P.RotationOrbit → Fin (K + 1)
  state : Dart → EdgeState K
  source_eq : ∀ d, (state d).sourceColor = colors (P.dartVertex d)

namespace EndpointAssignment

@[ext] theorem ext {A B : EndpointAssignment P K}
    (hc : A.colors = B.colors) (hs : A.state = B.state) : A = B := by
  cases A
  cases B
  cases hc
  cases hs
  rfl

instance [Finite Dart] [Finite P.RotationOrbit] : Finite (EndpointAssignment P K) :=
  Finite.of_injective (fun A : EndpointAssignment P K => (A.colors, A.state))
    (fun _ _ h => ext (congrArg Prod.fst h) (congrArg Prod.snd h))

instance [Finite Dart] [Finite P.RotationOrbit] : Fintype (EndpointAssignment P K) :=
  Fintype.ofFinite _

abbrev Paths (A : EndpointAssignment P K) :=
  (e : P.Pair) → EndpointPath K
    (A.state (P.pairEndpoint e false)) (A.state (P.pairEndpoint e true))

abbrev BoundedPaths (A : EndpointAssignment P K) (B : ℕ) :=
  (e : P.Pair) → BoundedEndpointPath K B
    (A.state (P.pairEndpoint e false)) (A.state (P.pairEndpoint e true))

end EndpointAssignment

namespace Plan

def edgeWord (D : Plan P K) (e : P.Pair) : PositiveEdgeWord K :=
  ⟨⟨D.length e, D.positive e⟩, D.word e⟩

/-- The state at the specified actual half-edge, pointing toward the chain. -/
def outwardState (D : Plan P K) (d : Dart) : EdgeState K :=
  let (e, b) := P.pairEndpointEquiv.symm d
  if b then (D.edgeWord e).lastState else (D.edgeWord e).firstState

private theorem outwardState_pairEndpoint (D : Plan P K) (e : P.Pair) (b : Bool) :
    D.outwardState (P.pairEndpoint e b) =
      if b then (D.edgeWord e).lastState else (D.edgeWord e).firstState := by
  simp only [outwardState, ← P.pairEndpointEquiv_apply, Equiv.symm_apply_apply]

@[simp] theorem outwardState_pairEndpoint_false (D : Plan P K) (e : P.Pair) :
    D.outwardState (P.pairEndpoint e false) = (D.edgeWord e).firstState :=
  outwardState_pairEndpoint D e false

@[simp] theorem outwardState_pairEndpoint_true (D : Plan P K) (e : P.Pair) :
    D.outwardState (P.pairEndpoint e true) = (D.edgeWord e).lastState :=
  outwardState_pairEndpoint D e true

@[simp] theorem outwardState_sourceColor (D : Plan P K) (d : Dart) :
    (D.outwardState d).sourceColor = D.colors (P.dartVertex d) := by
  obtain ⟨⟨e, b⟩, rfl⟩ := P.pairEndpoint_surjective d
  cases b
  · simpa only [outwardState_pairEndpoint_false, PositiveEdgeWord.firstState_sourceColor, edgeWord]
      using D.initial e
  · simpa only [outwardState_pairEndpoint_true, PositiveEdgeWord.lastState_sourceColor, edgeWord]
      using D.terminal e

theorem outwardState_targetColor_val (D : Plan P K) (d : Dart) :
    (D.outwardState d).targetColor.val = D.dartHeight d 1 := by
  obtain ⟨⟨e, b⟩, rfl⟩ := P.pairEndpoint_surjective d
  cases b <;>
    simp only [outwardState_pairEndpoint_false, outwardState_pairEndpoint_true,
      PositiveEdgeWord.firstState_targetColor_val, PositiveEdgeWord.lastState_targetColor_val,
      dartHeight, D.endpointBit_pairEndpoint, Bool.false_eq_true, if_false, if_true,
      dartLength, P.pairOfDart_pairEndpoint, baseHeight, edgeWord] <;>
    rw [P.pairOfDart_pairEndpoint]

theorem outwardSign_eq_not_state (D : Plan P K) (d : Dart) :
    D.outwardSign d = !(D.outwardState d).2 := by
  rw [outwardSign, ← outwardState_targetColor_val, dartHeight_zero, ← outwardState_sourceColor]
  rcases D.outwardState d with ⟨i, b⟩
  cases b
  · change decide (i.val < i.val + 1) = true
    simp
  · change decide (i.val + 1 < i.val) = false
    simp

def endpointAssignment (D : Plan P K) : EndpointAssignment P K where
  colors := D.colors
  state := D.outwardState
  source_eq := D.outwardState_sourceColor

def endpointPaths (D : Plan P K) : D.endpointAssignment.Paths :=
  fun e => ⟨D.edgeWord e, by
    exact ⟨(D.outwardState_pairEndpoint_false e).symm,
      (D.outwardState_pairEndpoint_true e).symm⟩⟩

def ofEndpointPaths (A : EndpointAssignment P K) (W : A.Paths) : Plan P K :=
  ofPaths A.colors (fun e => (W e).val)
    (fun e => ((W e).val.firstState_sourceColor).symm.trans
      ((congrArg EdgeState.sourceColor (W e).property.1).trans (A.source_eq _)))
    (fun e => ((W e).val.lastState_sourceColor).symm.trans
      ((congrArg EdgeState.sourceColor (W e).property.2).trans (A.source_eq _)))

@[simp] theorem ofEndpointPaths_edgeWord (A : EndpointAssignment P K) (W : A.Paths)
    (e : P.Pair) : (ofEndpointPaths A W).edgeWord e = (W e).val := by
  exact Sigma.eta (W e).val

@[simp] theorem ofEndpointPaths_baseHeight (A : EndpointAssignment P K) (W : A.Paths)
    (e : P.Pair) (i : ℕ) :
    (ofEndpointPaths A W).baseHeight e i = (W e).val.2.val.extend i := rfl

@[simp] theorem ofEndpointPaths_endpointAssignment (A : EndpointAssignment P K)
    (W : A.Paths) : (ofEndpointPaths A W).endpointAssignment = A := by
  apply EndpointAssignment.ext
  · rfl
  funext d
  obtain ⟨⟨e, b⟩, rfl⟩ := P.pairEndpoint_surjective d
  change (ofEndpointPaths A W).outwardState (P.pairEndpoint e b) = _
  cases b
  · simpa only [outwardState_pairEndpoint_false, ofEndpointPaths_edgeWord] using
      (W e).property.1
  · simpa only [outwardState_pairEndpoint_true, ofEndpointPaths_edgeWord] using
      (W e).property.2

/-- Plan decomposition into a finite endpoint assignment and independent edges. -/
def equivEndpointAssignments :
    Plan P K ≃ Σ A : EndpointAssignment P K, A.Paths where
  toFun D := ⟨D.endpointAssignment, D.endpointPaths⟩
  invFun AW := ofEndpointPaths AW.1 AW.2
  left_inv D := by cases D; rfl
  right_inv := by
    rintro ⟨A, W⟩
    apply Sigma.ext (ofEndpointPaths_endpointAssignment A W)
    have h : ∀ {B C : EndpointAssignment P K}, B = C →
        (U : B.Paths) → (V : C.Paths) → (∀ e, (U e).val = (V e).val) → HEq U V := by
      rintro B C rfl U V huv
      exact heq_of_eq (funext fun e => Subtype.ext (huv e))
    apply h (ofEndpointPaths_endpointAssignment A W)
    intro e
    exact ofEndpointPaths_edgeWord A W e

abbrev BoundedPlan (P : VertexPresentation.Data Dart) (K B : ℕ) :=
  {D : Plan P K // ∀ e, D.length e - 1 < B}

def equivEndpointAssignmentsBounded (B : ℕ) :
    BoundedPlan P K B ≃
      Σ A : EndpointAssignment P K, A.BoundedPaths B :=
  ((equivEndpointAssignments (P := P) (K := K)).subtypeEquiv
      (p := fun D => ∀ e, D.length e - 1 < B)
      (q := fun AW => ∀ e, (AW.2 e).val.1.val - 1 < B)
      (fun _ => Iff.rfl)).trans
    { toFun := fun AW => ⟨AW.val.1, fun e => ⟨AW.val.2 e, AW.property e⟩⟩
      invFun := fun AW => ⟨⟨AW.1, fun e => (AW.2 e).val⟩, fun e => (AW.2 e).property⟩
      left_inv := by rintro ⟨⟨A, W⟩, h⟩; rfl
      right_inv := by rintro ⟨A, W⟩; rfl }

instance {B : ℕ} [Finite Dart] [Finite P.RotationOrbit] [Finite P.Pair] :
    Finite (BoundedPlan P K B) :=
  Finite.of_equiv _ (equivEndpointAssignmentsBounded (P := P) (K := K) B).symm

instance {B : ℕ} [Finite Dart] [Finite P.RotationOrbit] [Finite P.Pair] :
    Fintype (BoundedPlan P K B) :=
  Fintype.ofFinite _

/-- A finite family of realized plans fits in one transition bound. -/
theorem exists_transition_bound {S : Type*} [Finite S] [Finite P.Pair]
    (D : S → Plan P K) : ∃ B, ∀ s e, (D s).length e - 1 < B := by
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype P.Pair := Fintype.ofFinite P.Pair
  let f : S × P.Pair → ℕ := fun p => (D p.1).length p.2 - 1
  refine ⟨(Finset.univ.sup f) + 1, fun s e => ?_⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_univ (s, e)))

end Plan

end
end GinibreProducts.Ribbon.EdgeSubdivisionColors
