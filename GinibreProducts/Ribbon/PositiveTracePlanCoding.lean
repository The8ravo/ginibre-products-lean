import GinibreProducts.Ribbon.EdgeSubdivisionEndpointColors
import GinibreProducts.Decorations.LiteralOpenChainCoding
import GinibreProducts.Decorations.MixedGraphWeights
import Mathlib.Data.Sigma.Basic

/-!
# Exact independent coding of positive trace plans

Every edge word determines its two outward signs.  Coding its literal
direct or exterior branch then leaves exactly the finite mixed graph
decoration and, on each block edge, the actual ordered middle chain.
No finiteness of the space of positive plans is asserted or required.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.PositiveTracePlanCoding
noncomputable section
attribute [local instance] Classical.propDecidable

open ColorChain OpenChainBlocks Decorations LiteralOpenChainCoding

variable {Dart : Type}

/-- A positive unit word with its two retained endpoint colors. -/
abbrev PositivePath (K : ℕ) (x y : Fin (K + 1)) :=
  {w : (Σ L : {L : ℕ // 0 < L}, UnitWords K L.val) //
    w.2.val 0 = x ∧ w.2.val (Fin.last w.1.val) = y}

abbrev PathsData (P : VertexPresentation.Data Dart) (K : ℕ) :=
  Σ colors : P.RotationOrbit → Fin (K + 1),
    ∀ e : P.Pair, PositivePath K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)

/-- The full length and word, together rather than modulo equal colors. -/
def edgePath {P : VertexPresentation.Data Dart} {K : ℕ}
    (D : EdgeSubdivisionColors.Plan P K) (e : P.Pair) :
    Σ L : {L : ℕ // 0 < L}, UnitWords K L.val :=
  ⟨⟨D.length e, D.positive e⟩, D.word e⟩

def planPathsEquiv (P : VertexPresentation.Data Dart) (K : ℕ) :
    EdgeSubdivisionColors.Plan P K ≃ PathsData P K where
  toFun D := ⟨D.colors, fun e => ⟨edgePath D e, D.initial e, D.terminal e⟩⟩
  invFun W := EdgeSubdivisionColors.Plan.ofPaths W.1 (fun e => (W.2 e).val)
    (fun e => (W.2 e).property.1) (fun e => (W.2 e).property.2)
  left_inv D := by cases D; rfl
  right_inv W := by
    rcases W with ⟨colors, paths⟩
    apply Sigma.ext rfl
    apply heq_of_eq
    funext e
    apply Subtype.ext
    exact Sigma.eta (paths e).val

private def piSigmaEquiv (I : Type) (A : I → Type) (B : ∀ i, A i → Type) :
    (∀ i, Σ a : A i, B i a) ≃ Σ a : (∀ i, A i), ∀ i, B i (a i) where
  toFun f := ⟨fun i => (f i).1, fun i => (f i).2⟩
  invFun f i := ⟨f.1 i, f.2 i⟩
  left_inv f := funext fun i => Sigma.eta (f i)
  right_inv f := by cases f; rfl

private def firstSign {K : ℕ} {x y : Fin (K + 1)} (w : PositivePath K x y) : Bool :=
  decide (w.val.2.val.extend 1 < w.val.2.val.extend 0)

private def lastSign {K : ℕ} {x y : Fin (K + 1)} (w : PositivePath K x y) : Bool :=
  decide (w.val.2.val.extend (w.val.1.val - 1) < w.val.2.val.extend w.val.1.val)

private theorem endpointSpec_firstSign {K L : ℕ} {w : Word K L}
    {x y : Fin (K + 1)} {a b : Bool} (hs : EndpointSpec w x y a b) :
    decide (w.extend 1 < w.extend 0) = a := by
  have ha := hs.2.2.2.1
  cases a with
  | false =>
      simp only [Bool.false_eq_true, if_false] at ha
      have hn : ¬ w.extend 1 < w.extend 0 := by omega
      simp only [hn, decide_false]
  | true =>
      simp only [if_true] at ha
      have ht : w.extend 1 < w.extend 0 := by omega
      simp only [ht, decide_true]

private theorem endpointSpec_lastSign {K L : ℕ} {w : Word K L}
    {x y : Fin (K + 1)} {a b : Bool} (hs : EndpointSpec w x y a b) :
    decide (w.extend (L - 1) < w.extend L) = b := by
  have hb := hs.2.2.2.2
  cases b with
  | false =>
      simp only [Bool.false_eq_true, if_false] at hb
      have hn : ¬ w.extend (L - 1) < w.extend L := by omega
      simp only [hn, decide_false]
  | true =>
      simp only [if_true] at hb
      have ht : w.extend (L - 1) < w.extend L := by omega
      simp only [ht, decide_true]

private theorem pathEndpointSpec {K : ℕ} {x y : Fin (K + 1)}
    (w : PositivePath K x y) :
    EndpointSpec w.val.2.val x y (firstSign w) (lastSign w) := by
  refine ⟨w.val.1.property, w.property.1, w.property.2, ?_, ?_⟩
  · have hu := w.val.2.property 0 w.val.1.property
    simp only [Nat.zero_add] at hu
    unfold firstSign
    by_cases h : w.val.2.val.extend 1 < w.val.2.val.extend 0
    · simp only [h, decide_true, if_true]
      rcases hu with hu | hu <;> omega
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      rcases hu with hu | hu <;> omega
  · have hpos := w.val.1.property
    have hu := w.val.2.property (w.val.1.val - 1) (by omega)
    have he : w.val.1.val - 1 + 1 = w.val.1.val := by omega
    rw [he] at hu
    unfold lastSign
    by_cases h : w.val.2.val.extend (w.val.1.val - 1) < w.val.2.val.extend w.val.1.val
    · simp only [h, decide_true, if_true]
      rcases hu with hu | hu <;> omega
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      rcases hu with hu | hu <;> omega

private def pathSignedEquiv {K : ℕ} (x y : Fin (K + 1)) :
    PositivePath K x y ≃
      Σ signs : Bool × Bool, PositiveEndpointUnitWords K x y signs.1 signs.2 where
  toFun w := ⟨(firstSign w, lastSign w), ⟨w.val, pathEndpointSpec w⟩⟩
  invFun w := ⟨w.2.val, w.2.property.2.1, w.2.property.2.2.1⟩
  left_inv w := Subtype.ext rfl
  right_inv w := by
    apply Sigma.subtype_ext
    · apply Prod.ext
      · exact endpointSpec_firstSign w.2.property
      · exact endpointSpec_lastSign w.2.property
    · rfl

/-- A pair of outward signs at each edge is one sign at every actual dart. -/
def pairSignsToDarts (P : VertexPresentation.Data Dart) (signs : P.Pair → Bool × Bool)
    (d : Dart) : Bool :=
  let p := P.pairEndpointEquiv.symm d
  if p.2 then (signs p.1).2 else (signs p.1).1

@[simp] theorem pairSignsToDarts_endpoint (P : VertexPresentation.Data Dart)
    (signs : P.Pair → Bool × Bool) (e : P.Pair) (b : Bool) :
    pairSignsToDarts P signs (P.pairEndpoint e b) =
      if b then (signs e).2 else (signs e).1 := by
  have he := P.pairEndpointEquiv.symm_apply_apply (e, b)
  change P.pairEndpointEquiv.symm (P.pairEndpoint e b) = (e, b) at he
  unfold pairSignsToDarts
  rw [he]

def dartSignsEquiv (P : VertexPresentation.Data Dart) :
    (Dart → Bool) ≃ (P.Pair → Bool × Bool) where
  toFun sign e := (sign (P.pairEndpoint e false), sign (P.pairEndpoint e true))
  invFun := pairSignsToDarts P
  left_inv sign := by
    funext d
    obtain ⟨⟨e, b⟩, hd⟩ := P.pairEndpoint_surjective d
    change P.pairEndpoint e b = d at hd
    subst d
    rw [pairSignsToDarts_endpoint]
    cases b <;> rfl
  right_inv signs := by
    funext e
    apply Prod.ext <;>
      simp only [pairSignsToDarts_endpoint, Bool.false_eq_true, if_false, if_true]

abbrev SignedWordsData (P : VertexPresentation.Data Dart) (K : ℕ) :=
  Σ colors : P.RotationOrbit → Fin (K + 1), Σ sign : Dart → Bool,
    ∀ e : P.Pair, PositiveEndpointUnitWords K
      (mixedGraphEndpointColor P colors e false) (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true))

private def pathFamilySignedEquiv (P : VertexPresentation.Data Dart) (K : ℕ)
    (colors : P.RotationOrbit → Fin (K + 1)) :
    (∀ e : P.Pair, PositivePath K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)) ≃
      Σ sign : Dart → Bool, ∀ e : P.Pair, PositiveEndpointUnitWords K
        (mixedGraphEndpointColor P colors e false) (mixedGraphEndpointColor P colors e true)
        (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) :=
  (Equiv.piCongrRight (fun e => pathSignedEquiv
    (mixedGraphEndpointColor P colors e false) (mixedGraphEndpointColor P colors e true))).trans
      ((piSigmaEquiv P.Pair (fun _ => Bool × Bool) (fun e signs =>
        PositiveEndpointUnitWords K (mixedGraphEndpointColor P colors e false)
          (mixedGraphEndpointColor P colors e true) signs.1 signs.2)).trans
        (Equiv.sigmaCongr (dartSignsEquiv P).symm (fun signs =>
          Equiv.piCongrRight (fun e => by
            refine (Equiv.refl (Σ L : {L : ℕ // 0 < L}, UnitWords K L.val)).subtypeEquiv ?_
            intro w
            change EndpointSpec w.2.val _ _ (signs e).1 (signs e).2 ↔
              EndpointSpec w.2.val _ _
                (pairSignsToDarts P signs (P.pairEndpoint e false))
                (pairSignsToDarts P signs (P.pairEndpoint e true))
            simp only [pairSignsToDarts_endpoint, Bool.false_eq_true, if_false, if_true]))))

/-- Both outward signs are determined, including all complete words. -/
def planSignedWordsEquiv (P : VertexPresentation.Data Dart) (K : ℕ) :
    EdgeSubdivisionColors.Plan P K ≃ SignedWordsData P K :=
  (planPathsEquiv P K).trans (Equiv.sigmaCongrRight (pathFamilySignedEquiv P K))

@[simp] theorem planSignedWordsEquiv_colors (P : VertexPresentation.Data Dart) (K : ℕ)
    (D : EdgeSubdivisionColors.Plan P K) : (planSignedWordsEquiv P K D).1 = D.colors := rfl

@[simp] theorem planSignedWordsEquiv_edgePath (P : VertexPresentation.Data Dart) (K : ℕ)
    (D : EdgeSubdivisionColors.Plan P K) (e : P.Pair) :
    ((planSignedWordsEquiv P K D).2.2 e).val = edgePath D e := rfl

theorem planSignedWordsEquiv_sign (P : VertexPresentation.Data Dart) (K : ℕ)
    (D : EdgeSubdivisionColors.Plan P K) :
    (planSignedWordsEquiv P K D).2.1 = D.outwardSign := by
  funext d
  obtain ⟨⟨e, b⟩, hd⟩ := P.pairEndpoint_surjective d
  change P.pairEndpoint e b = d at hd
  subst d
  change pairSignsToDarts P (fun e =>
    (decide ((D.word e).val.extend 1 < (D.word e).val.extend 0),
      decide ((D.word e).val.extend (D.length e - 1) < (D.word e).val.extend (D.length e))))
      (P.pairEndpoint e b) = _
  rw [pairSignsToDarts_endpoint]
  cases b with
  | false =>
      change decide ((D.word e).val.extend 1 < (D.word e).val.extend 0) =
        D.outwardSign (P.pairEndpoint e false)
      symm
      unfold EdgeSubdivisionColors.Plan.outwardSign EdgeSubdivisionColors.Plan.dartHeight
      rw [D.endpointBit_pairEndpoint]
      simp only [Bool.false_eq_true, if_false]
      rw [P.pairOfDart_pairEndpoint]
      rfl
  | true =>
      change decide ((D.word e).val.extend (D.length e - 1) <
        (D.word e).val.extend (D.length e)) = D.outwardSign (P.pairEndpoint e true)
      symm
      unfold EdgeSubdivisionColors.Plan.outwardSign EdgeSubdivisionColors.Plan.dartHeight
      rw [D.endpointBit_pairEndpoint]
      simp only [if_true, EdgeSubdivisionColors.Plan.dartLength, Nat.sub_zero]
      rw [P.pairOfDart_pairEndpoint]
      rfl

abbrev EdgeCodesData (P : VertexPresentation.Data Dart) (K : ℕ) :=
  Σ colors : P.RotationOrbit → Fin (K + 1), Σ sign : Dart → Bool,
    ∀ e : P.Pair,
      DirectChainData K (mixedGraphEndpointColor P colors e false)
          (mixedGraphEndpointColor P colors e true)
          (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) ⊕
        ExteriorChainData K (mixedGraphEndpointColor P colors e false)
          (mixedGraphEndpointColor P colors e true)
          (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true))

def signedWordsEdgeCodesEquiv (P : VertexPresentation.Data Dart) (K : ℕ) :
    SignedWordsData P K ≃ EdgeCodesData P K :=
  Equiv.sigmaCongrRight (fun colors => Equiv.sigmaCongrRight (fun sign =>
    Equiv.piCongrRight (fun e => endpointWordsDataEquiv
      (mixedGraphEndpointColor P colors e false) (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)))))

def planEdgeCodesEquiv (P : VertexPresentation.Data Dart) (K : ℕ) :
    EdgeSubdivisionColors.Plan P K ≃ EdgeCodesData P K :=
  (planSignedWordsEquiv P K).trans (signedWordsEdgeCodesEquiv P K)

/-- A direct word has no missing middle choice.  A block edge retains
the genuine ordered chain between its two selected terminal lower colors. -/
def MiddleChoice {K : ℕ} (x y : Fin (K + 1)) (a b : Bool) :
    (mode : Bool) → MixedEdgeData K x y a b mode → Type
  | true, _ => PUnit
  | false, ends => LiteralMiddleChain K
      (endChainTerminalFin (Nat.le_of_lt_succ x.isLt) ends.1.val)
      (endChainTerminalFin (Nat.le_of_lt_succ y.isLt) ends.2.val)

def edgeModeEquiv {K : ℕ} (x y : Fin (K + 1)) (a b : Bool) :
    (DirectChainData K x y a b ⊕ ExteriorChainData K x y a b) ≃
      Σ mode : Bool, Σ data : MixedEdgeData K x y a b mode, MiddleChoice x y a b mode data where
  toFun
    | .inl direct => ⟨true, direct, PUnit.unit⟩
    | .inr exterior => ⟨false, (exterior.1, exterior.2.1), exterior.2.2⟩
  invFun
    | ⟨true, direct, _⟩ => .inl direct
    | ⟨false, ends, middle⟩ => .inr ⟨ends.1, ends.2, middle⟩
  left_inv code := by
    rcases code with direct | ⟨left, right, middle⟩ <;> rfl
  right_inv code := by
    rcases code with ⟨mode, data, middle⟩
    cases mode with
    | false => rfl
    | true => cases middle; rfl

abbrev MiddleChoices (P : VertexPresentation.Data Dart) (K : ℕ) (mode : P.Pair → Bool)
    (δ : MixedGraphDecoration P K mode) :=
  ∀ e : P.Pair, MiddleChoice
    (mixedGraphEndpointColor P δ.1 e false) (mixedGraphEndpointColor P δ.1 e true)
    (δ.2.1 (P.pairEndpoint e false)) (δ.2.1 (P.pairEndpoint e true)) (mode e) (δ.2.2 e)

abbrev CodedData (P : VertexPresentation.Data Dart) (K : ℕ) :=
  Σ mode : P.Pair → Bool, Σ δ : MixedGraphDecoration P K mode, MiddleChoices P K mode δ

private def edgeFamilyModeEquiv (P : VertexPresentation.Data Dart) (K : ℕ)
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) :
    (∀ e : P.Pair,
      DirectChainData K (mixedGraphEndpointColor P colors e false)
          (mixedGraphEndpointColor P colors e true)
          (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) ⊕
        ExteriorChainData K (mixedGraphEndpointColor P colors e false)
          (mixedGraphEndpointColor P colors e true)
          (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true))) ≃
      Σ mode : P.Pair → Bool, Σ data : MixedGraphEdgeData P K mode colors sign,
        ∀ e : P.Pair, MiddleChoice
          (mixedGraphEndpointColor P colors e false) (mixedGraphEndpointColor P colors e true)
          (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) (mode e) (data e) :=
  (Equiv.piCongrRight (fun e => edgeModeEquiv
    (mixedGraphEndpointColor P colors e false) (mixedGraphEndpointColor P colors e true)
    (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)))).trans
      ((piSigmaEquiv P.Pair (fun _ => Bool) (fun e mode =>
        Σ data : MixedEdgeData K (mixedGraphEndpointColor P colors e false)
          (mixedGraphEndpointColor P colors e true)
          (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) mode,
            MiddleChoice (mixedGraphEndpointColor P colors e false)
              (mixedGraphEndpointColor P colors e true)
              (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) mode data)).trans
        (Equiv.sigmaCongrRight (fun mode => piSigmaEquiv P.Pair
          (fun e => MixedEdgeData K (mixedGraphEndpointColor P colors e false)
            (mixedGraphEndpointColor P colors e true)
            (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) (mode e))
          (fun e data => MiddleChoice (mixedGraphEndpointColor P colors e false)
            (mixedGraphEndpointColor P colors e true)
            (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)) (mode e) data))))

def edgeCodesDecorationEquiv (P : VertexPresentation.Data Dart) (K : ℕ) :
    EdgeCodesData P K ≃ CodedData P K :=
  (Equiv.sigmaCongrRight (fun colors => Equiv.sigmaCongrRight
    (edgeFamilyModeEquiv P K colors))).trans {
      toFun := fun d => ⟨d.2.2.1, ⟨d.1, d.2.1, d.2.2.2.1⟩, d.2.2.2.2⟩
      invFun := fun d => ⟨d.2.1.1, d.2.1.2.1, d.1, d.2.1.2.2, d.2.2⟩
      left_inv := by rintro ⟨colors, sign, mode, data, middle⟩; rfl
      right_inv := by rintro ⟨mode, ⟨colors, sign, data⟩, middle⟩; rfl }

/-- The finite outer indices are exactly the literal graph decorations;
only the genuine arbitrarily long middle chains remain in the fibre. -/
def planCodingEquiv (P : VertexPresentation.Data Dart) (K : ℕ) :
    EdgeSubdivisionColors.Plan P K ≃ CodedData P K :=
  (planEdgeCodesEquiv P K).trans (edgeCodesDecorationEquiv P K)

@[simp] theorem planCodingEquiv_colors (P : VertexPresentation.Data Dart) (K : ℕ)
    (D : EdgeSubdivisionColors.Plan P K) :
    (planCodingEquiv P K D).2.1.1 = D.colors := rfl

theorem planCodingEquiv_sign (P : VertexPresentation.Data Dart) (K : ℕ)
    (D : EdgeSubdivisionColors.Plan P K) :
    (planCodingEquiv P K D).2.1.2.1 = D.outwardSign :=
  planSignedWordsEquiv_sign P K D

/-- The direct word or the two actual end records with their middle. -/
def codedEdge {P : VertexPresentation.Data Dart} {K : ℕ} (d : CodedData P K) (e : P.Pair) :
    DirectChainData K (mixedGraphEndpointColor P d.2.1.1 e false)
        (mixedGraphEndpointColor P d.2.1.1 e true)
        (d.2.1.2.1 (P.pairEndpoint e false)) (d.2.1.2.1 (P.pairEndpoint e true)) ⊕
      ExteriorChainData K (mixedGraphEndpointColor P d.2.1.1 e false)
        (mixedGraphEndpointColor P d.2.1.1 e true)
        (d.2.1.2.1 (P.pairEndpoint e false)) (d.2.1.2.1 (P.pairEndpoint e true)) :=
  (edgeModeEquiv _ _ _ _).symm ⟨d.1 e, d.2.1.2.2 e, d.2.2 e⟩

/-- The entire decoded positive edge path, including its length. -/
def codedEdgePath {P : VertexPresentation.Data Dart} {K : ℕ}
    (d : CodedData P K) (e : P.Pair) :
    Σ L : {L : ℕ // 0 < L}, UnitWords K L.val :=
  ((endpointWordsDataEquiv _ _ _ _).symm (codedEdge d e)).val

theorem planCodingEquiv_codedEdge (P : VertexPresentation.Data Dart) (K : ℕ)
    (D : EdgeSubdivisionColors.Plan P K) (e : P.Pair) :
    codedEdge (planCodingEquiv P K D) e = (planEdgeCodesEquiv P K D).2.2 e :=
  (edgeModeEquiv _ _ _ _).symm_apply_apply ((planEdgeCodesEquiv P K D).2.2 e)

theorem planCodingEquiv_codedEdgePath (P : VertexPresentation.Data Dart) (K : ℕ)
    (D : EdgeSubdivisionColors.Plan P K) (e : P.Pair) :
    codedEdgePath (planCodingEquiv P K D) e = edgePath D e := by
  unfold codedEdgePath
  rw [planCodingEquiv_codedEdge]
  exact congrArg Subtype.val ((endpointWordsDataEquiv _ _ _ _).symm_apply_apply
    ((planSignedWordsEquiv P K D).2.2 e))

/-- Decoding retains the entire plan, not only endpoint values or counts. -/
@[simp] theorem planCodingEquiv_decode_encode (P : VertexPresentation.Data Dart) (K : ℕ)
    (D : EdgeSubdivisionColors.Plan P K) :
    (planCodingEquiv P K).symm (planCodingEquiv P K D) = D :=
  (planCodingEquiv P K).symm_apply_apply D

/-- Re-encoding retains both actual end records and every middle choice. -/
@[simp] theorem planCodingEquiv_encode_decode (P : VertexPresentation.Data Dart) (K : ℕ)
    (d : CodedData P K) :
    planCodingEquiv P K ((planCodingEquiv P K).symm d) = d :=
  (planCodingEquiv P K).apply_symm_apply d

theorem planCodingEquiv_decode_encode_edgePath (P : VertexPresentation.Data Dart) (K : ℕ)
    (D : EdgeSubdivisionColors.Plan P K) (e : P.Pair) :
    edgePath ((planCodingEquiv P K).symm (planCodingEquiv P K D)) e = edgePath D e :=
  congrArg (fun W => edgePath W e) (planCodingEquiv_decode_encode P K D)

theorem planCodingEquiv_decode_edgePath (P : VertexPresentation.Data Dart) (K : ℕ)
    (d : CodedData P K) (e : P.Pair) :
    edgePath ((planCodingEquiv P K).symm d) e = codedEdgePath d e := by
  have he := planCodingEquiv_codedEdgePath P K ((planCodingEquiv P K).symm d) e
  rw [(planCodingEquiv P K).apply_symm_apply] at he
  exact he.symm

theorem planCodingEquiv_decode_colors (P : VertexPresentation.Data Dart) (K : ℕ)
    (d : CodedData P K) :
    ((planCodingEquiv P K).symm d).colors = d.2.1.1 := by
  have he := congrArg (fun c : CodedData P K => c.2.1.1)
    ((planCodingEquiv P K).apply_symm_apply d)
  exact (planCodingEquiv_colors P K ((planCodingEquiv P K).symm d)).symm.trans he

theorem planCodingEquiv_decode_sign (P : VertexPresentation.Data Dart) (K : ℕ)
    (d : CodedData P K) :
    ((planCodingEquiv P K).symm d).outwardSign = d.2.1.2.1 := by
  have he := congrArg (fun c : CodedData P K => c.2.1.2.1)
    ((planCodingEquiv P K).apply_symm_apply d)
  exact (planCodingEquiv_sign P K ((planCodingEquiv P K).symm d)).symm.trans he

end
end GinibreProducts.Ribbon.PositiveTracePlanCoding
