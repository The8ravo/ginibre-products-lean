import GinibreProducts.Ribbon.EdgeSubdivisionVertices
import GinibreProducts.Ribbon.EdgeSubdivisionOrder
import GinibreProducts.Ribbon.RibbonColoredContours
import GinibreProducts.Ribbon.ValleyFree
import GinibreProducts.Decorations.PairEndpoints
import GinibreProducts.Decorations.VertexCorners

/-!
# Independent edge words color the literal subdivision

There is one positive unit word per actual paired edge, with the prescribed
vertex colors at its endpoints. Side words, their reversal, and every
inserted transpose sign are derived from those words. The auxiliary raw
coloring of the core is used only to present its strip holonomy.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.FaceOrientation

/-- The strip holonomy is the orientation role after crossing the strip. -/
theorem startPairing_edgeHolonomy {α : Type*} {M : FlagMap α} (O : FaceOrientation M)
    (S : RawEndpointColoring M) (a : O.StartFlag) :
    (O.startPairing S).edgeHolonomy a = O.endpoint (M.r2 a.val) := by
  unfold SignedPairing.edgeHolonomy
  rw [O.startPairing_transpose S, O.startPairing_transpose S,
    O.startPairing_partner_val S]
  cases he : O.endpoint (M.r2 a.val) with
  | false =>
      rw [InvolutionPairColoring.start_of_false _ _ he, S.strip]
      cases S.raw a.val <;> rfl
  | true =>
      rw [InvolutionPairColoring.start_of_true _ _ he, S.along, S.strip]
      cases S.raw a.val <;> rfl

end GinibreProducts.Ribbon.FaceOrientation

namespace GinibreProducts.Ribbon.EdgeSubdivisionColors
noncomputable section

open ColorChain SignedPairing

structure Plan {Dart : Type} (P : VertexPresentation.Data Dart) (K : ℕ) where
  colors : P.RotationOrbit → Fin (K + 1)
  length : P.Pair → ℕ
  positive : ∀ e, 0 < length e
  word : ∀ e, OpenChainBlocks.UnitWords K (length e)
  initial : ∀ e, (word e).val 0 = colors (P.dartVertex (P.pairEndpoint e false))
  terminal : ∀ e, (word e).val (Fin.last (length e)) =
    colors (P.dartVertex (P.pairEndpoint e true))

namespace Plan

variable {Dart : Type} {P : VertexPresentation.Data Dart} {K : ℕ}

def ofPaths (colors : P.RotationOrbit → Fin (K + 1))
    (paths : ∀ _e : P.Pair, Σ L : {L : ℕ // 0 < L}, OpenChainBlocks.UnitWords K L.val)
    (initial : ∀ e, (paths e).2.val 0 = colors (P.dartVertex (P.pairEndpoint e false)))
    (terminal : ∀ e, (paths e).2.val (Fin.last (paths e).1.val) =
      colors (P.dartVertex (P.pairEndpoint e true))) : Plan P K where
  colors := colors
  length e := (paths e).1.val
  positive e := (paths e).1.property
  word e := (paths e).2
  initial := initial
  terminal := terminal

variable (D : Plan P K)

def endpointBit (_D : Plan P K) (d : Dart) : Bool := (P.pairEndpointEquiv.symm d).2

theorem endpointBit_pairEndpoint (e : P.Pair) (b : Bool) :
    D.endpointBit (P.pairEndpoint e b) = b := by
  exact congrArg Prod.snd (P.pairEndpointEquiv.symm_apply_apply (e, b))

theorem dart_eq_pairEndpoint (d : Dart) :
    P.pairEndpoint (P.pairOfDart d) (D.endpointBit d) = d := by
  have h := P.pairEndpointEquiv.apply_symm_apply d
  simpa only [P.pairEndpointEquiv_symm_fst, endpointBit,
    P.pairEndpointEquiv_apply] using h

theorem endpointBit_partner (d : Dart) : D.endpointBit (P.partner d) = !(D.endpointBit d) := by
  have h := congrArg P.partner (D.dart_eq_pairEndpoint d)
  rw [P.partner_pairEndpoint] at h
  rw [← h, D.endpointBit_pairEndpoint]

def dartLength (d : Dart) : ℕ := D.length (P.pairOfDart d)

@[simp] theorem dartLength_partner (d : Dart) : D.dartLength (P.partner d) = D.dartLength d := by
  simp only [dartLength, P.pairOfDart_partner]

def baseHeight (e : P.Pair) (i : ℕ) : ℕ := (D.word e).val.extend i

def dartHeight (d : Dart) (i : ℕ) : ℕ :=
  D.baseHeight (P.pairOfDart d)
    (if D.endpointBit d then D.dartLength d - i else i)

theorem dartHeight_le (d : Dart) (i : ℕ) (hi : i ≤ D.dartLength d) :
    D.dartHeight d i ≤ K := by
  unfold dartHeight baseHeight
  apply (D.word (P.pairOfDart d)).val.extend_bounded
  change (if D.endpointBit d then D.dartLength d - i else i) ≤ D.dartLength d
  split_ifs <;> omega

theorem dartHeight_partner (d : Dart) (i : ℕ) (hi : i ≤ D.dartLength d) :
    D.dartHeight (P.partner d) i = D.dartHeight d (D.dartLength d - i) := by
  simp only [dartHeight, P.pairOfDart_partner, D.endpointBit_partner, D.dartLength_partner]
  cases hb : D.endpointBit d <;> simp only [Bool.not_false, Bool.not_true,
    Bool.false_eq_true, if_false, if_true]
  congr 1
  omega

theorem dartHeight_zero (d : Dart) :
    D.dartHeight d 0 = (D.colors (P.dartVertex d)).val := by
  have hd := D.dart_eq_pairEndpoint d
  cases hb : D.endpointBit d with
  | false =>
      simp only [hb] at hd
      simpa only [dartHeight, baseHeight, hb, Bool.false_eq_true, if_false,
        Word.extend_zero, D.initial] using
        congrArg (fun d => (D.colors (P.dartVertex d)).val) hd
  | true =>
      simp only [hb] at hd
      simpa only [dartHeight, baseHeight, hb, if_true, Nat.sub_zero, dartLength,
        Word.extend_last, D.terminal] using
        congrArg (fun d => (D.colors (P.dartVertex d)).val) hd

theorem dartHeight_last (d : Dart) :
    D.dartHeight d (D.dartLength d) = (D.colors (P.dartVertex (P.partner d))).val := by
  have h := D.dartHeight_partner d 0 (Nat.zero_le _)
  rw [Nat.sub_zero, D.dartHeight_zero] at h
  exact h.symm

theorem dartHeight_unit (d : Dart) (i : ℕ) (hi : i < D.dartLength d) :
    D.dartHeight d (i + 1) = D.dartHeight d i + 1 ∨
      D.dartHeight d i = D.dartHeight d (i + 1) + 1 := by
  cases hb : D.endpointBit d with
  | false =>
      simpa only [dartHeight, baseHeight, hb, Bool.false_eq_true, if_false] using
        (D.word (P.pairOfDart d)).property i hi
  | true =>
      have hj : D.dartLength d - (i + 1) < D.dartLength d := by omega
      have he : D.dartLength d - (i + 1) + 1 = D.dartLength d - i := by omega
      have h := (D.word (P.pairOfDart d)).property (D.dartLength d - (i + 1)) hj
      rw [he] at h
      simpa only [dartHeight, baseHeight, hb, if_true] using h.symm

variable (O : FaceOrientation P.flagMap) (S : RawEndpointColoring P.flagMap)

abbrev pairing : SignedPairing O.StartFlag := O.startPairing S

def sideLength (a : O.StartFlag) : ℕ := D.dartLength a.val.1

theorem sidePositive (a : O.StartFlag) : 0 < D.sideLength O a :=
  D.positive (P.pairOfDart a.val.1)

def sideHeight (a : O.StartFlag) (i : ℕ) : ℕ := D.dartHeight a.val.1 i

theorem coreHolonomy (a : O.StartFlag) :
    (O.startPairing S).edgeHolonomy a = O.endpoint (P.flagMap.r2 a.val) :=
  O.startPairing_edgeHolonomy S a

theorem partnerDart (a : O.StartFlag) :
    ((O.startPairing S).partner a).val.1 =
      if (O.startPairing S).edgeHolonomy a then P.partner a.val.1 else a.val.1 := by
  rw [O.startPairing_partner_val S, coreHolonomy O S]
  cases he : O.endpoint (P.flagMap.r2 a.val) with
  | false =>
      rw [InvolutionPairColoring.start_of_false _ _ he]
      rfl
  | true =>
      rw [InvolutionPairColoring.start_of_true _ _ he]
      rfl

theorem pairLength (a : O.StartFlag) :
    D.sideLength O ((O.startPairing S).partner a) = D.sideLength O a := by
  unfold sideLength
  rw [partnerDart O S]
  split_ifs <;> simp only [D.dartLength_partner]

theorem pairedHeight (a : O.StartFlag) (i : ℕ) (hi : i ≤ D.sideLength O a) :
    D.sideHeight O ((O.startPairing S).partner a) i =
      D.sideHeight O a (if (O.startPairing S).edgeHolonomy a then D.sideLength O a - i else i) := by
  unfold sideHeight
  rw [partnerDart O S]
  cases hh : (O.startPairing S).edgeHolonomy a with
  | false => simp only [Bool.false_eq_true, if_false]
  | true =>
      simp only [if_true]
      exact D.dartHeight_partner a.val.1 i hi

theorem sideHeight_zero (a : O.StartFlag) :
    D.sideHeight O a 0 = (D.colors (P.dartVertex a.val.1)).val := D.dartHeight_zero _

theorem sideHeight_last (a : O.StartFlag) :
    D.sideHeight O a (D.sideLength O a) =
      (D.colors (P.dartVertex (P.partner a.val.1))).val := D.dartHeight_last _

theorem seam (a : O.StartFlag) :
    D.sideHeight O a (D.sideLength O a) = D.sideHeight O (O.boundaryStep a) 0 := by
  rw [D.sideHeight_last, D.sideHeight_zero]
  have hv : (Quotient.mk P.flagMap.vertexSetoid (P.flagMap.r1 (P.flagMap.r0 a.val)) :
      P.flagMap.Vertex) = Quotient.mk P.flagMap.vertexSetoid (P.flagMap.r0 a.val) :=
    Quotient.sound (P.flagMap.vertexSetoid.symm (P.flagMap.vertex_r1 _))
  have h := congrArg (fun v => (D.colors (P.vertexEquiv v)).val) hv
  simp only [P.vertexEquiv_mk] at h
  have h' := h.symm
  change (D.colors (P.dartVertex (P.partner a.val.1))).val =
    (D.colors (P.dartVertex (O.boundaryStep a).val.1)).val at h'
  exact h'

def sigma (s : EdgeSubdivisionSlots (D.sideLength O)) : Bool :=
  decide (D.sideHeight O s.1 (s.2.val + 1) < D.sideHeight O s.1 s.2.val)

theorem sigma_eq_height_down (s : EdgeSubdivisionSlots (D.sideLength O)) :
    D.sigma O s = decide (D.sideHeight O s.1 (s.2.val + 1) < D.sideHeight O s.1 s.2.val) := rfl

/-- A unit step is upward exactly when it is not downward. -/
theorem sideHeight_up_iff_not_down (s : EdgeSubdivisionSlots (D.sideLength O)) :
    D.sideHeight O s.1 s.2.val < D.sideHeight O s.1 (s.2.val + 1) ↔
      ¬ D.sideHeight O s.1 (s.2.val + 1) < D.sideHeight O s.1 s.2.val := by
  have h := D.dartHeight_unit s.1.val.1 s.2.val s.2.isLt
  unfold sideHeight
  omega

theorem sigmaSigns :
    (O.startPairing S).EdgeSubdivisionSigns (D.sideLength O) (D.pairLength O S) (D.sigma O) := by
  intro s
  let t := (O.startPairing S).edgeSubdivisionMate (D.sideLength O) (D.pairLength O S) s
  have ht : t.2.val = if (O.startPairing S).edgeHolonomy s.1 = true
      then D.sideLength O s.1 - 1 - s.2.val else s.2.val := rfl
  have hb := s.2.isLt
  have h0 := D.pairedHeight O S s.1 t.2.val (by rw [ht]; split_ifs <;> omega)
  have h1 := D.pairedHeight O S s.1 (t.2.val + 1) (by rw [ht]; split_ifs <;> omega)
  change Bool.xor (D.sigma O s) (D.sigma O t) = _
  unfold sigma
  change Bool.xor
    (decide (D.sideHeight O s.1 (s.2.val + 1) < D.sideHeight O s.1 s.2.val))
    (decide (D.sideHeight O ((O.startPairing S).partner s.1) (t.2.val + 1) <
      D.sideHeight O ((O.startPairing S).partner s.1) t.2.val)) = _
  rw [h0, h1]
  cases hh : (O.startPairing S).edgeHolonomy s.1 with
  | false =>
      simp only [hh, Bool.false_eq_true, if_false] at ht
      simp only [Bool.false_eq_true, if_false, ht]
      cases decide (D.sideHeight O s.1 (s.2.val + 1) < D.sideHeight O s.1 s.2.val) <;> rfl
  | true =>
      simp only [hh, if_true] at ht
      have hx : D.sideLength O s.1 - t.2.val = s.2.val + 1 := by omega
      have hy : D.sideLength O s.1 - (t.2.val + 1) = s.2.val := by omega
      simp only [if_true, hx, hy]
      rw [decide_eq_decide.mpr (D.sideHeight_up_iff_not_down O s), decide_not]
      cases decide (D.sideHeight O s.1 (s.2.val + 1) < D.sideHeight O s.1 s.2.val) <;> rfl

end Plan
end
end GinibreProducts.Ribbon.EdgeSubdivisionColors
