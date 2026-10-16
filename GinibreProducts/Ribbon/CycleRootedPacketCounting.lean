import GinibreProducts.Ribbon.CyclePacketRows
import GinibreProducts.Ribbon.CycleRootedBlockCorners
import GinibreProducts.Ribbon.OwnedCornerReindex
import GinibreProducts.Ribbon.CycleOwnedBlockRows

/-!
# Actual lower-rooted packet coefficients at a fixed number of lower turns

The source is the general literal packet carrier. Word cutting, actual row
regrading and whole-face marks construct the target equivalence. Repeated
and periodic words remain separate rooted objects throughout.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.CycleRootedPacketCounting
noncomputable section
attribute [local instance] Classical.propDecidable

open CycleColorBlocks CycleTraceDecoding CycleRootedPackets CycleRootedBlockWords
open CycleBlockContourCounting CyclePacketRows CycleRootedBlockMarks
open OwnedCornerSeries OwnedCornerReindex CycleOwnedBlockRows PowerSeries Series

variable {K r : ℕ} [NeZero K]

private def pointedParametersEquiv {A I J : Type*} {F G : Fintype A}
    {o o' : A → I} {p p' : A → ZMod (2 * K)}
    {c c' : A → CornerFactors.Corner} (ho : o = o') (hp : p = p') (hc : c = c')
    (n : I → ℕ) (marked : J → I) :
    (letI : Fintype A := F; PointedOwnedContours K o p c n marked) ≃
      (letI : Fintype A := G; PointedOwnedContours K o' p' c' n marked) := by
  have hFG : F = G := Subsingleton.elim _ _
  subst G
  subst o'
  subst p'
  subst c'
  exact Equiv.refl _

abbrev RootedPacketAtLowerCount (K : ℕ) [NeZero K] (τ : Bool) (r : ℕ)
    (n : Fin (faceCount τ) → ℕ) :=
  {P : RootedPacketAt K τ n // Nat.card (lowerSet P.word.colors) = r}

def rootedPacketsEquivWordPackets (τ : Bool) (n : Fin (faceCount τ) → ℕ) :
    RootedPacketAtLowerCount K τ r n ≃
      (Sigma fun w : Words K r => PacketAt w.2.val τ n) where
  toFun P := ⟨⟨P.val.length, ⟨P.val.word, P.val.isLower, P.property⟩⟩,
    ⟨P.val.packet, P.val.powers_eq⟩⟩
  invFun T := ⟨⟨T.1.1, T.1.2.val,
    ⟨T.2.val, T.1.2.property.1, T.2.property⟩⟩, T.1.2.property.2⟩
  left_inv P := by rcases P with ⟨⟨N, W, ⟨P, hlow, hpow⟩⟩, hcard⟩; rfl
  right_inv T := by rcases T with ⟨⟨N, ⟨W, hlow, hcard⟩⟩, ⟨P, hpow⟩⟩; rfl

omit [NeZero K] in
theorem decodedWord_eq_heightWord (B : RootedBlockData K r) (hr : 0 < r) :
    ((wordsEquivData K r hr).symm B).2.val = RootedBlockData.heightWord B hr := by
  change ((wordAtEquivBlockList K r (RootedBlockData.totalLength B) hr).symm
    (RootedBlockData.toBlockList B)).val = _
  unfold wordAtEquivBlockList
  rw [dif_pos (RootedBlockData.totalLength_pos B hr)]
  rfl

def wordPacketsEquivDataPackets (τ : Bool) (n : Fin (faceCount τ) → ℕ) (hr : 0 < r) :
    (Sigma fun w : Words K r => PacketAt w.2.val τ n) ≃
      (Sigma fun B : RootedBlockData K r =>
        PacketAt (RootedBlockData.heightWord B hr) τ n) :=
  (Equiv.sigmaCongrLeft' (β := fun w : Words K r => PacketAt w.2.val τ n)
    (wordsEquivData K r hr)).trans
      (Equiv.sigmaCongrRight fun B =>
        Equiv.cast (congrArg (fun W => PacketAt W τ n) (decodedWord_eq_heightWord B hr)))

def canonicalPhase (hr : 0 < r) : PhaseFamily K r :=
  fun B q _ => (RootedBlockData.heightWord B hr).incomingPhase
    (RootedBlockData.occurrenceEquiv B hr q)

def coordinateEquiv (B : RootedBlockData K r) (hr : 0 < r) :
    (CornerOccurrence B × Bool) ≃
      CycleColoredContours.Coordinate (RootedBlockData.totalLength B) :=
  Equiv.prodCongr (RootedBlockData.occurrenceEquiv B hr) (Equiv.refl Bool)

omit [NeZero K] in
theorem coordinate_corner (B : RootedBlockData K r) (hr : 0 < r)
    (a : CornerOccurrence B × Bool) :
    (RootedBlockData.heightWord B hr).corner (coordinateEquiv B hr a).1 =
      corner B a.1 :=
  RootedBlockData.heightWord_corner_occurrence B hr a.1

def oneBlockPacketEquiv (B : RootedBlockData K r) (hr : 0 < r) (n : ℕ) :
    PacketAt (RootedBlockData.heightWord B hr) true (fun _ => n) ≃
      PointedOneFaceAt B (canonicalPhase hr B) n := by
  let W := RootedBlockData.heightWord B hr
  let e := coordinateEquiv B hr
  let E := (packetAtEquivPointedOwned W true (fun _ => n)).trans
    (pointedOwnedReindex e (owner W true) (fun a => W.incomingPhase a.1)
      (fun a => W.corner a.1) (fun _ => n) id)
  have ho : (fun a => owner W true (e a)) = (@oneOwner (CornerOccurrence B × Bool)) := by
    funext a
    exact CyclePacketFaces.faceLabel_true_startEquiv W (e a)
  have hc : (fun a => W.corner (e a).1) = (fun a : CornerOccurrence B × Bool => corner B a.1) := by
    funext a
    exact coordinate_corner B hr a
  have hp : (fun a : CornerOccurrence B × Bool => W.incomingPhase (e a).1) =
      (fun a : CornerOccurrence B × Bool => canonicalPhase hr B a.1 a.2) := by
    funext a
    rcases a with ⟨q, c⟩
    rfl
  exact E.trans ((pointedParametersEquiv ho hp hc (fun _ => n) id).trans
    (pointedOneOwnedEquiv B (canonicalPhase hr B) n))

def twoBlockPacketEquiv (B : RootedBlockData K r) (hr : 0 < r) (n m : ℕ) :
    PacketAt (RootedBlockData.heightWord B hr) false ![n, m] ≃
      PointedTwoFaceAt B (canonicalPhase hr B) n m := by
  let W := RootedBlockData.heightWord B hr
  let e := coordinateEquiv B hr
  let E := (packetAtEquivPointedOwned W false ![n, m]).trans
    (pointedOwnedReindex e (owner W false) (fun a => W.incomingPhase a.1)
      (fun a => W.corner a.1) ![n, m] id)
  have ho : (fun a => owner W false (e a)) = (@twoOwner (CornerOccurrence B)) := by
    funext a
    exact CyclePacketFaces.faceLabel_false_startEquiv W (e a)
  have hc : (fun a => W.corner (e a).1) = (fun a : CornerOccurrence B × Bool => corner B a.1) := by
    funext a
    exact coordinate_corner B hr a
  have hp : (fun a : CornerOccurrence B × Bool => W.incomingPhase (e a).1) =
      (fun a : CornerOccurrence B × Bool => canonicalPhase hr B a.1 a.2) := by
    funext a
    rcases a with ⟨q, c⟩
    rfl
  exact E.trans ((pointedParametersEquiv ho hp hc ![n, m] id).trans
    (pointedTwoOwnedEquiv B (canonicalPhase hr B) n m))

/-- The actual one-face packet retains its full rooted code, contours and mark. -/
def oneRootedPacketEquiv (hr : 0 < r) (n : ℕ) :
    RootedPacketAtLowerCount K true r (fun _ => n) ≃
      PointedOneFaceRootedData K r (canonicalPhase hr) n :=
  (rootedPacketsEquivWordPackets true (fun _ => n)).trans
    ((wordPacketsEquivDataPackets true (fun _ => n) hr).trans
      (Equiv.sigmaCongrRight fun B => oneBlockPacketEquiv B hr n))

/-- Both actual labelled marks and their independent face grades are retained. -/
def twoRootedPacketEquiv (hr : 0 < r) (n m : ℕ) :
    RootedPacketAtLowerCount K false r ![n, m] ≃
      PointedTwoFaceRootedData K r (canonicalPhase hr) n m :=
  (rootedPacketsEquivWordPackets false ![n, m]).trans
    ((wordPacketsEquivDataPackets false ![n, m] hr).trans
      (Equiv.sigmaCongrRight fun B => twoBlockPacketEquiv B hr n m))

theorem finite_oneRootedPacket (hr : 0 < r) (n : ℕ) :
    Finite (RootedPacketAtLowerCount K true r (fun _ => n)) :=
  Finite.of_injective (oneRootedPacketEquiv hr n) (oneRootedPacketEquiv hr n).injective

theorem finite_twoRootedPacket (hr : 0 < r) (n m : ℕ) :
    Finite (RootedPacketAtLowerCount K false r ![n, m]) :=
  Finite.of_injective (twoRootedPacketEquiv hr n m) (twoRootedPacketEquiv hr n m).injective

theorem finite_oneRootedPacket_function (hr : 0 < r) (n : Fin 1 → ℕ) :
    Finite (RootedPacketAtLowerCount K true r n) := by
  have hn : n = (fun _ : Fin 1 => n 0) :=
    funext fun j => congrArg n (Subsingleton.elim j 0)
  rw [hn]
  exact finite_oneRootedPacket hr (n 0)

theorem finite_twoRootedPacket_function (hr : 0 < r) (n : Fin 2 → ℕ) :
    Finite (RootedPacketAtLowerCount K false r n) := by
  have hn : n = ![n 0, n 1] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [hn]
  exact finite_twoRootedPacket hr (n 0) (n 1)

/-- The marking factor is derived from literal peak occurrences. -/
theorem natCard_oneRootedPacket (hr : 0 < r) (n : ℕ) :
    (Nat.card (RootedPacketAtLowerCount K true r (fun _ => n)) : ℚ) =
      (n : ℚ) * coeff n (Matrix.trace ((cycleDiagonalOperator K) ^ r)) := by
  rw [Nat.card_congr (oneRootedPacketEquiv hr n)]
  exact natCard_pointedOneFaceRootedData (canonicalPhase hr) n hr

theorem natCard_oneRootedPacket_function (hr : 0 < r) (n : Fin 1 → ℕ) :
    (Nat.card (RootedPacketAtLowerCount K true r n) : ℚ) =
      (n 0 : ℚ) * coeff (n 0) (Matrix.trace ((cycleDiagonalOperator K) ^ r)) := by
  have hn : n = (fun _ : Fin 1 => n 0) :=
    funext fun j => congrArg n (Subsingleton.elim j 0)
  rw [hn]
  exact natCard_oneRootedPacket (K := K) hr (n 0)

/-- The two labelled marking factors come from their actual separate fibres. -/
theorem natCard_twoRootedPacket (hr : 0 < r) (n m : ℕ) :
    (Nat.card (RootedPacketAtLowerCount K false r ![n, m]) : ℚ) =
      ((n : ℚ) * (m : ℚ)) *
        bivariateCoeff n m (Matrix.trace ((cycleBivariateOperator K) ^ r)) := by
  rw [Nat.card_congr (twoRootedPacketEquiv hr n m)]
  simpa only [Nat.cast_mul] using
    natCard_pointedTwoFaceRootedData (canonicalPhase hr) n m hr

theorem natCard_twoRootedPacket_function (hr : 0 < r) (n : Fin 2 → ℕ) :
    (Nat.card (RootedPacketAtLowerCount K false r n) : ℚ) =
      ((n 0 : ℚ) * (n 1 : ℚ)) *
        bivariateCoeff (n 0) (n 1) (Matrix.trace ((cycleBivariateOperator K) ^ r)) := by
  have hn : n = ![n 0, n 1] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  simpa only [← hn, Nat.cast_mul] using natCard_twoRootedPacket (K := K) hr (n 0) (n 1)

end
end GinibreProducts.Ribbon.CycleRootedPacketCounting
