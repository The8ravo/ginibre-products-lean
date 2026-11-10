import GinibreProducts.Ribbon.CyclePacketRows
import GinibreProducts.Ribbon.CycleRootedBlockCorners
import GinibreProducts.Ribbon.CycleBlockContourWeights

/-! Exact rooted cycle counts from the owner-fibre formula. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.CycleRootedPacketCounting
noncomputable section
attribute [local instance] Classical.propDecidable

open CycleColorBlocks CycleTraceDecoding CycleRootedPackets CycleRootedBlockWords
open CycleBlockContourCounting CyclePacketRows CyclePacketFaces
open OwnedCornerSeries CornerFactors PowerSeries Series

variable {K r : ℕ} [NeZero K]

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

private def allRowsEquiv {N : ℕ} (W : CycleColoredContours.HeightWord K N) :
    OwnerFibre (owner W true) (0 : Fin 1) ≃ CycleColoredContours.Coordinate N :=
  Equiv.subtypeUnivEquiv fun a => faceLabel_true_startEquiv W a

private def sideRowsEquiv {N : ℕ} (W : CycleColoredContours.HeightWord K N) (c : Bool) :
    OwnerFibre (owner W false) (finTwoEquiv.symm c) ≃ Fin N where
  toFun a := a.val.1
  invFun i := ⟨(i, c), faceLabel_false_startEquiv W (i, c)⟩
  left_inv a := by
    apply Subtype.ext
    exact Prod.ext rfl (finTwoEquiv.symm.injective
      ((faceLabel_false_startEquiv W a.val).symm.trans a.property)).symm
  right_inv _ := rfl

omit [NeZero K] in
private theorem ratCoeff_prod {A : Type*} [Fintype A] (c : A → Corner) (n : ℕ) :
    ((coeff n (∏ a, sideFactor K X (fussCatalanSeries K) (c a)) : ℕ) : ℚ) =
      coeff n (∏ a, sideFactor K X (cycleTreeSeries K) (c a)) := by
  change coeff n (PowerSeries.map (Nat.castRingHom ℚ) _) = _
  rw [map_prod]
  apply congrArg (coeff n)
  apply Finset.prod_congr rfl
  intro a _
  simp only [sideFactor, map_mul, map_pow, PowerSeries.map_X]
  rfl

omit [NeZero K] in
private theorem oneBlockProduct (B : RootedBlockData K r) (hr : 0 < r) :
    (∏ a : OwnerFibre (owner (RootedBlockData.heightWord B hr) true) (0 : Fin 1),
      sideFactor K X (cycleTreeSeries K) ((RootedBlockData.heightWord B hr).corner a.val.1)) =
      rootedBlockWeight B (X : PowerSeries ℚ) X (cycleTreeSeries K) (cycleTreeSeries K) := by
  let W := RootedBlockData.heightWord B hr
  let e := (coordinateEquiv B hr).trans (allRowsEquiv W).symm
  calc
    _ = ∏ a : CornerOccurrence B × Bool, sideFactor K X (cycleTreeSeries K) (corner B a.1) := by
      symm
      apply Fintype.prod_equiv e
      intro a
      rw [show (e a).val = coordinateEquiv B hr a from rfl, coordinate_corner]
    _ = _ := by
      rw [Fintype.prod_prod_type]
      simp only [Fintype.prod_bool, rootedBlockWeight, pairFactor_eq_two_sides]

private def blockSide (B : RootedBlockData K r) : PowerSeries ℚ :=
  ∏ q : CornerOccurrence B, sideFactor K X (cycleTreeSeries K) (corner B q)

omit [NeZero K] in
private theorem twoBlockProduct (B : RootedBlockData K r) (hr : 0 < r) (c : Bool) :
    (∏ a : OwnerFibre (owner (RootedBlockData.heightWord B hr) false) (finTwoEquiv.symm c),
      sideFactor K X (cycleTreeSeries K) ((RootedBlockData.heightWord B hr).corner a.val.1)) = blockSide B := by
  let W := RootedBlockData.heightWord B hr
  let e := (RootedBlockData.occurrenceEquiv B hr).trans (sideRowsEquiv W c).symm
  symm
  apply Fintype.prod_equiv e
  intro q
  change sideFactor K X (cycleTreeSeries K) (corner B q) =
    sideFactor K X (cycleTreeSeries K) (W.corner (RootedBlockData.occurrenceEquiv B hr q))
  rw [RootedBlockData.heightWord_corner_occurrence]

omit [NeZero K] in
private theorem bivariateBlockWeight (B : RootedBlockData K r) :
    rootedBlockWeight B (bivariateU : BivariateSeries ℚ) bivariateV
      (bivariateFussLeft K) (bivariateFussRight K) =
        bivariateUMap (blockSide B) * bivariateVMap (blockSide B) := by
  unfold rootedBlockWeight blockSide
  rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q _
  rw [pairFactor_eq_two_sides]
  simp only [sideFactor, map_mul, map_pow, bivariateUMap_X, bivariateVMap_X,
    bivariateFussLeft, bivariateFussRight, cycleTreeSeries]

private theorem packetCard {N : ℕ} (W : CycleColoredContours.HeightWord K N) (τ : Bool)
    (n : Fin (faceCount τ) → ℕ) :
    Nat.card (PacketAt W τ n) = (∏ j, n j) *
      ∏ j, coeff (n j) (∏ a : OwnerFibre (owner W τ) j,
        sideFactor K X (fussCatalanSeries K) (W.corner a.val.1)) := by
  rw [Nat.card_congr (packetAtEquivPointedOwned W τ n)]
  refine (natCard_pointedOwnedContours K (owner W τ) (fun a => W.incomingPhase a.1)
    (fun a => W.corner a.1) n id (fun a => W.corner_admissible a.1)).trans ?_
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  exact congrArg (fun s : Finset (OwnerFibre (owner W τ) j) =>
    ∏ a ∈ s, sideFactor K X (fussCatalanSeries K) (W.corner a.val.1))
    (congrArg (@Finset.univ _) (Subsingleton.elim _ _))

private theorem oneBlockCard (B : RootedBlockData K r) (hr : 0 < r) (n : ℕ) :
    (Nat.card (PacketAt (RootedBlockData.heightWord B hr) true (fun _ => n)) : ℚ) =
      (n : ℚ) * coeff n
        (rootedBlockWeight B (X : PowerSeries ℚ) X (cycleTreeSeries K) (cycleTreeSeries K)) := by
  let W := RootedBlockData.heightWord B hr
  have h := packetCard W true (fun _ => n)
  change Nat.card (PacketAt W true (fun _ => n)) =
    (∏ _ : Fin 1, n) * ∏ j : Fin 1, coeff n (∏ a : OwnerFibre (owner W true) j,
      sideFactor K X (fussCatalanSeries K) (W.corner a.val.1)) at h
  rw [h, Fin.prod_univ_one, Fin.prod_univ_one, Nat.cast_mul, ratCoeff_prod, oneBlockProduct B hr]

private theorem twoBlockCard (B : RootedBlockData K r) (hr : 0 < r) (n m : ℕ) :
    (Nat.card (PacketAt (RootedBlockData.heightWord B hr) false ![n, m]) : ℚ) =
      ((n : ℚ) * (m : ℚ)) * bivariateCoeff n m
        (rootedBlockWeight B (bivariateU : BivariateSeries ℚ) bivariateV
          (bivariateFussLeft K) (bivariateFussRight K)) := by
  let W := RootedBlockData.heightWord B hr
  let g : Fin 2 → ℕ := ![n, m]
  change (Nat.card (PacketAt W false g) : ℚ) = _
  have h := packetCard W false g
  change Nat.card (PacketAt W false g) =
    (∏ j : Fin 2, g j) * ∏ j : Fin 2, coeff (g j) (∏ a : OwnerFibre (owner W false) j,
      sideFactor K X (fussCatalanSeries K) (W.corner a.val.1)) at h
  rw [h, Fin.prod_univ_two, Fin.prod_univ_two, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    show g 0 = n from rfl, show g 1 = m from rfl, ratCoeff_prod, ratCoeff_prod]
  rw [show (∏ a : OwnerFibre (owner W false) (0 : Fin 2),
      sideFactor K X (cycleTreeSeries K) (W.corner a.val.1)) = blockSide B from twoBlockProduct B hr false,
    show (∏ a : OwnerFibre (owner W false) (1 : Fin 2),
      sideFactor K X (cycleTreeSeries K) (W.corner a.val.1)) = blockSide B from twoBlockProduct B hr true,
    bivariateBlockWeight]
  simp only [bivariateCoeff, bivariateUMap, bivariateVMap, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_map, PowerSeries.coeff_C_mul]

private def blockPacketEquiv (hr : 0 < r) (τ : Bool) (n : Fin (faceCount τ) → ℕ) :
    RootedPacketAtLowerCount K τ r n ≃
      (Σ B : RootedBlockData K r, PacketAt (RootedBlockData.heightWord B hr) τ n) :=
  (rootedPacketsEquivWordPackets τ n).trans (wordPacketsEquivDataPackets τ n hr)

private theorem finite_blockPacket (B : RootedBlockData K r) (hr : 0 < r) (τ : Bool)
    (n : Fin (faceCount τ) → ℕ) : Finite (PacketAt (RootedBlockData.heightWord B hr) τ n) :=
  Finite.of_injective (packetAtEquivPointedOwned (RootedBlockData.heightWord B hr) τ n)
    (packetAtEquivPointedOwned (RootedBlockData.heightWord B hr) τ n).injective

/-- Every rooted block code contributes all its actual corner marks. -/
theorem natCard_oneRootedPacket (hr : 0 < r) (n : ℕ) :
    (Nat.card (RootedPacketAtLowerCount K true r (fun _ => n)) : ℚ) =
      (n : ℚ) * coeff n (Matrix.trace ((cycleDiagonalOperator K) ^ r)) := by
  letI (B : RootedBlockData K r) := finite_blockPacket B hr true (fun _ => n)
  rw [Nat.card_congr (blockPacketEquiv hr true (fun _ => n)), Nat.card_sigma, Nat.cast_sum]
  simp_rw [oneBlockCard _ hr n]
  rw [← Finset.mul_sum, ← map_sum, ← trace_cycleDiagonalOperator_pow_eq_sum K r hr]

/-- Both labelled marks are counted independently in their actual owner fibres. -/
theorem natCard_twoRootedPacket (hr : 0 < r) (n m : ℕ) :
    (Nat.card (RootedPacketAtLowerCount K false r ![n, m]) : ℚ) =
      ((n : ℚ) * (m : ℚ)) * bivariateCoeff n m (Matrix.trace ((cycleBivariateOperator K) ^ r)) := by
  letI (B : RootedBlockData K r) := finite_blockPacket B hr false ![n, m]
  rw [Nat.card_congr (blockPacketEquiv hr false ![n, m]), Nat.card_sigma, Nat.cast_sum]
  simp_rw [twoBlockCard _ hr n m]
  rw [← Finset.mul_sum, trace_cycleBivariateOperator_pow_eq_sum K r hr]
  simp only [bivariateCoeff, map_sum]

theorem natCard_twoRootedPacket_function (hr : 0 < r) (n : Fin 2 → ℕ) :
    (Nat.card (RootedPacketAtLowerCount K false r n) : ℚ) =
      ((n 0 : ℚ) * (n 1 : ℚ)) *
        bivariateCoeff (n 0) (n 1) (Matrix.trace ((cycleBivariateOperator K) ^ r)) := by
  have hn : n = ![n 0, n 1] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  simpa only [← hn] using natCard_twoRootedPacket (K := K) hr (n 0) (n 1)

end
end GinibreProducts.Ribbon.CycleRootedPacketCounting
