import GinibreProducts.Series.PartialContourGluing
import GinibreProducts.Series.FussCoefficients
import Mathlib.Data.Fintype.Prod

/-!
# Counting full and partial noncrossing contours

The literal root cut gives the Fuss--Catalan equation by counting the
independent contour choices in its ordered gaps. The partial counts use
the forced-spine equivalences. The residue class of a peak counts its
literal slot, with a terminal mark in an upper piece of depth zero.
-/

noncomputable section

namespace GinibreProducts.Series.TreeContour

open Finset PowerSeries

variable (K : ℕ) [NeZero K]

/-- The cardinal of the actual finite contour class. -/
def contourCount (phase : ZMod (2 * K)) (n : ℕ) :=
  Fintype.card (GinibreContour K phase n)

theorem contourCount_phase_independent (phase phase' : ZMod (2 * K)) (n : ℕ) :
    contourCount K phase n = contourCount K phase' n :=
  Fintype.card_congr (ginibreChangePhaseEquiv K phase phase' n)

@[simp] theorem contourCount_zero (phase : ZMod (2 * K)) :
    contourCount K phase 0 = 1 := by
  simpa only [contourCount, Nat.card_eq_fintype_card] using
    ginibreContour_card_zero K phase

/-- The series of actual finite contour counts. -/
def contourSeries : PowerSeries ℕ := PowerSeries.mk (contourCount K 0)

@[simp] theorem coeff_contourSeries (n : ℕ) :
    coeff n (contourSeries K) = contourCount K 0 n := by
  simp [contourSeries]

private abbrev SizeVector (d n : ℕ) := {v : Fin d → ℕ // (∑ i, v i) = n}

private def sizeVectorEquiv (d n : ℕ) :
    (finsuppAntidiag (univ : Finset (Fin d)) n) ≃ SizeVector d n :=
  Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun _ => by
    simp [mem_finsuppAntidiag]

instance (d n : ℕ) : Fintype (SizeVector d n) :=
  Fintype.ofEquiv _ (sizeVectorEquiv d n)

/-- Choose an independent actual contour in each of the prescribed phases. -/
abbrev VectorContourForest (d n : ℕ) (phase : Fin d → ZMod (2 * K)) :=
  Sigma fun v : SizeVector d n => (i : Fin d) → GinibreContour K (phase i) (v.val i)

theorem card_vectorContourForest (d n : ℕ) (phase : Fin d → ZMod (2 * K)) :
    Fintype.card (VectorContourForest K d n phase) =
      coeff n (contourSeries K ^ d) := by
  have hcoeff := coeff_prod (fun _ : Fin d => contourSeries K) n univ
  rw [prod_const, card_univ, Fintype.card_fin, ← sum_coe_sort] at hcoeff
  rw [Fintype.card_sigma, hcoeff]
  simp only [Fintype.card_pi, coeff_contourSeries]
  change (∑ v : SizeVector d n, ∏ i : Fin d, contourCount K (phase i) (v.val i)) =
    ∑ a : finsuppAntidiag (univ : Finset (Fin d)) n,
      ∏ i : Fin d, contourCount K 0 (a.val i)
  exact Fintype.sum_equiv (sizeVectorEquiv d n).symm
    (fun v => ∏ i, contourCount K (phase i) (v.val i))
    (fun a => ∏ i, contourCount K 0 (a.val i))
    (fun v => prod_congr rfl fun i _ => contourCount_phase_independent K (phase i) 0 (v.val i))

/-- A positive full contour is a partial contour with the entire ascending spine. -/
def contourRootEquiv (n : ℕ) :
    GinibreContour K 0 (n + 1) ≃ RawPartialContourForest K K (K : ZMod (2 * K)) n := by
  have hlen : 2 * K * (n + 1) = 2 * K + 2 * K * n := by
    rw [Nat.mul_succ, Nat.add_comm]
  have hspine : PartialSpineWord K K 0 (K : ZMod (2 * K)) := by
    simpa using upperPartialSpineWord K 0 (Nat.zero_le K)
  exact (partialFullContourEquiv K 0 (n + 1)).symm.trans
    ((Equiv.cast (congrArg (PartialGinibreContour K 0) hlen)).trans
      (partialSpineEquiv hspine))

/-- The root cut gives the coefficient recurrence for the actual counts. -/
theorem contourCount_succ (n : ℕ) :
    contourCount K 0 (n + 1) = coeff n (contourSeries K ^ (K + 1)) :=
  (Fintype.card_congr (contourRootEquiv K n)).trans
    (card_vectorContourForest K (K + 1) n fun j => (K : ZMod (2 * K)) + j.val)

theorem contourSeries_equation :
    contourSeries K = 1 + X * contourSeries K ^ (K + 1) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_contourSeries, map_add, coeff_one,
      Nat.succ_ne_zero, if_false, zero_add, coeff_succ_X_mul]
    exact contourCount_succ K n

theorem contourSeries_eq_fussCatalanSeries :
    contourSeries K = fussCatalanSeries K :=
  fussCatalanSeries_equation_unique K (contourSeries_equation K)
    (fussCatalanSeries_equation K)

theorem contourCount_eq_fussCatalanCoefficient (phase : ZMod (2 * K)) (n : ℕ) :
    contourCount K phase n = fussCatalanCoefficient K n := by
  rw [contourCount_phase_independent K phase 0 n]
  simpa only [coeff_contourSeries, coeff_fussCatalanSeries] using
    congrArg (coeff n) (contourSeries_eq_fussCatalanSeries K)

theorem contourCount_closed (phase : ZMod (2 * K)) (n : ℕ) :
    contourCount K phase n = Nat.choose ((K + 1) * n) n / (K * n + 1) := by
  rw [contourCount_eq_fussCatalanCoefficient, fussCatalanCoefficient_closed]

end GinibreProducts.Series.TreeContour

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Series.TreeContour

open PowerSeries

abbrev PartialColorKMark (K : ℕ) [NeZero K] (phase : ZMod (2 * K)) (L : ℕ) :=
  {a : Fin L // phase + (a.val : ZMod (2 * K)) = (K : ZMod (2 * K))}

abbrev FullColorKMark (K : ℕ) [NeZero K] (phase : ZMod (2 * K)) (d : ℕ) :=
  PartialColorKMark K phase (2 * K * d)

/-- The separately retained seam exists exactly at upper depth zero. -/
abbrev UpperTerminalCorner (K i : ℕ) : Type := {_u : PUnit.{1} // i = K}

abbrev UpperPartialCorner (K i m : ℕ) [NeZero K] :=
  PartialColorKMark K (i : ZMod (2 * K)) (2 * (K - i) + 2 * K * m) ⊕ UpperTerminalCorner K i

abbrev LowerMarkedPartialContour (K i m : ℕ) [NeZero K] :=
  LowerPartialContour K i m ×
    PartialColorKMark K ((2 * K - i : ℕ) : ZMod (2 * K)) (2 * i + 2 * K * m)

abbrev UpperMarkedPartialContour (K i m : ℕ) [NeZero K] :=
  UpperPartialContour K i m × UpperPartialCorner K i m

/-- Include the retained seam as the separate position `L`, after all `L`
side-start positions.  This is an occurrence coordinate, not a vertex name. -/
def upperPartialCornerPosition (K i m : ℕ) [NeZero K] :
    UpperPartialCorner K i m → Fin (2 * (K - i) + 2 * K * m + 1)
  | .inl a => a.val.castSucc
  | .inr _ => Fin.last (2 * (K - i) + 2 * K * m)

private theorem card_residue_interval (M n t r : ℕ) (hM : 0 < M)
    (hr : r < M) (ht : t ≤ M) :
    Fintype.card {i : Fin (M * n + t) // i.val % M = r} =
      n + if r < t then 1 else 0 := by
  let e : {i : Fin (M * n + t) // i.val % M = r} ≃ Fin (n + if r < t then 1 else 0) :=
    { toFun := fun i => ⟨i.val.val / M, by
        have hi := i.val.isLt
        have hd := Nat.mod_add_div i.val.val M
        rw [i.property] at hd
        by_cases hrt : r < t
        · rw [if_pos hrt]
          by_contra! hq
          have hm := Nat.mul_le_mul_left M hq
          rw [Nat.mul_add, Nat.mul_one] at hm
          omega
        · rw [if_neg hrt, Nat.add_zero]
          by_contra! hq
          have hm := Nat.mul_le_mul_left M hq
          omega⟩
      invFun := fun q => ⟨⟨r + M * q.val, by
        have hq := q.isLt
        by_cases h : q.val < n
        · have hm := Nat.mul_le_mul_left M (Nat.succ_le_iff.mpr h)
          rw [Nat.mul_succ] at hm
          omega
        · by_cases hrt : r < t
          · have hq' : q.val < n + 1 := by
              simpa only [if_pos hrt] using hq
            rw [show q.val = n by omega]
            omega
          · simp only [if_neg hrt, Nat.add_zero] at hq
            exact (h hq).elim⟩, by
        change (r + M * q.val) % M = r
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]⟩
      left_inv := fun i => Subtype.ext (Fin.ext (by
        change r + M * (i.val.val / M) = i.val.val
        exact (congrArg (fun r => r + M * (i.val.val / M)) i.property.symm).trans
          (Nat.mod_add_div _ _)))
      right_inv := fun q => Fin.ext (by
        change (r + M * q.val) / M = q.val
        rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hr, Nat.zero_add]) }
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem card_fullColorKMark (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (d : ℕ) : Fintype.card (FullColorKMark K phase d) = d := by
  let residue : ZMod (2 * K) := (K : ZMod (2 * K)) - phase
  let e : FullColorKMark K phase d ≃
      {x : Fin (2 * K * d + 0) // x.val % (2 * K) = residue.val} :=
    Equiv.subtypeEquiv (finCongr (Nat.add_zero _).symm) (fun x => by
      change phase + (x.val : ZMod (2 * K)) = (K : ZMod (2 * K)) ↔
        x.val % (2 * K) = residue.val
      rw [add_comm, ← eq_sub_iff_add_eq]
      change (x.val : ZMod (2 * K)) = residue ↔ x.val % (2 * K) = residue.val
      rw [← (ZMod.val_injective (2 * K)).eq_iff, ZMod.val_natCast])
  have hK := NeZero.pos K
  rw [Fintype.card_congr e,
    card_residue_interval (2 * K) d 0 residue.val (by omega) residue.val_lt (Nat.zero_le _),
    if_neg (Nat.not_lt_zero _), Nat.add_zero]

/-- The incomplete lower segment ends before the residue of its first peak. -/
private theorem card_lowerPartialSlots (K i m : ℕ) [NeZero K] (hi : i < K) :
    Fintype.card (PartialColorKMark K ((2 * K - i : ℕ) : ZMod (2 * K))
      (2 * i + 2 * K * m)) = m := by
  have hphase : ((2 * K - i : ℕ) : ZMod (2 * K)) = -(i : ZMod (2 * K)) := by
    rw [Nat.cast_sub (by omega : i ≤ 2 * K), ZMod.natCast_self, zero_sub]
  let e : PartialColorKMark K ((2 * K - i : ℕ) : ZMod (2 * K)) (2 * i + 2 * K * m) ≃
      {x : Fin (2 * K * m + 2 * i) // x.val % (2 * K) = K + i} :=
    Equiv.subtypeEquiv (finCongr (Nat.add_comm _ _)) (fun x => by
      change ((2 * K - i : ℕ) : ZMod (2 * K)) + (x.val : ZMod (2 * K)) = (K : ZMod (2 * K)) ↔
        x.val % (2 * K) = K + i
      rw [hphase, add_comm, ← sub_eq_add_neg, sub_eq_iff_eq_add, ← Nat.cast_add,
        ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : K + i < 2 * K)])
  rw [Fintype.card_congr e, card_residue_interval _ _ _ _ (by omega) (by omega) (by omega),
    if_neg (by omega), Nat.add_zero]

/-- An upper segment includes one additional peak, at the terminal if its depth is zero. -/
private theorem card_upperPartialSlots (K i m : ℕ) [NeZero K] (hi0 : 0 < i) (hiK : i ≤ K) :
    Fintype.card (UpperPartialCorner K i m) = m + 1 := by
  let e : PartialColorKMark K (i : ZMod (2 * K)) (2 * (K - i) + 2 * K * m) ≃
      {x : Fin (2 * K * m + 2 * (K - i)) // x.val % (2 * K) = K - i} :=
    Equiv.subtypeEquiv (finCongr (Nat.add_comm _ _)) (fun x => by
      change (i : ZMod (2 * K)) + (x.val : ZMod (2 * K)) = (K : ZMod (2 * K)) ↔
        x.val % (2 * K) = K - i
      rw [add_comm, ← eq_sub_iff_add_eq, ← Nat.cast_sub hiK, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt (by omega : K - i < 2 * K)])
  change Fintype.card (PartialColorKMark K (i : ZMod (2 * K))
    (2 * (K - i) + 2 * K * m) ⊕ UpperTerminalCorner K i) = _
  rw [Fintype.card_sum, Fintype.card_congr e,
    card_residue_interval _ _ _ _ (by omega) (by omega) (by omega)]
  by_cases h : i = K
  · simp [UpperTerminalCorner, h]
  · simp [UpperTerminalCorner, h, show K - i < 2 * (K - i) by omega]


/-- Compatibility cuts out a finite subtype of the actual finite matchings. -/
noncomputable instance partialGinibreContourFintype (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (L : ℕ) :
    Fintype (PartialGinibreContour K phase L) :=
  Fintype.ofFinite _

/-- Every exposed child stores its actual colored full-period matching. -/
theorem card_rawPartialContourForest (K r m : ℕ) [NeZero K]
    (beta : ZMod (2 * K)) :
    Fintype.card (RawPartialContourForest K r beta m) =
      coeff m (fussCatalanSeries K ^ (r + 1)) := by
  change Fintype.card (VectorContourForest K (r + 1) m
    (fun j => beta + (j.val : ZMod (2 * K)))) = _
  rw [card_vectorContourForest, contourSeries_eq_fussCatalanSeries]

/-- A monotone corner carries a full-period contour at its actual phase. -/
theorem card_monotonePartialContour (K m : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) :
    Fintype.card (PartialGinibreContour K phase (2 * K * m)) =
      coeff m (fussCatalanSeries K) := by
  rw [Fintype.card_congr (partialFullContourEquiv K phase m)]
  change contourCount K phase m = _
  rw [contourCount_eq_fussCatalanCoefficient, coeff_fussCatalanSeries]

theorem card_markedMonotonePartialContour (K m : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) :
    Fintype.card (PartialGinibreContour K phase (2 * K * m) ×
      FullColorKMark K phase m) = m * coeff m (fussCatalanSeries K) := by
  rw [Fintype.card_prod, card_fullColorKMark, card_monotonePartialContour, Nat.mul_comm]

/-- The lower partial word has no fixed peak on its skeleton. -/
theorem card_lowerPartialContour (K i m : ℕ) [NeZero K] (hi : i < K) :
    Fintype.card (LowerPartialContour K i m) =
      coeff m (fussCatalanSeries K ^ (i + 1)) := by
  rw [Fintype.card_congr (lowerPartialContourEquiv K i m hi)]
  exact card_rawPartialContourForest K i m 0

/-- Cutting the upper forced spine leaves `K-i+1` ordered full contours. -/
theorem card_upperPartialContour (K i m : ℕ) [NeZero K]
    (hi0 : 0 < i) (hiK : i ≤ K) :
    Fintype.card (UpperPartialContour K i m) =
      coeff m (fussCatalanSeries K ^ (K - i + 1)) := by
  rw [Fintype.card_congr (upperPartialContourEquiv K i m hi0 hiK)]
  exact card_rawPartialContourForest K (K - i) m (K : ZMod (2 * K))

theorem card_lowerPartialContour_marks (K i m : ℕ) [NeZero K] (hi : i < K)
    (_T : LowerPartialContour K i m) :
    Fintype.card (PartialColorKMark K ((2 * K - i : ℕ) : ZMod (2 * K))
      (2 * i + 2 * K * m)) = m :=
  card_lowerPartialSlots K i m hi

theorem card_upperPartialContour_marks (K i m : ℕ) [NeZero K]
    (hi0 : 0 < i) (hiK : i ≤ K) (_T : UpperPartialContour K i m) :
    Fintype.card (UpperPartialCorner K i m) = m + 1 :=
  card_upperPartialSlots K i m hi0 hiK

theorem card_lowerMarkedPartialContour (K i m : ℕ) [NeZero K] (hi : i < K) :
    Fintype.card (LowerMarkedPartialContour K i m) =
      m * coeff m (fussCatalanSeries K ^ (i + 1)) := by
  rw [Fintype.card_prod, card_lowerPartialContour K i m hi, card_lowerPartialSlots K i m hi,
    Nat.mul_comm]

theorem card_upperMarkedPartialContour (K i m : ℕ) [NeZero K]
    (hi0 : 0 < i) (hiK : i ≤ K) :
    Fintype.card (UpperMarkedPartialContour K i m) =
      (m + 1) * coeff m (fussCatalanSeries K ^ (K - i + 1)) := by
  rw [Fintype.card_prod, card_upperPartialContour K i m hi0 hiK,
    card_upperPartialSlots K i m hi0 hiK, Nat.mul_comm]

/-- The fixed upper peak contributes one power of `X`, also at depth zero. -/
theorem card_upperPartialContour_eq_coeff_X (K i m : ℕ) [NeZero K]
    (hi0 : 0 < i) (hiK : i ≤ K) :
    Fintype.card (UpperPartialContour K i m) =
      coeff (m + 1) (X * fussCatalanSeries K ^ (K - i + 1)) := by
  rw [coeff_succ_X_mul]
  exact card_upperPartialContour K i m hi0 hiK

/-- Grade an actual upper partial contour by all its retained peak
occurrences, including the fixed closing or terminal core corner. -/
def UpperPartialAtPeaks (K i : ℕ) [NeZero K] : ℕ → Type
  | 0 => PEmpty
  | m + 1 => UpperPartialContour K i m

instance (K i n : ℕ) [NeZero K] : Fintype (UpperPartialAtPeaks K i n) := by
  cases n <;> dsimp [UpperPartialAtPeaks] <;> infer_instance

/-- The whole upper family has the literal corner factor `X*F^(K-i+1)`. -/
theorem card_upperPartialAtPeaks (K i n : ℕ) [NeZero K]
    (hi0 : 0 < i) (hiK : i ≤ K) :
    Fintype.card (UpperPartialAtPeaks K i n) =
      coeff n (X * fussCatalanSeries K ^ (K - i + 1)) := by
  cases n with
  | zero => simp [UpperPartialAtPeaks]
  | succ m => exact card_upperPartialContour_eq_coeff_X K i m hi0 hiK

/-- Pointing chooses one retained literal occurrence in the upper piece. -/
def PointedUpperPartialAtPeaks (K i : ℕ) [NeZero K] : ℕ → Type
  | 0 => PEmpty
  | m + 1 => UpperMarkedPartialContour K i m

instance (K i n : ℕ) [NeZero K] : Fintype (PointedUpperPartialAtPeaks K i n) := by
  cases n <;> dsimp [PointedUpperPartialAtPeaks] <;> infer_instance

theorem card_pointedUpperPartialAtPeaks (K i n : ℕ) [NeZero K]
    (hi0 : 0 < i) (hiK : i ≤ K) :
    Fintype.card (PointedUpperPartialAtPeaks K i n) =
      n * coeff n (X * fussCatalanSeries K ^ (K - i + 1)) := by
  cases n with
  | zero => simp [PointedUpperPartialAtPeaks]
  | succ m =>
      simpa only [PointedUpperPartialAtPeaks, ← Nat.card_eq_fintype_card,
        coeff_succ_X_mul] using
        card_upperMarkedPartialContour K i m hi0 hiK

end GinibreProducts.Series.TreeContour
