import GinibreProducts.Series.TreeContour
import Mathlib.Data.Fintype.Prod

/-!
# Actual color-`K` corner occurrences of periodic contours

The marked positions are occurrences in the cyclic contour, even when several
positions support the same vertex.  For a contour with `m` full periods, a
specified residue occurs exactly `m` times.  The equivalence below records the
literal positions `r + 2*K*i`, rather than deducing their number from a tree
coefficient formula.

Each slot denotes the corner before its own side.  There is no additional
terminal-return slot.  Thus a trivial inserted tree contributes no new marked
corner, including when its supporting vertex has color `K`.
-/

noncomputable section

namespace GinibreProducts.Series.TreeContour

variable (K m : ℕ) [NeZero K]

/-- Positions of the color-`K` corners in the literal periodic contour. -/
abbrev ColorKCornerPositions (phase : ZMod (2 * K)) :=
  {a : ZMod (2 * K * m) // phase + periodMap K m a = (K : ZMod (2 * K))}

/-- The first nonnegative position of the specified corner color. -/
def peakResidue (phase : ZMod (2 * K)) : ℕ :=
  ((K : ZMod (2 * K)) - phase).val

theorem peakResidue_lt (phase : ZMod (2 * K)) : peakResidue K phase < 2 * K :=
  ZMod.val_lt _

@[simp] theorem cast_peakResidue (phase : ZMod (2 * K)) :
    (peakResidue K phase : ZMod (2 * K)) = (K : ZMod (2 * K)) - phase :=
  ZMod.natCast_zmod_val _
omit [NeZero K] in

@[simp] theorem periodMap_natCast (a : ℕ) :
    periodMap K m (a : ZMod (2 * K * m)) = (a : ZMod (2 * K)) := by
  change (ZMod.castHom (dvd_mul_right (2 * K) m) (ZMod (2 * K)))
    (a : ZMod (2 * K * m)) = _
  exact map_natCast _ a

variable [NeZero m]

theorem periodMap_eq_natCast_val (a : ZMod (2 * K * m)) :
    periodMap K m a = (a.val : ZMod (2 * K)) := by
  change (ZMod.castHom (dvd_mul_right (2 * K) m) (ZMod (2 * K))) a = _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem colorKCorner_residue (phase : ZMod (2 * K))
    (a : ColorKCornerPositions K m phase) :
    a.val.val % (2 * K) = peakResidue K phase := by
  have ha : periodMap K m a.val = (K : ZMod (2 * K)) - phase :=
    (eq_sub_iff_add_eq).2 (by simpa [add_comm] using a.property)
  have hval := congrArg ZMod.val ha
  rw [periodMap_eq_natCast_val, ZMod.val_natCast] at hval
  exact hval

/-- The period number containing an actual marked occurrence. -/
def colorKCornerIndex (phase : ZMod (2 * K))
    (a : ColorKCornerPositions K m phase) : Fin m :=
  ⟨a.val.val / (2 * K), by
    apply (Nat.div_lt_iff_lt_mul (NeZero.pos (2 * K))).2
    simpa only [Nat.mul_comm] using a.val.val_lt⟩
omit [NeZero m] in

theorem peakRepresentative_lt (phase : ZMod (2 * K)) (i : Fin m) :
    peakResidue K phase + (2 * K) * i.val < 2 * K * m := by
  calc
    peakResidue K phase + (2 * K) * i.val <
        2 * K + (2 * K) * i.val :=
      Nat.add_lt_add_right (peakResidue_lt K phase) _
    _ = (2 * K) * (i.val + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_comm _ _
    _ ≤ (2 * K) * m :=
      Nat.mul_le_mul_left _ (Nat.succ_le_iff.mpr i.isLt)

/-- The `i`th marked occurrence is the actual slot `r + 2*K*i`. -/
def colorKCornerAt (phase : ZMod (2 * K)) (i : Fin m) :
    ColorKCornerPositions K m phase :=
  ⟨((peakResidue K phase + (2 * K) * i.val : ℕ) : ZMod (2 * K * m)), by
    rw [periodMap_natCast, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero, cast_peakResidue]
    abel⟩

omit [NeZero m] in

@[simp] theorem colorKCornerAt_val (phase : ZMod (2 * K)) (i : Fin m) :
    (colorKCornerAt K m phase i).val.val =
      peakResidue K phase + (2 * K) * i.val := by
  exact ZMod.val_natCast_of_lt (peakRepresentative_lt K m phase i)

/-- The occurrence enumeration and division by the period length are inverse. -/
def colorKCornerEquivFin (phase : ZMod (2 * K)) :
    ColorKCornerPositions K m phase ≃ Fin m where
  toFun := colorKCornerIndex K m phase
  invFun := colorKCornerAt K m phase
  left_inv a := by
    apply Subtype.ext
    apply ZMod.val_injective (2 * K * m)
    rw [colorKCornerAt_val]
    change peakResidue K phase + (2 * K) * (a.val.val / (2 * K)) = a.val.val
    rw [← colorKCorner_residue K m phase a]
    exact Nat.mod_add_div _ _
  right_inv i := by
    apply Fin.ext
    change (colorKCornerAt K m phase i).val.val / (2 * K) = i.val
    rw [colorKCornerAt_val, Nat.add_comm (peakResidue K phase),
      Nat.mul_add_div (NeZero.pos (2 * K)),
      Nat.div_eq_of_lt (peakResidue_lt K phase), Nat.add_zero]

theorem card_colorKCornerPositions (phase : ZMod (2 * K)) :
    Fintype.card (ColorKCornerPositions K m phase) = m := by
  rw [Fintype.card_congr (colorKCornerEquivFin K m phase), Fintype.card_fin]

/-- Changing the starting corner transports the same marked occurrence. -/
def rotateColorKCornerEquiv (phase : ZMod (2 * K))
    (t : ZMod (2 * K * m)) :
    ColorKCornerPositions K m phase ≃
      ColorKCornerPositions K m (phase + periodMap K m t) where
  toFun a := ⟨a.val - t, by
    calc
      (phase + periodMap K m t) + periodMap K m (a.val - t) =
          phase + periodMap K m a.val := by rw [map_sub]; abel
      _ = _ := a.property⟩
  invFun a := ⟨a.val + t, by
    calc
      phase + periodMap K m (a.val + t) =
          (phase + periodMap K m t) + periodMap K m a.val := by rw [map_add]; abel
      _ = _ := a.property⟩
  left_inv a := Subtype.ext (sub_add_cancel a.val t)
  right_inv a := Subtype.ext (add_sub_cancel_right a.val t)
omit [NeZero K] [NeZero m] in

@[simp] theorem rotateColorKCornerEquiv_position (phase : ZMod (2 * K))
    (t : ZMod (2 * K * m)) (a : ColorKCornerPositions K m phase) :
    (rotateColorKCornerEquiv K m phase t a).val = a.val - t := rfl

omit [NeZero K] [NeZero m] in

theorem rotateColorKCornerEquiv_phase (phase : ZMod (2 * K))
    (t : ZMod (2 * K * m)) (a : ColorKCornerPositions K m phase) :
    (phase + periodMap K m t) +
        periodMap K m (rotateColorKCornerEquiv K m phase t a).val =
      phase + periodMap K m a.val := by
  rw [rotateColorKCornerEquiv_position, map_sub]
  abel

/-- Re-root both the actual matching and its color-`K` marked corner. -/
def markedNonemptyGinibreRotateEquiv (phase : ZMod (2 * K))
    (t : ZMod (2 * K * m)) :
    (NonemptyGinibreContour K m phase × ColorKCornerPositions K m phase) ≃
      (NonemptyGinibreContour K m (phase + periodMap K m t) ×
        ColorKCornerPositions K m (phase + periodMap K m t)) :=
  Equiv.prodCongr
    (periodicRotateEquiv (periodMap K m) (ginibreLetter K) reverseLetter phase t)
    (rotateColorKCornerEquiv K m phase t)

/-- Empty contours have no marked corner; positive sizes use the literal
corner positions in the cyclic word. -/
def PeakCorner (phase : ZMod (2 * K)) : ℕ → Type
  | 0 => PEmpty
  | m + 1 => ColorKCornerPositions K (m + 1) phase

instance (phase : ZMod (2 * K)) (n : ℕ) : Fintype (PeakCorner K phase n) := by
  cases n with
  | zero => unfold PeakCorner; infer_instance
  | succ n => unfold PeakCorner; infer_instance

theorem card_peakCorner (phase : ZMod (2 * K)) (n : ℕ) :
    Fintype.card (PeakCorner K phase n) = n := by
  cases n with
  | zero => simp [PeakCorner]
  | succ n => exact card_colorKCornerPositions K (n + 1) phase

/-- An actual periodic contour and one specified color-`K` occurrence. -/
abbrev MarkedGinibreContour (phase : ZMod (2 * K)) (n : ℕ) :=
  GinibreContour K phase n × PeakCorner K phase n

theorem card_markedGinibreContour (phase : ZMod (2 * K)) (n : ℕ) :
    Fintype.card (MarkedGinibreContour K phase n) =
      n * Nat.card (GinibreContour K phase n) := by
  simp [MarkedGinibreContour, Fintype.card_prod, card_peakCorner,
    Nat.card_eq_fintype_card, Nat.mul_comm]

/-- A phase change transports the contour and mark together using one root
translation, rather than independently selecting new numerical marks. -/
def markedGinibreChangePhaseEquiv (phase phase' : ZMod (2 * K)) (n : ℕ) :
    MarkedGinibreContour K phase n ≃ MarkedGinibreContour K phase' n := by
  cases n with
  | zero => exact Equiv.refl _
  | succ n =>
    let t := Classical.choose (periodMap_surjective K (n + 1) (phase' - phase))
    have ht : periodMap K (n + 1) t = phase' - phase :=
      Classical.choose_spec (periodMap_surjective K (n + 1) (phase' - phase))
    have he : phase + periodMap K (n + 1) t = phase' := by rw [ht]; abel
    rw [← he]
    exact markedNonemptyGinibreRotateEquiv K (n + 1) phase t

end GinibreProducts.Series.TreeContour
