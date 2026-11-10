import GinibreProducts.Ribbon.ValleyFreeEnumeration
import GinibreProducts.Ribbon.OpenChainCornerIntervals

/-! Exact ordered corner lists of canonical increasing/decreasing segments. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.OpenChainCornerLists

open ColorChain CornerFactors

theorem canonical_descending_expr {a m p : ℕ} (ha : a ≤ m) (hp : m - a ≤ p) :
    canonicalColor a m p = 2 * m - a - p := by
  unfold canonicalColor
  split_ifs <;> omega

theorem canonical_corner_rising {a m p : ℕ} (hp0 : 0 < p) (hp : p < m - a) :
    cornerAt (canonicalColor a m) p = ⟨a + p, .monotone⟩ := by
  have hprev : p - 1 ≤ m - a := by omega
  have hcur : p ≤ m - a := by omega
  have hnext : p + 1 ≤ m - a := by omega
  have hleft : canonicalColor a m p = canonicalColor a m (p - 1) + 1 := by
    simp only [canonicalColor, if_pos hprev, if_pos hcur]
    omega
  have hright : canonicalColor a m (p + 1) = canonicalColor a m p + 1 := by
    simp only [canonicalColor, if_pos hnext, if_pos hcur]
    omega
  have h := cornerAt_monotone_up hleft hright
  have hc : canonicalColor a m p = a + p := by
    simp only [canonicalColor, if_pos hcur]
  simpa only [hc] using h

theorem canonical_corner_falling {a b m p : ℕ} (ha : a ≤ m) (_hb : b ≤ m)
    (hpeak : m - a < p) (hL : p < canonicalLength a b m) :
    cornerAt (canonicalColor a m) p = ⟨2 * m - a - p, .monotone⟩ := by
  have hprev := canonical_descending_expr ha (show m - a ≤ p - 1 by omega)
  have hcur := canonical_descending_expr ha (Nat.le_of_lt hpeak)
  have hnext := canonical_descending_expr ha (show m - a ≤ p + 1 by omega)
  have hleft : canonicalColor a m (p - 1) = canonicalColor a m p + 1 := by
    rw [hprev, hcur]
    unfold canonicalLength at hL
    omega
  have hright : canonicalColor a m p = canonicalColor a m (p + 1) + 1 := by
    rw [hcur, hnext]
    unfold canonicalLength at hL
    omega
  have h := cornerAt_monotone_down hleft hright
  simpa only [hcur] using h

theorem canonical_corner_peak {a b m : ℕ} (ha : a < m) (_hb : b < m) :
    cornerAt (canonicalColor a m) (m - a) = ⟨m, .upper⟩ := by
  have hp0 : 0 < m - a := by omega
  have hc := canonicalColor_peak (Nat.le_of_lt ha)
  have hleft : canonicalColor a m (m - a) = canonicalColor a m (m - a - 1) + 1 := by
    rw [hc]
    have hi : m - a - 1 ≤ m - a := Nat.sub_le _ _
    simp only [canonicalColor, if_pos hi]
    omega
  have hright : canonicalColor a m (m - a) = canonicalColor a m (m - a + 1) + 1 := by
    rw [hc, canonical_descending_expr (p := m - a + 1) (Nat.le_of_lt ha) (by omega)]
    omega
  have h := cornerAt_upper hleft hright
  simpa only [hc] using h

theorem descending_monotoneRun (b n : ℕ) :
    (List.range n).map (fun q => (⟨b + n - q, .monotone⟩ : Corner)) =
      (monotoneRun (b + 1) n).reverse := by
  have hrev : (List.range n).reverse = (List.range n).map (fun q => n - 1 - q) := by
    rw [List.range_eq_range', List.reverse_range']
    simp only [Nat.zero_add, ← List.range_eq_range']
  unfold monotoneRun
  rw [← List.map_reverse, hrev, List.map_map]
  apply List.map_congr_left
  intro q hq
  have hqn := List.mem_range.mp hq
  change (⟨b + n - q, .monotone⟩ : Corner) = ⟨b + 1 + (n - 1 - q), .monotone⟩
  apply congrArg (fun x : ℕ => (⟨x, .monotone⟩ : Corner))
  omega

theorem canonical_rising_range {a m len : ℕ} (hbound : len ≤ m - a) :
    cornerRange (canonicalColor a m) 0 len = monotoneRun (a + 1) (len - 1) := by
  simp only [cornerRange, Nat.zero_add, Nat.sub_zero, List.range'_eq_map_range,
    List.map_map, monotoneRun]
  apply List.map_congr_left
  intro q hq
  have hqn := List.mem_range.mp hq
  change cornerAt (canonicalColor a m) (1 + q) = ⟨a + 1 + q, .monotone⟩
  rw [canonical_corner_rising (a := a) (m := m) (p := 1 + q) (by omega) (by omega)]
  congr 1
  omega

theorem canonical_falling_range {a b m lo : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (hpeak : m - a ≤ lo) (_hlo : lo ≤ canonicalLength a b m) :
    cornerRange (canonicalColor a m) lo (canonicalLength a b m) =
      (monotoneRun (b + 1) (canonicalLength a b m - lo - 1)).reverse := by
  rw [← descending_monotoneRun]
  simp only [cornerRange, List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro q hq
  have hqn := List.mem_range.mp hq
  change cornerAt (canonicalColor a m) (lo + 1 + q) =
    ⟨b + (canonicalLength a b m - lo - 1) - q, .monotone⟩
  rw [canonical_corner_falling (p := lo + 1 + q) ha hb (by omega) (by omega)]
  congr 1
  unfold canonicalLength at *
  omega

theorem canonical_strict_cornerRange {a b m : ℕ} (ha : a < m) (hb : b < m) :
    cornerRange (canonicalColor a m) 0 (canonicalLength a b m) = blockCorners a m b := by
  have hp0 : 0 < m - a := by omega
  have hpL : m - a < canonicalLength a b m := by unfold canonicalLength; omega
  rw [cornerRange_split (canonicalColor a m) hp0 hpL,
    canonical_rising_range (a := a) (m := m) (len := m - a) le_rfl,
    canonical_corner_peak ha hb,
    canonical_falling_range (lo := m - a) (Nat.le_of_lt ha) (Nat.le_of_lt hb)
      le_rfl (Nat.le_of_lt hpL)]
  have hn : canonicalLength a b m - (m - a) - 1 = m - b - 1 := by
    unfold canonicalLength
    omega
  rw [hn]
  simp only [blockCorners, List.append_assoc]

/-- The actual interior of a valley-free segment.  If a peak is an endpoint,
that endpoint is omitted rather than counted as an upper corner. -/
def canonicalInterior (a b m : ℕ) : List Corner :=
  if a = m then (monotoneRun (b + 1) (m - b - 1)).reverse else
    if b = m then monotoneRun (a + 1) (m - a - 1) else blockCorners a m b

theorem canonical_cornerRange {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (_hpos : 0 < canonicalLength a b m) :
    cornerRange (canonicalColor a m) 0 (canonicalLength a b m) =
      canonicalInterior a b m := by
  by_cases hae : a = m
  · have h := canonical_falling_range ha hb (lo := 0) (by omega) (Nat.zero_le _)
    have hn : canonicalLength a b m - 0 - 1 = m - b - 1 := by
      unfold canonicalLength
      omega
    simpa only [hn, canonicalInterior, if_pos hae] using h
  · by_cases hbe : b = m
    · have hlen : canonicalLength a b m = m - a := by unfold canonicalLength; omega
      have h := canonical_rising_range (a := a) (m := m)
        (len := canonicalLength a b m) (by omega)
      simpa only [hlen, canonicalInterior, if_neg hae, if_pos hbe] using h
    · have halt : a < m := by omega
      have hblt : b < m := by omega
      simpa only [canonicalInterior, if_neg hae, if_neg hbe] using
        canonical_strict_cornerRange halt hblt

theorem canonicalInterior_reverse (a b m : ℕ) :
    (canonicalInterior a b m).reverse = canonicalInterior b a m := by
  by_cases ha : a = m <;> by_cases hb : b = m <;>
    simp [canonicalInterior, ha, hb, blockCorners, monotoneRun, List.reverse_append,
      List.append_assoc]

/-- End chains omit their retained endpoint and include their terminal lower. -/
def endCorners (c m i : ℕ) : List Corner :=
  if c = m then decreasingEndCorners c i else increasingEndCorners c m i

theorem canonicalInterior_add_lower_eq_end {c i m : ℕ} (_hc : c ≤ m) (hi : i < m) :
    canonicalInterior c i m ++ [⟨i, .lower⟩] = endCorners c m i := by
  have him : i ≠ m := Nat.ne_of_lt hi
  by_cases hcm : c = m
  · simp only [canonicalInterior, if_pos hcm, endCorners, decreasingEndCorners]
    rw [hcm]
  · simp only [canonicalInterior, if_neg hcm, if_neg him, endCorners,
      increasingEndCorners, blockCorners]

theorem lower_add_canonicalInterior_eq_end_reverse {c i m : ℕ}
    (hc : c ≤ m) (hi : i < m) :
    [⟨i, .lower⟩] ++ canonicalInterior i c m = (endCorners c m i).reverse := by
  rw [← canonicalInterior_add_lower_eq_end hc hi, List.reverse_append,
    List.reverse_singleton, canonicalInterior_reverse]

end GinibreProducts.Ribbon.OpenChainCornerLists
