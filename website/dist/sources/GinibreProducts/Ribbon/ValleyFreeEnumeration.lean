import GinibreProducts.Ribbon.ValleyFree

/-! Exact enumeration of unit colour words without lower turns.  Each word is
determined by its two endpoint colours and its attained upper colour.  Every
triple whose upper colour dominates both endpoints occurs. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.ColorChain

/-- The number of edges in the rise from `a` to `m` followed by the fall to `b`. -/
def canonicalLength (a b m : ℕ) : ℕ := 2 * m - a - b

/-- A single increasing run followed by a single decreasing run. -/
def canonicalColor (a m i : ℕ) : ℕ :=
  if i ≤ m - a then a + i else 2 * m - a - i

@[simp] theorem canonicalColor_zero (a m : ℕ) : canonicalColor a m 0 = a := by
  simp [canonicalColor]

theorem canonicalColor_peak {a m : ℕ} (ha : a ≤ m) :
    canonicalColor a m (m - a) = m := by
  rw [canonicalColor, if_pos le_rfl]
  omega

theorem canonicalLength_peak_le {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    m - a ≤ canonicalLength a b m := by
  unfold canonicalLength
  omega

theorem canonicalColor_last {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    canonicalColor a m (canonicalLength a b m) = b := by
  unfold canonicalColor canonicalLength
  split_ifs <;> omega

theorem canonicalColor_le_peak {a m : ℕ} (ha : a ≤ m) (i : ℕ) :
    canonicalColor a m i ≤ m := by
  unfold canonicalColor
  split_ifs <;> omega

theorem canonicalColor_unitSteps {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    UnitSteps (canonicalColor a m) (canonicalLength a b m) := by
  intro i hi
  have hiL : i < 2 * m - a - b := hi
  by_cases hnext : i + 1 ≤ m - a
  · have hcur : i ≤ m - a := by omega
    left
    simp only [canonicalColor, if_pos hnext, if_pos hcur]
    omega
  · by_cases hcur : i ≤ m - a
    · right
      simp only [canonicalColor, if_neg hnext, if_pos hcur]
      omega
    · right
      simp only [canonicalColor, if_neg hnext, if_neg hcur]
      omega

/-- A canonical colour sequence has no lower turn, even beyond its last edge. -/
theorem canonicalColor_valleyFree (a m L : ℕ) :
    ValleyFree (canonicalColor a m) L := by
  intro i _ hturn
  obtain ⟨hleft, hright⟩ := hturn
  by_cases hmid : i + 1 ≤ m - a
  · have hprev : i ≤ m - a := by omega
    simp only [canonicalColor, if_pos hprev, if_pos hmid] at hleft
    omega
  · have hnext : ¬ i + 2 ≤ m - a := by omega
    simp only [canonicalColor, if_neg hmid, if_neg hnext] at hright
    omega

theorem canonicalColor_bounded {K a b m : ℕ}
    (ha : a ≤ m) (hm : m ≤ K) :
    BoundedColors (canonicalColor a m) K (canonicalLength a b m) := by
  intro i _
  exact (canonicalColor_le_peak ha i).trans hm

theorem canonicalColor_hasPeakColor {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    HasPeakColor (canonicalColor a m) (canonicalLength a b m) m := by
  refine ⟨⟨m - a, canonicalLength_peak_le ha hb, canonicalColor_peak ha⟩, ?_⟩
  intro i _
  exact canonicalColor_le_peak ha i

/-- The attained upper colour of a finite sequence is unique. -/
theorem HasPeakColor.unique {c : ℕ → ℕ} {L m n : ℕ}
    (hm : HasPeakColor c L m) (hn : HasPeakColor c L n) : m = n := by
  obtain ⟨⟨i, hi, him⟩, hboundM⟩ := hm
  obtain ⟨⟨j, hj, hjn⟩, hboundN⟩ := hn
  have hmn := hboundN i hi
  have hnm := hboundM j hj
  omega

/-- The canonical finite word with given natural endpoint and peak colours. -/
def canonicalWord {K a b m : ℕ} (ha : a ≤ m) (_hb : b ≤ m) (hm : m ≤ K) :
    Word K (canonicalLength a b m) :=
  fun i => ⟨canonicalColor a m i.val,
    Nat.lt_succ_of_le ((canonicalColor_le_peak ha i.val).trans hm)⟩

theorem canonicalWord_extend {K a b m : ℕ}
    (ha : a ≤ m) (hb : b ≤ m) (hm : m ≤ K) {i : ℕ}
    (hi : i ≤ canonicalLength a b m) :
    (canonicalWord ha hb hm).extend i = canonicalColor a m i := by
  simp only [Word.extend, canonicalWord, Nat.min_eq_left hi]

theorem canonicalWord_unitSteps {K a b m : ℕ}
    (ha : a ≤ m) (hb : b ≤ m) (hm : m ≤ K) :
    UnitSteps (canonicalWord ha hb hm).extend (canonicalLength a b m) := by
  intro i hi
  simpa only [canonicalWord_extend ha hb hm (i := i + 1) (by omega),
    canonicalWord_extend ha hb hm (i := i) (by omega)] using
    canonicalColor_unitSteps ha hb i hi

theorem canonicalWord_valleyFree {K a b m : ℕ}
    (ha : a ≤ m) (hb : b ≤ m) (hm : m ≤ K) :
    ValleyFree (canonicalWord ha hb hm).extend (canonicalLength a b m) := by
  intro i hi
  simpa only [LowerTurn,
    canonicalWord_extend ha hb hm (i := i) (by omega),
    canonicalWord_extend ha hb hm (i := i + 1) (by omega),
    canonicalWord_extend ha hb hm (i := i + 2) hi] using
    canonicalColor_valleyFree a m (canonicalLength a b m) i hi

theorem canonicalWord_hasPeakColor {K a b m : ℕ}
    (ha : a ≤ m) (hb : b ≤ m) (hm : m ≤ K) :
    HasPeakColor (canonicalWord ha hb hm).extend (canonicalLength a b m) m := by
  have hp := canonicalLength_peak_le ha hb
  refine ⟨⟨m - a, hp, ?_⟩, ?_⟩
  · rw [canonicalWord_extend ha hb hm hp]
    exact canonicalColor_peak ha
  · intro i hi
    rw [canonicalWord_extend ha hb hm hi]
    exact canonicalColor_le_peak ha i

/-- Every admissible pair of endpoints and upper colour gives a valley-free word. -/
def canonicalValleyFreeWord {K : ℕ} (a b m : Fin (K + 1))
    (ha : a ≤ m) (hb : b ≤ m) : ValleyFreeWords K :=
  let hm : m.val ≤ K := Nat.le_of_lt_succ m.isLt
  ⟨⟨canonicalLength a.val b.val m.val, canonicalWord ha hb hm⟩,
    canonicalWord_unitSteps ha hb hm, canonicalWord_valleyFree ha hb hm⟩

theorem canonicalValleyFreeWord_peakColor {K : ℕ} (a b m : Fin (K + 1))
    (ha : a ≤ m) (hb : b ≤ m) :
    (canonicalValleyFreeWord a b m ha hb).peakColor = m.val := by
  apply HasPeakColor.unique (canonicalValleyFreeWord a b m ha hb).has_peakColor
  exact canonicalWord_hasPeakColor ha hb (Nat.le_of_lt_succ m.isLt)

@[simp] theorem canonicalValleyFreeWord_endpointPeakCode {K : ℕ}
    (a b m : Fin (K + 1)) (ha : a ≤ m) (hb : b ≤ m) :
    (canonicalValleyFreeWord a b m ha hb).endpointPeakCode = (a, b, m) := by
  apply Prod.ext
  · apply Fin.ext
    change canonicalColor a.val m.val 0 = a.val
    exact canonicalColor_zero a.val m.val
  · apply Prod.ext
    · apply Fin.ext
      change canonicalColor a.val m.val (canonicalLength a.val b.val m.val) = b.val
      exact canonicalColor_last ha hb
    · apply Fin.ext
      exact canonicalValleyFreeWord_peakColor a b m ha hb

theorem ValleyFreeWords.endpointPeakCode_admissible {K : ℕ} (q : ValleyFreeWords K) :
    q.endpointPeakCode.1 ≤ q.endpointPeakCode.2.2 ∧
      q.endpointPeakCode.2.1 ≤ q.endpointPeakCode.2.2 := by
  constructor
  · change (q.val.2 0).val ≤ q.peakColor
    simpa only [Word.extend_zero] using
      q.has_peakColor.2 0 (Nat.zero_le q.val.1)
  · change (q.val.2 (Fin.last q.val.1)).val ≤ q.peakColor
    simpa only [Word.extend_last] using q.has_peakColor.2 q.val.1 le_rfl

/-- The range of the endpoint-peak encoding is exactly the admissible triples. -/
theorem ValleyFreeWords.exists_endpointPeakCode_iff {K : ℕ}
    (t : Fin (K + 1) × Fin (K + 1) × Fin (K + 1)) :
    (∃ q : ValleyFreeWords K, q.endpointPeakCode = t) ↔
      t.1 ≤ t.2.2 ∧ t.2.1 ≤ t.2.2 := by
  constructor
  · rintro ⟨q, rfl⟩
    exact q.endpointPeakCode_admissible
  · rintro ⟨ha, hb⟩
    exact ⟨canonicalValleyFreeWord t.1 t.2.1 t.2.2 ha hb,
      canonicalValleyFreeWord_endpointPeakCode t.1 t.2.1 t.2.2 ha hb⟩

/-- The finite triples which can occur in a valley-free colour block. -/
def AdmissibleEndpointPeaks (K : ℕ) :=
  {t : Fin (K + 1) × Fin (K + 1) × Fin (K + 1) //
    t.1 ≤ t.2.2 ∧ t.2.1 ≤ t.2.2}

/-- Exact finite reconstruction of a valley-free colour word from its code. -/
noncomputable def valleyFreeWordsEquivEndpointPeaks (K : ℕ) :
    ValleyFreeWords K ≃ AdmissibleEndpointPeaks K where
  toFun q := ⟨q.endpointPeakCode, q.endpointPeakCode_admissible⟩
  invFun t := canonicalValleyFreeWord t.val.1 t.val.2.1 t.val.2.2
    t.property.1 t.property.2
  left_inv q := by
    apply ValleyFreeWords.endpointPeakCode_injective
    exact canonicalValleyFreeWord_endpointPeakCode q.endpointPeakCode.1
      q.endpointPeakCode.2.1 q.endpointPeakCode.2.2
      q.endpointPeakCode_admissible.1 q.endpointPeakCode_admissible.2
  right_inv t := by
    apply Subtype.ext
    exact canonicalValleyFreeWord_endpointPeakCode t.val.1 t.val.2.1 t.val.2.2
      t.property.1 t.property.2

end GinibreProducts.Ribbon.ColorChain
