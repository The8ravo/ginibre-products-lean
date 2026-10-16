import GinibreProducts.Ribbon.FirstReturn
import GinibreProducts.Ribbon.DirectEnumeration
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.ZMod.Basic

/-!
# Literal colour blocks on a finite circuit

Lower turns are original positions of the cyclic word.  A block follows the
successor permutation until its first positive return to that literal set.
Its colours form one increasing run followed by one decreasing run.  Equal
colours at different positions are kept distinct, including when the word
has a smaller colour period than its circuit length.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CycleColorBlocks

open ColorChain

variable {K L : ℕ}

/-- The original successor on the circuit, before selecting lower turns. -/
def addOne (L : ℕ) : Equiv.Perm (ZMod L) where
  toFun z := z + 1
  invFun z := z - 1
  left_inv z := by simp
  right_inv z := by simp

@[simp] theorem addOne_apply (L : ℕ) (z : ZMod L) :
    addOne L z = z + 1 := rfl

private theorem add_nat_succ (z : ZMod L) (q : ℕ) :
    z + ((q + 1 : ℕ) : ZMod L) = (z + (q : ZMod L)) + 1 := by
  simp only [Nat.cast_add, Nat.cast_one, add_assoc]

private theorem add_nat_pred (z : ZMod L) {n : ℕ} (hn : 0 < n) :
    z + ((n - 1 : ℕ) : ZMod L) = (z + (n : ZMod L)) - 1 := by
  have he : n - 1 + 1 = n := by omega
  have hh := add_nat_succ z (n - 1)
  rw [he] at hh
  rw [hh]
  simp

/-- Iteration keeps the original position, rather than a colour-period quotient. -/
theorem addOne_iterate (L : ℕ) (z : ZMod L) (n : ℕ) :
    ((addOne L)^[n]) z = z + (n : ZMod L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change (z + (n : ZMod L)) + 1 = z + ((n + 1 : ℕ) : ZMod L)
    exact (add_nat_succ z n).symm

/-- Every original edge changes its bounded natural colour by one. -/
def CyclicUnitSteps (c : ZMod L → Fin (K + 1)) : Prop :=
  ∀ z, (c (z + 1)).val = (c z).val + 1 ∨
    (c z).val = (c (z + 1)).val + 1

/-- A lower turn is a literal position with both neighbours one level higher. -/
def IsLower (c : ZMod L → Fin (K + 1)) (z : ZMod L) : Prop :=
  (c (z - 1)).val = (c z).val + 1 ∧
    (c (z + 1)).val = (c z).val + 1

def lowerSet (c : ZMod L → Fin (K + 1)) : Set (ZMod L) :=
  {z | IsLower c z}

theorem isLower_of_minimum {c : ZMod L → Fin (K + 1)}
    (hc : CyclicUnitSteps c) (z : ZMod L)
    (hmin : ∀ w, (c z).val ≤ (c w).val) : IsLower c z := by
  have hprev := hc (z - 1)
  have hnext := hc z
  have hminPrev := hmin (z - 1)
  have hminNext := hmin (z + 1)
  simp only [sub_add_cancel] at hprev
  constructor
  · rcases hprev with hprev | hprev <;> omega
  · rcases hnext with hnext | hnext <;> omega

section NonzeroLength

variable [NeZero L]

/-- A minimum colour supplies an actual lower-turn position. -/
theorem lowerSet_nonempty {c : ZMod L → Fin (K + 1)}
    (hc : CyclicUnitSteps c) : (lowerSet c).Nonempty := by
  classical
  obtain ⟨z, hz⟩ := Finite.exists_min (fun z : ZMod L => (c z).val)
  exact ⟨z, isLower_of_minimum hc z hz⟩

/-- The canonical next lower turn, on the original retained occurrences. -/
noncomputable def nextLower (c : ZMod L → Fin (K + 1)) :
    Equiv.Perm (lowerSet c) :=
  FirstReturn.induced (addOne L) (lowerSet c)

/-- The positive number of original edges in the next-lower-turn arc. -/
noncomputable def arcLength (c : ZMod L → Fin (K + 1)) (z : lowerSet c) : ℕ :=
  FirstReturn.returnTime (addOne L) (lowerSet c) z

/-- The literal natural-indexed colours, including the final lower turn. -/
def arcColor (c : ZMod L → Fin (K + 1)) (z : lowerSet c) (q : ℕ) : ℕ :=
  (c (z.val + (q : ZMod L))).val

theorem arc_firstReturn (c : ZMod L → Fin (K + 1)) (z : lowerSet c) :
    FirstReturn.IsFirst (addOne L) (lowerSet c) z.val (arcLength c z) :=
  FirstReturn.returnTime_spec (addOne L) (lowerSet c) z

theorem arcLength_pos (c : ZMod L → Fin (K + 1)) (z : lowerSet c) :
    0 < arcLength c z :=
  (arc_firstReturn c z).pos

theorem arc_nextHit (c : ZMod L → Fin (K + 1)) (z : lowerSet c) :
    FirstReturn.NextHit (addOne L) (lowerSet c) z.val (nextLower c z).val :=
  FirstReturn.induced_nextHit (addOne L) (lowerSet c) z

theorem arc_end_position (c : ZMod L → Fin (K + 1)) (z : lowerSet c) :
    z.val + (arcLength c z : ZMod L) = (nextLower c z).val := by
  change z.val + (arcLength c z : ZMod L) =
    ((addOne L)^[arcLength c z]) z.val
  exact (addOne_iterate L z.val (arcLength c z)).symm

omit [NeZero L] in
@[simp] theorem arcColor_zero (c : ZMod L → Fin (K + 1)) (z : lowerSet c) :
    arcColor c z 0 = (c z.val).val := by
  simp [arcColor]

theorem arcColor_end (c : ZMod L → Fin (K + 1)) (z : lowerSet c) :
    arcColor c z (arcLength c z) = (c (nextLower c z).val).val := by
  unfold arcColor
  rw [arc_end_position]

/-- No interior original occurrence is a lower turn. -/
theorem arc_no_interior_lower (c : ZMod L → Fin (K + 1)) (z : lowerSet c)
    (q : ℕ) (hq : 0 < q) (hqn : q < arcLength c z) :
    z.val + (q : ZMod L) ∉ lowerSet c := by
  simpa only [addOne_iterate] using (arc_firstReturn c z).avoid q hq hqn

/-- The first positive return is no later than one full original circuit. -/
theorem arcLength_le_circuit (c : ZMod L → Fin (K + 1)) (z : lowerSet c) :
    arcLength c z ≤ L := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hhit : ((addOne L)^[L]) z.val ∈ lowerSet c := by
    rw [addOne_iterate]
    simpa only [ZMod.natCast_self, add_zero] using z.property
  by_contra hnot
  exact (arc_firstReturn c z).avoid L hL (by omega) hhit

omit [NeZero L] in
/-- Each block starts by increasing from its initial lower turn. -/
theorem arc_initial_up (c : ZMod L → Fin (K + 1)) (z : lowerSet c) :
    arcColor c z 1 = arcColor c z 0 + 1 := by
  simpa only [arcColor, Nat.cast_one, Nat.cast_zero, add_zero] using z.property.2

/-- Each block ends by decreasing into its terminal lower turn. -/
theorem arc_final_down (c : ZMod L → Fin (K + 1)) (z : lowerSet c) :
    arcColor c z (arcLength c z - 1) = arcColor c z (arcLength c z) + 1 := by
  have hprev : z.val + ((arcLength c z - 1 : ℕ) : ZMod L) =
      (nextLower c z).val - 1 := by
    rw [add_nat_pred z.val (arcLength_pos c z), arc_end_position]
  unfold arcColor
  rw [hprev, arc_end_position]
  exact (nextLower c z).property.1

theorem arc_unitSteps {c : ZMod L → Fin (K + 1)} (hc : CyclicUnitSteps c)
    (z : lowerSet c) : UnitSteps (arcColor c z) (arcLength c z) := by
  intro q _
  simpa only [arcColor, Nat.cast_add, Nat.cast_one, add_assoc] using
    hc (z.val + (q : ZMod L))

theorem arc_bounded (c : ZMod L → Fin (K + 1)) (z : lowerSet c) :
    BoundedColors (arcColor c z) K (arcLength c z) := by
  intro q _
  exact Nat.le_of_lt_succ (c (z.val + (q : ZMod L))).isLt

omit [NeZero L] in
/-- The linear lower-turn test is the cyclic test at its actual middle position. -/
theorem arc_lowerTurn_iff (c : ZMod L → Fin (K + 1)) (z : lowerSet c) (q : ℕ) :
    LowerTurn (arcColor c z) q ↔
      IsLower c (z.val + ((q + 1 : ℕ) : ZMod L)) := by
  let w : ZMod L := z.val + ((q + 1 : ℕ) : ZMod L)
  have hprev : w - 1 = z.val + (q : ZMod L) := by
    dsimp [w]
    rw [add_nat_succ]
    simp
  have hnext : w + 1 = z.val + ((q + 2 : ℕ) : ZMod L) := by
    have he : q + 1 + 1 = q + 2 := by omega
    simpa only [w, he] using (add_nat_succ z.val (q + 1)).symm
  change
    ((c (z.val + (q : ZMod L))).val = (c w).val + 1 ∧
      (c (z.val + ((q + 2 : ℕ) : ZMod L))).val = (c w).val + 1) ↔
    ((c (w - 1)).val = (c w).val + 1 ∧ (c (w + 1)).val = (c w).val + 1)
  rw [hprev, hnext]

/-- The first-return property supplies the genuine no-interior-lower-turn condition. -/
theorem arc_valleyFree {c : ZMod L → Fin (K + 1)} (_hc : CyclicUnitSteps c)
    (z : lowerSet c) : ValleyFree (arcColor c z) (arcLength c z) := by
  intro q hq hturn
  exact arc_no_interior_lower c z (q + 1) (by omega) (by omega)
    ((arc_lowerTurn_iff c z q).mp hturn)

theorem arcLength_le_two_mul {c : ZMod L → Fin (K + 1)} (hc : CyclicUnitSteps c)
    (z : lowerSet c) : arcLength c z ≤ 2 * K :=
  ColorChain.length_le_two_mul (arc_unitSteps hc z) (arc_bounded c z)
    (arc_valleyFree hc z)

/-- The actual finite word is retained as well as its natural-indexed lift. -/
def arcWord (c : ZMod L → Fin (K + 1)) (z : lowerSet c) :
    Word K (arcLength c z) :=
  fun q => c (z.val + (q.val : ZMod L))

theorem arcWord_extend (c : ZMod L → Fin (K + 1)) (z : lowerSet c)
    {q : ℕ} (hq : q ≤ arcLength c z) :
    (arcWord c z).extend q = arcColor c z q := by
  change (c (z.val + ((min q (arcLength c z) : ℕ) : ZMod L))).val =
    (c (z.val + (q : ZMod L))).val
  rw [Nat.min_eq_left hq]

/-- A genuine first-return block belongs to the verified valley-free word carrier. -/
noncomputable def arcAsValleyFreeWord {c : ZMod L → Fin (K + 1)}
    (hc : CyclicUnitSteps c)
    (z : lowerSet c) : ValleyFreeWords K := by
  refine ⟨⟨arcLength c z, arcWord c z⟩, ?_, ?_⟩
  · change UnitSteps (arcWord c z).extend (arcLength c z)
    intro q hq
    simpa only [arcWord_extend c z (by omega : q + 1 ≤ arcLength c z),
      arcWord_extend c z (by omega : q ≤ arcLength c z)] using
      arc_unitSteps hc z q hq
  · change ValleyFree (arcWord c z).extend (arcLength c z)
    intro q hq hturn
    apply arc_valleyFree hc z q hq
    simpa only [LowerTurn,
      arcWord_extend c z (by omega : q ≤ arcLength c z),
      arcWord_extend c z (by omega : q + 1 ≤ arcLength c z),
      arcWord_extend c z hq] using hturn

/-- The attained upper colour is unique and belongs to the original bounded colour type. -/
theorem exists_unique_upperColor {c : ZMod L → Fin (K + 1)} (hc : CyclicUnitSteps c)
    (z : lowerSet c) :
    ∃! j : Fin (K + 1), HasPeakColor (arcColor c z) (arcLength c z) j.val := by
  obtain ⟨m, hm⟩ := exists_peak_color (arc_unitSteps hc z) (arc_valleyFree hc z)
  have hmK : m ≤ K := by
    obtain ⟨q, hq, hqm⟩ := hm.1
    have hb := arc_bounded c z q hq
    omega
  refine ⟨⟨m, Nat.lt_succ_of_le hmK⟩, hm, ?_⟩
  intro j hj
  apply Fin.ext
  exact hj.unique hm

noncomputable def upperColor {c : ZMod L → Fin (K + 1)} (hc : CyclicUnitSteps c)
    (z : lowerSet c) : Fin (K + 1) :=
  Classical.choose (exists_unique_upperColor hc z)

theorem upperColor_hasPeak {c : ZMod L → Fin (K + 1)} (hc : CyclicUnitSteps c)
    (z : lowerSet c) :
    HasPeakColor (arcColor c z) (arcLength c z) (upperColor hc z).val :=
  (Classical.choose_spec (exists_unique_upperColor hc z)).1

theorem upperColor_unique {c : ZMod L → Fin (K + 1)} (hc : CyclicUnitSteps c)
    (z : lowerSet c) (j : Fin (K + 1))
    (hj : HasPeakColor (arcColor c z) (arcLength c z) j.val) :
    j = upperColor hc z := by
  apply Fin.ext
  exact hj.unique (upperColor_hasPeak hc z)

/-- The rise and fall are both nonempty, so the upper colour strictly exceeds both ends. -/
theorem upperColor_gt_endpoints {c : ZMod L → Fin (K + 1)}
    (hc : CyclicUnitSteps c) (z : lowerSet c) :
    max (c z.val).val (c (nextLower c z).val).val < (upperColor hc z).val := by
  have hn := arcLength_pos c z
  have hup := arc_initial_up c z
  have hdown := arc_final_down c z
  have hpeak := upperColor_hasPeak hc z
  have hstart := hpeak.2 1 (by omega)
  have hend := hpeak.2 (arcLength c z - 1) (Nat.sub_le _ _)
  have hstrict :
      max (arcColor c z 0) (arcColor c z (arcLength c z)) <
        (upperColor hc z).val := by
    apply max_lt_iff.mpr
    constructor <;> omega
  simpa only [arcColor_zero, arcColor_end] using hstrict

/-- The original number of traversed edges is `2*j-i-k`. -/
theorem arcLength_eq_canonicalLength {c : ZMod L → Fin (K + 1)}
    (hc : CyclicUnitSteps c) (z : lowerSet c) :
    arcLength c z = canonicalLength (c z.val).val
      (c (nextLower c z).val).val (upperColor hc z).val := by
  have hlen := length_identity_of_peak_color (arc_unitSteps hc z)
    (arc_valleyFree hc z) (upperColor_hasPeak hc z)
  rw [arcColor_zero, arcColor_end] at hlen
  unfold canonicalLength
  omega

/-- The full literal sequence rises to its unique upper colour and then falls. -/
theorem arcColor_eq_canonicalColor {c : ZMod L → Fin (K + 1)}
    (hc : CyclicUnitSteps c) (z : lowerSet c) (q : ℕ) (hq : q ≤ arcLength c z) :
    arcColor c z q = canonicalColor (c z.val).val (upperColor hc z).val q := by
  have h := color_eq_canonical (arc_unitSteps hc z) (arc_valleyFree hc z)
    (upperColor_hasPeak hc z) hq
  simpa only [arcColor_zero, canonicalColor] using h

/-- One upper colour reconstructs the complete literal first-return block. -/
theorem arc_exists_unique_canonicalBlock {c : ZMod L → Fin (K + 1)}
    (hc : CyclicUnitSteps c) (z : lowerSet c) :
    ∃! j : Fin (K + 1),
      max (c z.val).val (c (nextLower c z).val).val < j.val ∧
      arcLength c z = canonicalLength (c z.val).val (c (nextLower c z).val).val j.val ∧
      ∀ q, q ≤ arcLength c z →
        arcColor c z q = canonicalColor (c z.val).val j.val q := by
  refine ⟨upperColor hc z, ⟨upperColor_gt_endpoints hc z,
    arcLength_eq_canonicalLength hc z, arcColor_eq_canonicalColor hc z⟩, ?_⟩
  intro j hj
  apply Fin.ext
  obtain ⟨hji, hjk⟩ := max_lt_iff.mp hj.1
  obtain ⟨hui, huk⟩ := max_lt_iff.mp (upperColor_gt_endpoints hc z)
  have hjLength := hj.2.1
  have huLength := arcLength_eq_canonicalLength hc z
  unfold canonicalLength at hjLength huLength
  omega

/-- Direct enumeration identifies one actual internal upper-turn occurrence. -/
theorem arc_exists_unique_upperTurn {c : ZMod L → Fin (K + 1)}
    (hc : CyclicUnitSteps c) (z : lowerSet c) :
    ∃! q : ℕ, q + 2 ≤ arcLength c z ∧ UpperTurn (arcColor c z) q := by
  have hmax := upperColor_gt_endpoints hc z
  have hends : arcColor c z 0 < (upperColor hc z).val ∧
      arcColor c z (arcLength c z) < (upperColor hc z).val := by
    simpa only [arcColor_zero, arcColor_end] using max_lt_iff.mp hmax
  obtain ⟨q, hq, hturn⟩ :=
    (ValleyFree.exists_upperTurn_iff_endpoint_peak_lt (arc_valleyFree hc z)
      (arc_unitSteps hc z) (upperColor_hasPeak hc z)).mpr hends
  refine ⟨q, ⟨hq, hturn⟩, ?_⟩
  intro r hr
  exact ValleyFree.upperTurn_unique (arc_valleyFree hc z) (arc_unitSteps hc z)
    hr.1 hq hr.2 hturn

/-- A single retained lower turn returns after exactly the original circuit
length, even for a periodic colour word. -/
theorem singleton_lower_arc (c : ZMod L → Fin (K + 1)) (z : lowerSet c)
    (hsole : lowerSet c = {z.val}) :
    nextLower c z = z ∧ arcLength c z = L := by
  have hnext : (nextLower c z).val = z.val := by
    have hm : (nextLower c z).val ∈ ({z.val} : Set (ZMod L)) :=
      ((Set.ext_iff.mp hsole) (nextLower c z).val).mp (nextLower c z).property
    exact Set.mem_singleton_iff.mp hm
  have hzero : (arcLength c z : ZMod L) = 0 := by
    have hh : z.val + (arcLength c z : ZMod L) = z.val + 0 := by
      simpa only [hnext, add_zero] using arc_end_position c z
    exact add_left_cancel hh
  have hdiv : L ∣ arcLength c z :=
    (ZMod.natCast_eq_zero_iff (arcLength c z) L).mp hzero
  exact ⟨Subtype.ext hnext, Nat.le_antisymm (arcLength_le_circuit c z)
    (Nat.le_of_dvd (arcLength_pos c z) hdiv)⟩

end NonzeroLength

end GinibreProducts.Ribbon.CycleColorBlocks
