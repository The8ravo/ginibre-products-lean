import GinibreProducts.Ribbon.OpenChainBlocks
import GinibreProducts.Decorations.DirectCornerCounts
import Mathlib.Data.List.OfFn

/-! Ordered corner occurrences and splitting at literal interval endpoints. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.OpenChainCornerLists

open ColorChain CornerFactors

variable {K L : ℕ}

/-- The passage is read from the two literal neighbouring levels. -/
def cornerAt (c : ℕ → ℕ) (p : ℕ) : Corner :=
  ⟨c p,
    if c (p - 1) = c p + 1 ∧ c (p + 1) = c p + 1 then .lower else
      if c p = c (p - 1) + 1 ∧ c p = c (p + 1) + 1 then .upper else .monotone⟩

theorem cornerAt_succ (c : ℕ → ℕ) (i : ℕ) :
    cornerAt c (i + 1) = Decorations.directCorner c i := by
  simp only [cornerAt, Decorations.directCorner, LowerTurn, UpperTurn,
    Nat.add_sub_cancel, Nat.add_assoc]
  rfl

theorem cornerAt_congr {c d : ℕ → ℕ} {p : ℕ}
    (hprev : c (p - 1) = d (p - 1)) (hcur : c p = d p)
    (hnext : c (p + 1) = d (p + 1)) : cornerAt c p = cornerAt d p := by
  simp only [cornerAt, hprev, hcur, hnext]

theorem cornerAt_lower {c : ℕ → ℕ} {p : ℕ}
    (hprev : c (p - 1) = c p + 1) (hnext : c (p + 1) = c p + 1) :
    cornerAt c p = ⟨c p, .lower⟩ := by
  have hl : c (p - 1) = c p + 1 ∧ c (p + 1) = c p + 1 := ⟨hprev, hnext⟩
  simp only [cornerAt, if_pos hl]

theorem cornerAt_upper {c : ℕ → ℕ} {p : ℕ}
    (hprev : c p = c (p - 1) + 1) (hnext : c p = c (p + 1) + 1) :
    cornerAt c p = ⟨c p, .upper⟩ := by
  have hn : ¬ (c (p - 1) = c p + 1 ∧ c (p + 1) = c p + 1) := by
    rintro ⟨h, _⟩
    omega
  have hu : c p = c (p - 1) + 1 ∧ c p = c (p + 1) + 1 := ⟨hprev, hnext⟩
  simp only [cornerAt, if_neg hn, if_pos hu]

theorem cornerAt_monotone_up {c : ℕ → ℕ} {p : ℕ}
    (hprev : c p = c (p - 1) + 1) (hnext : c (p + 1) = c p + 1) :
    cornerAt c p = ⟨c p, .monotone⟩ := by
  have hl : ¬ (c (p - 1) = c p + 1 ∧ c (p + 1) = c p + 1) := by
    rintro ⟨h, _⟩
    omega
  have hu : ¬ (c p = c (p - 1) + 1 ∧ c p = c (p + 1) + 1) := by
    rintro ⟨_, h⟩
    omega
  simp only [cornerAt, if_neg hl, if_neg hu]

theorem cornerAt_monotone_down {c : ℕ → ℕ} {p : ℕ}
    (hprev : c (p - 1) = c p + 1) (hnext : c p = c (p + 1) + 1) :
    cornerAt c p = ⟨c p, .monotone⟩ := by
  have hl : ¬ (c (p - 1) = c p + 1 ∧ c (p + 1) = c p + 1) := by
    rintro ⟨_, h⟩
    omega
  have hu : ¬ (c p = c (p - 1) + 1 ∧ c p = c (p + 1) + 1) := by
    rintro ⟨h, _⟩
    omega
  simp only [cornerAt, if_neg hl, if_neg hu]

/-- The ordered vertices strictly between the two stated endpoints. -/
def cornerRange (c : ℕ → ℕ) (a b : ℕ) : List Corner :=
  (List.range' (a + 1) (b - a - 1)).map (cornerAt c)

def actualCorners (w : Word K L) : List Corner := cornerRange w.extend 0 L

theorem actualCorners_eq_directCorners (w : Word K L) :
    actualCorners w = Decorations.directCorners w.extend L := by
  simp only [actualCorners, cornerRange, Nat.zero_add, Nat.sub_zero,
    List.range'_eq_map_range, List.map_map, Function.comp_apply, Decorations.directCorners]
  apply List.map_congr_left
  intro i _
  change cornerAt w.extend (1 + i) = Decorations.directCorner w.extend i
  simpa only [Nat.add_comm 1 i] using cornerAt_succ w.extend i

theorem cornerAt_translate (c : ℕ → ℕ) (a p : ℕ) (hp : 0 < p) :
    cornerAt c (a + p) = cornerAt (fun q => c (a + q)) p := by
  have he : a + p - 1 = a + (p - 1) := by omega
  simp only [cornerAt, he, Nat.add_assoc]

theorem cornerRange_translate (c : ℕ → ℕ) (a b : ℕ) :
    cornerRange c a b = cornerRange (fun q => c (a + q)) 0 (b - a) := by
  simp only [cornerRange, Nat.zero_add, Nat.sub_zero, List.range'_eq_map_range,
    List.map_map, Function.comp_apply]
  apply List.map_congr_left
  intro i _
  change cornerAt c (a + 1 + i) = cornerAt (fun q => c (a + q)) (1 + i)
  rw [Nat.add_assoc]
  exact cornerAt_translate c a (1 + i) (by omega)

theorem cornerRange_zero_congr {c d : ℕ → ℕ} {len : ℕ}
    (h : ∀ p, p ≤ len → c p = d p) : cornerRange c 0 len = cornerRange d 0 len := by
  simp only [cornerRange, Nat.zero_add, Nat.sub_zero, List.range'_eq_map_range,
    List.map_map, Function.comp_apply]
  apply List.map_congr_left
  intro i hi
  have hib := List.mem_range.mp hi
  change cornerAt c (1 + i) = cornerAt d (1 + i)
  apply cornerAt_congr
  · exact h _ (by omega)
  · exact h _ (by omega)
  · exact h _ (by omega)

theorem cornerRange_split (c : ℕ → ℕ) {a b d : ℕ} (hab : a < b) (hbd : b < d) :
    cornerRange c a d = cornerRange c a b ++ [cornerAt c b] ++ cornerRange c b d := by
  have hfirst : List.range' (a + 1) (b - a) =
      List.range' (a + 1) (b - a - 1) ++ [b] := by
    have hm : b - a - 1 + 1 = b - a := by omega
    have h := List.range'_1_concat (s := a + 1) (n := b - a - 1)
    have hs : a + 1 + (b - a - 1) = b := by omega
    simpa only [hm, hs] using h
  have happ := List.range'_append_1 (s := a + 1) (m := b - a) (n := d - b - 1)
  have hs : a + 1 + (b - a) = b + 1 := by omega
  have hn : b - a + (d - b - 1) = d - a - 1 := by omega
  rw [hs, hn, hfirst] at happ
  simpa only [cornerRange, List.map_append, List.map_singleton, List.append_assoc] using
    congrArg (List.map (cornerAt c)) happ.symm

/-- Interior lists are separated by exactly one copy of each internal cut. -/
def assemble : (r : ℕ) → (Fin (r + 1) → List Corner) → (Fin r → Corner) → List Corner
  | 0, pieces, _ => pieces 0
  | r + 1, pieces, cuts =>
      (assemble r (fun t => pieces t.castSucc) (fun t => cuts t.castSucc) ++
        [cuts (Fin.last r)]) ++ pieces (Fin.last (r + 1))

theorem assemble_first {r : ℕ} (pieces : Fin (r + 2) → List Corner)
    (cuts : Fin (r + 1) → Corner) :
    assemble (r + 1) pieces cuts = (pieces 0 ++ [cuts 0]) ++
      assemble r (fun t => pieces t.succ) (fun t => cuts t.succ) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (assemble (r + 1) (fun t => pieces t.castSucc) (fun t => cuts t.castSucc) ++
      [cuts (Fin.last (r + 1))]) ++ pieces (Fin.last (r + 2)) =
        (pieces 0 ++ [cuts 0]) ++
          ((assemble r (fun t => pieces t.castSucc.succ) (fun t => cuts t.castSucc.succ) ++
            [cuts (Fin.last r).succ]) ++ pieces (Fin.last (r + 1)).succ)
    rw [ih]
    simp only [Fin.castSucc_zero, Fin.succ_last, Fin.castSucc_succ, List.append_assoc]

theorem assemble_exterior {n : ℕ} (pieces : Fin (n + 3) → List Corner)
    (cuts : Fin (n + 2) → Corner) :
    assemble (n + 2) pieces cuts = (pieces 0 ++ [cuts 0]) ++
      assemble n (fun t => pieces t.succ.castSucc) (fun t => cuts t.succ.castSucc) ++
        ([cuts (Fin.last (n + 1))] ++ pieces (Fin.last (n + 2))) := by
  change (assemble (n + 1) (fun t => pieces t.castSucc) (fun t => cuts t.castSucc) ++
    [cuts (Fin.last (n + 1))]) ++ pieces (Fin.last (n + 2)) = _
  rw [assemble_first]
  simp only [Fin.castSucc_zero, Fin.castSucc_succ, List.append_assoc]

/-- A strict sequence of actual interval endpoints partitions the original
ordered corner list, without a supplied corner decomposition. -/
theorem cornerRange_partition (c : ℕ → ℕ) {r : ℕ} (e : Fin (r + 2) → ℕ)
    (he : StrictMono e) :
    cornerRange c (e 0) (e (Fin.last (r + 1))) =
      assemble r (fun t => cornerRange c (e t.castSucc) (e t.succ))
        (fun t => cornerAt c (e t.succ.castSucc)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let chainPrefix : Fin (r + 2) → ℕ := fun q => e q.castSucc
    have hp : StrictMono chainPrefix := by
      intro a b hab
      exact he (show a.castSucc < b.castSucc from hab)
    have hleft : e 0 < e (Fin.last (r + 1)).castSucc := by
      apply he
      change (0 : ℕ) < r + 1
      omega
    have hright : e (Fin.last (r + 1)).castSucc < e (Fin.last (r + 2)) :=
      he (by simp)
    rw [cornerRange_split c hleft hright]
    have h := ih chainPrefix hp
    dsimp [chainPrefix] at h
    rw [h]
    rfl

end GinibreProducts.Ribbon.OpenChainCornerLists
