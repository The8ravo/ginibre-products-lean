import GinibreProducts.Ribbon.CornerFactors
import Mathlib.Data.List.OfFn

/-! Ordered corner occurrences and splitting at literal interval endpoints. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.OpenChainCornerLists

open CornerFactors

/-- The passage is read from the two literal neighbouring levels. -/
def cornerAt (c : ℕ → ℕ) (p : ℕ) : Corner :=
  ⟨c p,
    if c (p - 1) = c p + 1 ∧ c (p + 1) = c p + 1 then .lower else
      if c p = c (p - 1) + 1 ∧ c p = c (p + 1) + 1 then .upper else .monotone⟩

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

end GinibreProducts.Ribbon.OpenChainCornerLists
