import GinibreProducts.Ribbon.BoundaryCornerSeries
import GinibreProducts.Series.GradedFiniteProducts

/-!
# Actual corner contours grouped by their owners

An object retains each corner's grade and matching.  Grouping by an owner
only changes the dependent-product index.  A labelled point retains its
corner and its literal local mark, including an upper terminal occurrence.
The marking factor is the prescribed total at that owner.
-/

set_option autoImplicit false
open scoped BigOperators

universe u v w

namespace GinibreProducts.Ribbon.OwnedCornerSeries
noncomputable section
attribute [local instance] Classical.propDecidable

open Series.TreeContour Series.GradedFiniteProducts PowerSeries

/-- The actual local peak occurrences of an unpointed corner contour. -/
def CornerMark (K : ℕ) [NeZero K] (phase : ZMod (2 * K))
    (c : CornerFactors.Corner) (n : ℕ) (_T : CornerContourAtPeaks K phase c n) : Type :=
  match c.passage with
  | .monotone => FullColorKMark K phase n
  | .lower => PartialColorKMark K ((2 * K - c.color : ℕ) : ZMod (2 * K))
      (2 * c.color + 2 * K * n)
  | .upper => match n with
    | 0 => PEmpty
    | q + 1 => UpperPartialCorner K c.color q

instance cornerMarkFintype (K : ℕ) [NeZero K] (phase : ZMod (2 * K))
    (c : CornerFactors.Corner) (n : ℕ) (T : CornerContourAtPeaks K phase c n) :
    Fintype (CornerMark K phase c n T) := by
  rcases c with ⟨i, p⟩
  cases p with
  | monotone => unfold CornerMark; infer_instance
  | lower => unfold CornerMark; infer_instance
  | upper => cases n <;> unfold CornerMark <;> infer_instance

/-- The mark count is derived for each actual unpointed matching. -/
theorem natCard_cornerMark (K : ℕ) [NeZero K] (phase : ZMod (2 * K))
    (c : CornerFactors.Corner) (n : ℕ) (T : CornerContourAtPeaks K phase c n)
    (hc : CornerFactors.Admissible K c) :
    Nat.card (CornerMark K phase c n T) = n := by
  rcases c with ⟨i, p⟩
  cases p with
  | monotone =>
      simpa only [CornerMark, ← Nat.card_eq_fintype_card] using
        card_fullColorKMark K phase n
  | lower =>
      simpa only [CornerMark, ← Nat.card_eq_fintype_card] using
        card_lowerPartialContour_marks K i n hc T
  | upper =>
      cases n with
      | zero => simp [CornerMark]
      | succ q =>
          simpa only [CornerMark, ← Nat.card_eq_fintype_card] using
            card_upperPartialContour_marks K i q hc.1 hc.2 T

/-- The same total-grade data with the grade stored next to each factor. -/
abbrev TotalDatum {A : Type u} [Fintype A] (T : A → ℕ → Type) (N : ℕ) :=
  {D : (a : A) → Sigma (T a) // (∑ a, (D a).1) = N}

def totalGradeEquivDatum {A : Type u} [Fintype A] (T : A → ℕ → Type) (N : ℕ) :
    TotalGrade T N ≃ TotalDatum T N where
  toFun F := ⟨fun a => ⟨F.1.val a, F.2 a⟩, F.1.property⟩
  invFun F := ⟨⟨fun a => (F.val a).1, F.property⟩, fun a => (F.val a).2⟩
  left_inv F := by rcases F with ⟨⟨d, hd⟩, T⟩; rfl
  right_inv F := by
    apply Subtype.ext
    funext a
    cases F.val a
    rfl

variable {α : Type u} {β : Type v} {J : Type w}
    [Fintype α] [Fintype β] [Fintype J]

abbrev OwnerFibre (owner : α → β) (b : β) := {a : α // owner a = b}

/-- Each original corner retains its grade and its actual contour. -/
abbrev OwnedContours (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ) :=
  {D : (a : α) → Sigma (CornerContourAtPeaks K (phase a) (c a)) //
    ∀ b, (∑ a : OwnerFibre owner b, (D a.val).1) = m b}

abbrev FibreContours (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ) :=
  (b : β) → TotalGrade
    (fun a : OwnerFibre owner b => CornerContourAtPeaks K (phase a.val) (c a.val)) (m b)

private def ownedDataEquivFibreData (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ) :
    OwnedContours K owner phase c m ≃
      ((b : β) → TotalDatum
        (fun a : OwnerFibre owner b => CornerContourAtPeaks K (phase a.val) (c a.val))
        (m b)) := by
  let regroup : ((a : α) → Sigma (CornerContourAtPeaks K (phase a) (c a))) ≃
      ((b : β) → (a : OwnerFibre owner b) →
        Sigma (CornerContourAtPeaks K (phase a.val) (c a.val))) :=
    Equiv.piCongrFiberwise (f := owner) (fun _ => Equiv.refl _)
  let graded : OwnedContours K owner phase c m ≃
      {G : (b : β) → (a : OwnerFibre owner b) →
        Sigma (CornerContourAtPeaks K (phase a.val) (c a.val)) //
        ∀ b, (∑ a : OwnerFibre owner b, (G b a).1) = m b} :=
    Equiv.subtypeEquiv regroup (fun _ => Iff.rfl)
  exact graded.trans (Equiv.subtypePiEquivPi (p := fun b (G : (a : OwnerFibre owner b) →
    Sigma (CornerContourAtPeaks K (phase a.val) (c a.val))) => (∑ a, (G a).1) = m b))

/-- Owner restriction and canonical-owner reconstruction retain all data. -/
def ownedContoursEquivFibres (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ) :
    OwnedContours K owner phase c m ≃ FibreContours K owner phase c m :=
  (ownedDataEquivFibreData K owner phase c m).trans
    (Equiv.piCongrRight fun b =>
      (totalGradeEquivDatum
        (fun a : OwnerFibre owner b => CornerContourAtPeaks K (phase a.val) (c a.val))
        (m b)).symm)

instance finiteOwnedContours (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ) :
    Finite (OwnedContours K owner phase c m) :=
  Finite.of_injective (ownedContoursEquivFibres K owner phase c m)
    (ownedContoursEquivFibres K owner phase c m).injective

instance ownedContoursFintype (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ) :
    Fintype (OwnedContours K owner phase c m) := Fintype.ofFinite _

/-- One mark stores its original corner index and its literal local occurrence. -/
abbrev SideMark {K : ℕ} [NeZero K] {owner : α → β}
    {phase : α → ZMod (2 * K)} {c : α → CornerFactors.Corner} {m : β → ℕ}
    (F : OwnedContours K owner phase c m) (b : β) :=
  Sigma fun a : OwnerFibre owner b =>
    CornerMark K (phase a.val) (c a.val) (F.val a.val).1 (F.val a.val).2

instance sideMarkFintype {K : ℕ} [NeZero K] {owner : α → β}
    {phase : α → ZMod (2 * K)} {c : α → CornerFactors.Corner} {m : β → ℕ}
    (F : OwnedContours K owner phase c m) (b : β) : Fintype (SideMark F b) := by
  unfold SideMark
  infer_instance

/-- Different labels choose independently, even when their marked owners agree. -/
abbrev PointedOwnedContours (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ)
    (markedSide : J → β) :=
  Sigma fun F : OwnedContours K owner phase c m => (j : J) → SideMark F (markedSide j)

instance pointedOwnedContoursFintype (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ)
    (markedSide : J → β) : Fintype (PointedOwnedContours K owner phase c m markedSide) := by
  unfold PointedOwnedContours
  infer_instance

omit [Fintype β] in
/-- Every mark on a fixed owner belongs to one literal corner occurrence. -/
theorem natCard_sideMark (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ)
    (hc : ∀ a, CornerFactors.Admissible K (c a))
    (F : OwnedContours K owner phase c m) (b : β) : Nat.card (SideMark F b) = m b := by
  rw [Nat.card_sigma]
  exact (Finset.sum_congr rfl (fun a _ =>
    natCard_cornerMark K (phase a.val) (c a.val) _ _ (hc a.val))).trans (F.property b)

omit [Fintype β] in
omit [Fintype α] in
/-- The corner series is identified from its actual unpointed carriers. -/
theorem corner_gradeSeries (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner)
    (hc : ∀ a, CornerFactors.Admissible K (c a)) (b : β) (a : OwnerFibre owner b) :
    gradeSeries
      (fun x : OwnerFibre owner b => CornerContourAtPeaks K (phase x.val) (c x.val)) a =
      CornerFactors.sideFactor K X (fussCatalanSeries K) (c a.val) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_gradeSeries]
  exact natCard_cornerContourAtPeaks K (phase a.val) (c a.val) n (hc a.val)

theorem natCard_ownedContours (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ)
    (hc : ∀ a, CornerFactors.Admissible K (c a)) :
    Nat.card (OwnedContours K owner phase c m) =
      ∏ b, coeff (m b) (∏ a : OwnerFibre owner b,
        CornerFactors.sideFactor K X (fussCatalanSeries K) (c a.val)) := by
  rw [Nat.card_congr (ownedContoursEquivFibres K owner phase c m), Nat.card_pi]
  simp_rw [card_totalGrade, corner_gradeSeries K owner phase c hc]

/-- The marking factor is the total at each labelled owner, independently. -/
theorem natCard_pointedOwnedContours (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ)
    (markedSide : J → β) (hc : ∀ a, CornerFactors.Admissible K (c a)) :
    Nat.card (PointedOwnedContours K owner phase c m markedSide) =
      (∏ j, m (markedSide j)) *
        ∏ b, coeff (m b) (∏ a : OwnerFibre owner b,
          CornerFactors.sideFactor K X (fussCatalanSeries K) (c a.val)) := by
  rw [Nat.card_sigma]
  simp_rw [Nat.card_pi, natCard_sideMark K owner phase c m hc]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    natCard_ownedContours K owner phase c m hc, Nat.mul_comm]
  simp only [Nat.cast_id]

end
end GinibreProducts.Ribbon.OwnedCornerSeries
