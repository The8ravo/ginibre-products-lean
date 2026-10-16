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

/-- Forgetting a point retains exactly its matching and its literal mark. -/
def pointedCornerEquivMark (K : ℕ) [NeZero K] (phase : ZMod (2 * K))
    (c : CornerFactors.Corner) (n : ℕ) :
    PointedCornerContourAtPeaks K phase c n ≃
      Sigma fun T : CornerContourAtPeaks K phase c n => CornerMark K phase c n T := by
  rcases c with ⟨i, p⟩
  cases p with
  | monotone => exact (Equiv.sigmaEquivProd _ _).symm
  | lower => exact (Equiv.sigmaEquivProd _ _).symm
  | upper =>
      cases n with
      | zero =>
          exact {
            toFun := PEmpty.elim
            invFun := fun T => PEmpty.elim T.1
            left_inv := fun T => PEmpty.elim T
            right_inv := fun T => PEmpty.elim T.1 }
      | succ q => exact (Equiv.sigmaEquivProd _ _).symm

def forgetCornerPoint (K : ℕ) [NeZero K] (phase : ZMod (2 * K))
    (c : CornerFactors.Corner) (n : ℕ) (T : PointedCornerContourAtPeaks K phase c n) :
    CornerContourAtPeaks K phase c n :=
  (pointedCornerEquivMark K phase c n T).1

def cornerPointMark (K : ℕ) [NeZero K] (phase : ZMod (2 * K))
    (c : CornerFactors.Corner) (n : ℕ) (T : PointedCornerContourAtPeaks K phase c n) :
    CornerMark K phase c n (forgetCornerPoint K phase c n T) :=
  (pointedCornerEquivMark K phase c n T).2

@[simp] theorem point_forgetCornerPoint (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (n : ℕ)
    (T : PointedCornerContourAtPeaks K phase c n) :
    (pointedCornerEquivMark K phase c n).symm
      ⟨forgetCornerPoint K phase c n T, cornerPointMark K phase c n T⟩ = T :=
  Equiv.symm_apply_apply _ _

/-- Local positions are side starts, with the upper terminal at the length. -/
def cornerMarkPosition (K : ℕ) [NeZero K] (phase : ZMod (2 * K))
    (c : CornerFactors.Corner) (n : ℕ) (T : CornerContourAtPeaks K phase c n)
    (a : CornerMark K phase c n T) : ℕ := by
  rcases c with ⟨i, p⟩
  cases p with
  | monotone => exact a.val.val
  | lower => exact a.val.val
  | upper =>
      cases n with
      | zero => exact PEmpty.elim a
      | succ q => exact (upperPartialCornerPosition K i q a).val

theorem cornerMarkPosition_injective (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (n : ℕ)
    (T : CornerContourAtPeaks K phase c n) :
    Function.Injective (cornerMarkPosition K phase c n T) := by
  rcases c with ⟨i, p⟩
  cases p with
  | monotone =>
      intro a b h
      apply Subtype.ext
      exact Fin.ext h
  | lower =>
      intro a b h
      apply Subtype.ext
      exact Fin.ext h
  | upper =>
      cases n with
      | zero => intro a; exact PEmpty.elim a
      | succ q =>
          intro a b h
          apply upperPartialCornerPosition_injective K i q
          exact Fin.ext h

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

/-- The local pointed formula follows from the actual forget/mark map. -/
theorem natCard_pointedCorner_viaMarks (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (c : CornerFactors.Corner) (n : ℕ)
    (hc : CornerFactors.Admissible K c) :
    Nat.card (PointedCornerContourAtPeaks K phase c n) =
      n * Nat.card (CornerContourAtPeaks K phase c n) := by
  rw [Nat.card_congr (pointedCornerEquivMark K phase c n), Nat.card_sigma]
  calc
    (∑ T : CornerContourAtPeaks K phase c n, Nat.card (CornerMark K phase c n T)) =
        ∑ _T : CornerContourAtPeaks K phase c n, n := by
      apply Finset.sum_congr rfl
      intro T _
      exact natCard_cornerMark K phase c n T hc
    _ = n * Nat.card (CornerContourAtPeaks K phase c n) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]
      exact Nat.mul_comm _ _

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

def ownedDataEquivFibreData (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ) :
    OwnedContours K owner phase c m ≃
      ((b : β) → TotalDatum
        (fun a : OwnerFibre owner b => CornerContourAtPeaks K (phase a.val) (c a.val))
        (m b)) where
  toFun F b := ⟨fun a => F.val a.val, F.property b⟩
  invFun F := ⟨fun a => (F (owner a)).val ⟨a, rfl⟩, by
    intro b
    calc
      (∑ a : OwnerFibre owner b, ((F (owner a.val)).val ⟨a.val, rfl⟩).1) =
          ∑ a : OwnerFibre owner b, ((F b).val a).1 := by
        apply Finset.sum_congr rfl
        intro a _
        rcases a with ⟨a, ha⟩
        cases ha
        rfl
      _ = m b := (F b).property⟩
  left_inv F := by
    apply Subtype.ext
    funext a
    rfl
  right_inv F := by
    funext b
    apply Subtype.ext
    funext a
    rcases a with ⟨a, ha⟩
    cases ha
    rfl

/-- Owner restriction and canonical-owner reconstruction retain all data. -/
def ownedContoursEquivFibres (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ) :
    OwnedContours K owner phase c m ≃ FibreContours K owner phase c m :=
  (ownedDataEquivFibreData K owner phase c m).trans
    (Equiv.piCongrRight fun b =>
      (totalGradeEquivDatum
        (fun a : OwnerFibre owner b => CornerContourAtPeaks K (phase a.val) (c a.val))
        (m b)).symm)

omit [Fintype β] in
@[simp] theorem ownedContoursEquivFibres_grade (K : ℕ) [NeZero K]
    (owner : α → β) (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner)
    (m : β → ℕ) (F : OwnedContours K owner phase c m) (b : β)
    (a : OwnerFibre owner b) :
    ((ownedContoursEquivFibres K owner phase c m F b).1.val a) = (F.val a.val).1 := rfl

omit [Fintype β] in
theorem ownedContoursEquivFibres_contour (K : ℕ) [NeZero K]
    (owner : α → β) (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner)
    (m : β → ℕ) (F : OwnedContours K owner phase c m) (b : β)
    (a : OwnerFibre owner b) :
    HEq ((ownedContoursEquivFibres K owner phase c m F b).2 a) (F.val a.val).2 := HEq.rfl

omit [Fintype β] in
@[simp] theorem ownedContoursEquivFibres_symm_grade (K : ℕ) [NeZero K]
    (owner : α → β) (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner)
    (m : β → ℕ) (F : FibreContours K owner phase c m) (a : α) :
    (((ownedContoursEquivFibres K owner phase c m).symm F).val a).1 =
      (F (owner a)).1.val ⟨a, rfl⟩ := rfl

omit [Fintype β] in
theorem ownedContoursEquivFibres_symm_contour (K : ℕ) [NeZero K]
    (owner : α → β) (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner)
    (m : β → ℕ) (F : FibreContours K owner phase c m) (a : α) :
    HEq (((ownedContoursEquivFibres K owner phase c m).symm F).val a).2
      ((F (owner a)).2 ⟨a, rfl⟩) := HEq.rfl

omit [Fintype β] in
/-- Every actual corner grade is bounded by its owner's prescribed total. -/
theorem ownedGrade_le (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ)
    (F : OwnedContours K owner phase c m) (a : α) :
    (F.val a).1 ≤ m (owner a) := by
  calc
    (F.val a).1 ≤ ∑ x : OwnerFibre owner (owner a), (F.val x.val).1 :=
      Finset.single_le_sum (fun x _ => Nat.zero_le (F.val x.val).1)
        (Finset.mem_univ (⟨a, rfl⟩ : OwnerFibre owner (owner a)))
    _ = _ := F.property (owner a)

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

def sideMarkPosition {K : ℕ} [NeZero K] {owner : α → β}
    {phase : α → ZMod (2 * K)} {c : α → CornerFactors.Corner} {m : β → ℕ}
    (F : OwnedContours K owner phase c m) (b : β) (p : SideMark F b) : ℕ :=
  cornerMarkPosition K (phase p.1.val) (c p.1.val)
    (F.val p.1.val).1 (F.val p.1.val).2 p.2

abbrev FibreMark {K : ℕ} [NeZero K] {owner : α → β}
    {phase : α → ZMod (2 * K)} {c : α → CornerFactors.Corner} {m : β → ℕ}
    (F : FibreContours K owner phase c m) (b : β) :=
  Sigma fun a : OwnerFibre owner b =>
    CornerMark K (phase a.val) (c a.val) ((F b).1.val a) ((F b).2 a)

def fibreMarkPosition {K : ℕ} [NeZero K] {owner : α → β}
    {phase : α → ZMod (2 * K)} {c : α → CornerFactors.Corner} {m : β → ℕ}
    (F : FibreContours K owner phase c m) (b : β) (p : FibreMark F b) : ℕ :=
  cornerMarkPosition K (phase p.1.val) (c p.1.val) ((F b).1.val p.1) ((F b).2 p.1) p.2

/-- Different labels choose independently, even when their marked owners agree. -/
abbrev PointedOwnedContours (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ)
    (markedSide : J → β) :=
  Sigma fun F : OwnedContours K owner phase c m => (j : J) → SideMark F (markedSide j)

abbrev PointedFibreContours (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ)
    (markedSide : J → β) :=
  Sigma fun F : FibreContours K owner phase c m => (j : J) → FibreMark F (markedSide j)

instance pointedOwnedContoursFintype (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ)
    (markedSide : J → β) : Fintype (PointedOwnedContours K owner phase c m markedSide) := by
  unfold PointedOwnedContours
  infer_instance

/-- Reindexing retains the same labelled corner and the same local mark. -/
def pointedOwnedContoursEquivFibres (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ)
    (markedSide : J → β) :
    PointedOwnedContours K owner phase c m markedSide ≃
      PointedFibreContours K owner phase c m markedSide :=
  Equiv.sigmaCongr (ownedContoursEquivFibres K owner phase c m)
    (fun _ => Equiv.piCongrRight fun _ => Equiv.refl _)

omit [Fintype β] [Fintype J] in
@[simp] theorem pointedOwnedContoursEquivFibres_corner (K : ℕ) [NeZero K]
    (owner : α → β) (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner)
    (m : β → ℕ) (markedSide : J → β)
    (F : PointedOwnedContours K owner phase c m markedSide) (j : J) :
    ((pointedOwnedContoursEquivFibres K owner phase c m markedSide F).2 j).1.val =
      (F.2 j).1.val := rfl

omit [Fintype β] [Fintype J] in
@[simp] theorem pointedOwnedContoursEquivFibres_position (K : ℕ) [NeZero K]
    (owner : α → β) (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner)
    (m : β → ℕ) (markedSide : J → β)
    (F : PointedOwnedContours K owner phase c m markedSide) (j : J) :
    fibreMarkPosition (pointedOwnedContoursEquivFibres K owner phase c m markedSide F).1
      (markedSide j) ((pointedOwnedContoursEquivFibres K owner phase c m markedSide F).2 j) =
      sideMarkPosition F.1 (markedSide j) (F.2 j) := rfl

omit [Fintype β] [Fintype J] in
theorem pointedOwnedContoursEquivFibres_symm_corner (K : ℕ) [NeZero K]
    (owner : α → β) (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner)
    (m : β → ℕ) (markedSide : J → β)
    (F : PointedFibreContours K owner phase c m markedSide) (j : J) :
    (((pointedOwnedContoursEquivFibres K owner phase c m markedSide).symm F).2 j).1.val =
      (F.2 j).1.val := by
  have h := congrArg (fun G : PointedFibreContours K owner phase c m markedSide =>
    (G.2 j).1.val)
    ((pointedOwnedContoursEquivFibres K owner phase c m markedSide).apply_symm_apply F)
  simpa only [pointedOwnedContoursEquivFibres_corner] using h

omit [Fintype β] [Fintype J] in
theorem pointedOwnedContoursEquivFibres_symm_position (K : ℕ) [NeZero K]
    (owner : α → β) (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner)
    (m : β → ℕ) (markedSide : J → β)
    (F : PointedFibreContours K owner phase c m markedSide) (j : J) :
    sideMarkPosition ((pointedOwnedContoursEquivFibres K owner phase c m markedSide).symm F).1
      (markedSide j)
      (((pointedOwnedContoursEquivFibres K owner phase c m markedSide).symm F).2 j) =
      fibreMarkPosition F.1 (markedSide j) (F.2 j) := by
  have h := congrArg (fun G : PointedFibreContours K owner phase c m markedSide =>
    fibreMarkPosition G.1 (markedSide j) (G.2 j))
    ((pointedOwnedContoursEquivFibres K owner phase c m markedSide).apply_symm_apply F)
  simpa only [pointedOwnedContoursEquivFibres_position] using h

omit [Fintype β] in
/-- Every mark on a fixed owner belongs to one literal corner occurrence. -/
theorem natCard_sideMark (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ)
    (hc : ∀ a, CornerFactors.Admissible K (c a))
    (F : OwnedContours K owner phase c m) (b : β) : Nat.card (SideMark F b) = m b := by
  rw [Nat.card_sigma]
  calc
    (∑ a : OwnerFibre owner b,
      Nat.card (CornerMark K (phase a.val) (c a.val) (F.val a.val).1 (F.val a.val).2)) =
        ∑ a : OwnerFibre owner b, (F.val a.val).1 := by
      apply Finset.sum_congr rfl
      intro a _
      exact natCard_cornerMark K (phase a.val) (c a.val) _ _ (hc a.val)
    _ = _ := F.property b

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
  apply Finset.prod_congr rfl
  intro b _
  rw [card_totalGrade]
  apply congrArg (coeff (m b))
  apply Finset.prod_congr rfl
  intro a _
  exact corner_gradeSeries K owner phase c hc b a

/-- The marking factor is the total at each labelled owner, independently. -/
theorem natCard_pointedOwnedContours (K : ℕ) [NeZero K] (owner : α → β)
    (phase : α → ZMod (2 * K)) (c : α → CornerFactors.Corner) (m : β → ℕ)
    (markedSide : J → β) (hc : ∀ a, CornerFactors.Admissible K (c a)) :
    Nat.card (PointedOwnedContours K owner phase c m markedSide) =
      (∏ j, m (markedSide j)) *
        ∏ b, coeff (m b) (∏ a : OwnerFibre owner b,
          CornerFactors.sideFactor K X (fussCatalanSeries K) (c a.val)) := by
  rw [Nat.card_sigma]
  calc
    (∑ F : OwnedContours K owner phase c m,
      Nat.card ((j : J) → SideMark F (markedSide j))) =
        ∑ _F : OwnedContours K owner phase c m, (∏ j, m (markedSide j)) := by
      apply Finset.sum_congr rfl
      intro F _
      rw [Nat.card_pi]
      apply Finset.prod_congr rfl
      intro j _
      exact natCard_sideMark K owner phase c m hc F (markedSide j)
    _ = (∏ j, m (markedSide j)) * Nat.card (OwnedContours K owner phase c m) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      exact Nat.mul_comm _ _
    _ = _ := by rw [natCard_ownedContours K owner phase c m hc]

end
end GinibreProducts.Ribbon.OwnedCornerSeries
