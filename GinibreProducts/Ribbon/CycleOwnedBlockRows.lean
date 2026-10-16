import GinibreProducts.Ribbon.CycleRootedBlockMarks

/-! The one- and two-face owners give exactly the actual graded block carriers. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.CycleOwnedBlockRows
noncomputable section
attribute [local instance] Classical.propDecidable

open CycleBlockContourCounting CycleRootedBlockMarks OwnedCornerSeries

variable {K r : ℕ} [NeZero K]

def oneOwner {A : Type*} (_a : A) : Fin 1 := 0

def twoOwner {A : Type*} (a : A × Bool) : Fin 2 := finTwoEquiv.symm a.2

def oneFibreEquiv (A : Type*) : OwnerFibre (@oneOwner A) 0 ≃ A :=
  Equiv.subtypeUnivEquiv fun _ => rfl

def boolFibreEquiv (A : Type*) (c : Bool) :
    OwnerFibre (@twoOwner A) (finTwoEquiv.symm c) ≃ A where
  toFun a := a.val.1
  invFun a := ⟨(a, c), rfl⟩
  left_inv a := by
    apply Subtype.ext
    exact Prod.ext rfl (finTwoEquiv.symm.injective a.property).symm
  right_inv _ := rfl

private theorem sum_fibre_via_equiv {A I D : Type*} [Fintype A] [Fintype D]
    (owner : A → I) (i : I) (e : OwnerFibre owner i ≃ D) (f : A → ℕ) :
    (∑ a : OwnerFibre owner i, f a.val) = ∑ d, f (e.symm d).val :=
  (Equiv.sum_comp e.symm (fun a : OwnerFibre owner i => f a.val)).symm

def oneOwnedEquiv (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n : ℕ) :
    OwnedContours K oneOwner (fun a : CornerOccurrence B × Bool => phase a.1 a.2)
      (fun a : CornerOccurrence B × Bool => corner B a.1) (fun _ => n) ≃
      OneFaceAt B phase n where
  toFun F := ⟨⟨fun a => (F.val a).1, by
    exact (sum_fibre_via_equiv oneOwner 0 (oneFibreEquiv (CornerOccurrence B × Bool))
      (fun a => (F.val a).1)).symm.trans (F.property 0)⟩, fun a => (F.val a).2⟩
  invFun T := ⟨fun a => ⟨T.1.val a, T.2 a⟩, by
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact (sum_fibre_via_equiv oneOwner 0 (oneFibreEquiv (CornerOccurrence B × Bool))
      (fun a => T.1.val a)).trans T.1.property⟩
  left_inv F := by
    apply Subtype.ext
    funext a
    cases F.val a
    rfl
  right_inv T := by rcases T with ⟨⟨d, hd⟩, T⟩; rfl

def oneMarkEquiv (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n : ℕ)
    (F : OwnedContours K oneOwner (fun a : CornerOccurrence B × Bool => phase a.1 a.2)
      (fun a : CornerOccurrence B × Bool => corner B a.1) (fun _ => n)) :
    SideMark F 0 ≃ OneFaceMark B phase (oneOwnedEquiv B phase n F) :=
  Equiv.sigmaCongr (oneFibreEquiv (CornerOccurrence B × Bool)) fun _ => Equiv.refl _

def pointedOneOwnedEquiv (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n : ℕ) :
    PointedOwnedContours K oneOwner (fun a : CornerOccurrence B × Bool => phase a.1 a.2)
      (fun a : CornerOccurrence B × Bool => corner B a.1) (fun _ => n) id ≃
      PointedOneFaceAt B phase n :=
  Equiv.sigmaCongr (oneOwnedEquiv B phase n) fun F =>
    (Equiv.piUnique (fun j : Fin 1 => SideMark F j)).trans (oneMarkEquiv B phase n F)

private def twoRows (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) {n m : ℕ}
    (T : TwoFaceAt B phase n m) (a : CornerOccurrence B × Bool) :
    Sigma (CornerContourAtPeaks K (phase a.1 a.2) (corner B a.1)) := by
  rcases a with ⟨q, c⟩
  cases c with
  | false => exact ⟨T.1.val q, (T.2.2 q).1⟩
  | true => exact ⟨T.2.1.val q, (T.2.2 q).2⟩

def twoOwnedEquiv (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n m : ℕ) :
    OwnedContours K twoOwner (fun a : CornerOccurrence B × Bool => phase a.1 a.2)
      (fun a : CornerOccurrence B × Bool => corner B a.1) ![n, m] ≃
      TwoFaceAt B phase n m where
  toFun F := ⟨⟨fun q => (F.val (q, false)).1, by
    exact (sum_fibre_via_equiv twoOwner 0 (boolFibreEquiv (CornerOccurrence B) false)
      (fun a => (F.val a).1)).symm.trans (F.property 0)⟩,
      ⟨⟨fun q => (F.val (q, true)).1, by
        exact (sum_fibre_via_equiv twoOwner 1 (boolFibreEquiv (CornerOccurrence B) true)
          (fun a => (F.val a).1)).symm.trans (F.property 1)⟩,
        fun q => ((F.val (q, false)).2, (F.val (q, true)).2)⟩⟩
  invFun T := ⟨twoRows B phase T, by
    intro b
    by_cases hb : b.val = 0
    · have he : b = 0 := Fin.ext hb
      subst b
      rw [sum_fibre_via_equiv twoOwner 0 (boolFibreEquiv (CornerOccurrence B) false)
        (fun a => (twoRows B phase T a).1)]
      exact T.1.property
    · have he : b = 1 := Fin.ext (by have h := b.isLt; omega)
      subst b
      rw [sum_fibre_via_equiv twoOwner 1 (boolFibreEquiv (CornerOccurrence B) true)
        (fun a => (twoRows B phase T a).1)]
      exact T.2.1.property⟩
  left_inv F := by
    apply Subtype.ext
    funext a
    rcases a with ⟨q, c⟩
    cases c with
    | false =>
        change (⟨(F.val (q, false)).1, (F.val (q, false)).2⟩ :
          Sigma (CornerContourAtPeaks K (phase q false) (corner B q))) = F.val (q, false)
        cases F.val (q, false)
        rfl
    | true =>
        change (⟨(F.val (q, true)).1, (F.val (q, true)).2⟩ :
          Sigma (CornerContourAtPeaks K (phase q true) (corner B q))) = F.val (q, true)
        cases F.val (q, true)
        rfl
  right_inv T := by rcases T with ⟨⟨d, hd⟩, ⟨⟨e, he⟩, T⟩⟩; rfl

def twoLeftMarkEquiv (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n m : ℕ)
    (F : OwnedContours K twoOwner (fun a : CornerOccurrence B × Bool => phase a.1 a.2)
      (fun a : CornerOccurrence B × Bool => corner B a.1) ![n, m]) :
    SideMark F 0 ≃ TwoFaceLeftMark B phase (twoOwnedEquiv B phase n m F) :=
  Equiv.sigmaCongr (boolFibreEquiv (CornerOccurrence B) false) fun a => by
    rcases a with ⟨⟨q, c⟩, h⟩
    have hc : c = false := finTwoEquiv.symm.injective h
    subst c
    exact Equiv.refl _

def twoRightMarkEquiv (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n m : ℕ)
    (F : OwnedContours K twoOwner (fun a : CornerOccurrence B × Bool => phase a.1 a.2)
      (fun a : CornerOccurrence B × Bool => corner B a.1) ![n, m]) :
    SideMark F 1 ≃ TwoFaceRightMark B phase (twoOwnedEquiv B phase n m F) :=
  Equiv.sigmaCongr (boolFibreEquiv (CornerOccurrence B) true) fun a => by
    rcases a with ⟨⟨q, c⟩, h⟩
    have hc : c = true := finTwoEquiv.symm.injective h
    subst c
    exact Equiv.refl _

def pointedTwoOwnedEquiv (B : RootedBlockData K r)
    (phase : CornerOccurrence B → Bool → ZMod (2 * K)) (n m : ℕ) :
    PointedOwnedContours K twoOwner (fun a : CornerOccurrence B × Bool => phase a.1 a.2)
      (fun a : CornerOccurrence B × Bool => corner B a.1) ![n, m] id ≃
      PointedTwoFaceAt B phase n m :=
  Equiv.sigmaCongr (twoOwnedEquiv B phase n m) fun F =>
    (piFinTwoEquiv (fun j => SideMark F j)).trans
      (Equiv.prodCongr (twoLeftMarkEquiv B phase n m F) (twoRightMarkEquiv B phase n m F))

end
end GinibreProducts.Ribbon.CycleOwnedBlockRows
