import GinibreProducts.Ribbon.OwnedCornerSeries

/-! Reindex actual corner rows and their literal marks without forgetting data. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.OwnedCornerReindex
noncomputable section
attribute [local instance] Classical.propDecidable

open OwnedCornerSeries

variable {A B I J : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
variable {K : ℕ} [NeZero K]

def fibreEquiv (e : B ≃ A) (owner : A → I) (i : I) :
    OwnerFibre (fun b => owner (e b)) i ≃ OwnerFibre owner i :=
  e.subtypeEquiv fun _ => Iff.rfl

def ownedReindex (e : B ≃ A) (owner : A → I)
    (phase : A → ZMod (2 * K)) (c : A → CornerFactors.Corner) (n : I → ℕ) :
    OwnedContours K owner phase c n ≃
      OwnedContours K (fun b => owner (e b)) (fun b => phase (e b))
        (fun b => c (e b)) n :=
  (Equiv.piCongrLeft
    (fun a => Sigma (CornerContourAtPeaks K (phase a) (c a))) e).symm.subtypeEquiv fun F => by
      constructor
      · intro h i
        exact (Equiv.sum_comp (fibreEquiv e owner i) (fun a => (F a.val).1)).trans (h i)
      · intro h i
        exact (Equiv.sum_comp (fibreEquiv e owner i) (fun a => (F a.val).1)).symm.trans (h i)

/-- This direction merely sends the retained new occurrence to its old index. -/
def sideMarkPullbackEquiv (e : B ≃ A) (owner : A → I)
    (phase : A → ZMod (2 * K)) (c : A → CornerFactors.Corner) (n : I → ℕ)
    (F : OwnedContours K owner phase c n) (i : I) :
    SideMark (ownedReindex e owner phase c n F) i ≃ SideMark F i :=
  Equiv.sigmaCongr (fibreEquiv e owner i) fun _ => Equiv.refl _

def pointedOwnedReindex (e : B ≃ A) (owner : A → I)
    (phase : A → ZMod (2 * K)) (c : A → CornerFactors.Corner)
    (n : I → ℕ) (marked : J → I) :
    PointedOwnedContours K owner phase c n marked ≃
      PointedOwnedContours K (fun b => owner (e b)) (fun b => phase (e b))
        (fun b => c (e b)) n marked :=
  Equiv.sigmaCongr (ownedReindex e owner phase c n) fun F =>
    Equiv.piCongrRight fun j =>
      (sideMarkPullbackEquiv e owner phase c n F (marked j)).symm

end
end GinibreProducts.Ribbon.OwnedCornerReindex
