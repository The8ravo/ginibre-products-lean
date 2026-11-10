import GinibreProducts.Ribbon.CornerFactors

namespace GinibreProducts.Ribbon.CornerFactors

/-- A corner is determined by its color and which incident steps point down
from it. The two directions may be interchanged. -/
def fromOutward (color : ℕ) (left right : Bool) : Corner :=
  ⟨color, if left = right then
    if left then .upper else .lower
  else .monotone⟩

theorem fromOutward_symm (color : ℕ) (left right : Bool) :
    fromOutward color left right = fromOutward color right left := by
  cases left <;> cases right <;> rfl

def fromHeights (a b c : ℕ) : Corner :=
  fromOutward b (decide (a < b)) (decide (c < b))

theorem fromHeights_reverse (a b c : ℕ) :
    fromHeights a b c = fromHeights c b a :=
  fromOutward_symm _ _ _

end GinibreProducts.Ribbon.CornerFactors
