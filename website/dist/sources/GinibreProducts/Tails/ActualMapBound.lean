import GinibreProducts.Tails.ConcreteMapBound
import GinibreProducts.Tails.ActualMapSurjection

/-!
# Enumeration of actual reduced signed maps

Every actual marked flag-map class has a vertex presentation, while the
concrete presentation-orbit count has the factorial label denominator.
Combining the surjection with that count gives the map bound for actual
isomorphism classes. Local vertex directions can cause multiple presentation
classes to represent one actual map; only surjectivity is used.
-/

set_option autoImplicit false

namespace GinibreProducts.Tails

/-- The manuscript's coarse `C_s^E E^(h+s)` estimate holds for genuine
connected reduced signed flag-map isomorphism classes with `s` indexed
oriented face marks. Here one may take the explicit `C_s = 64·4^s`. -/
theorem card_actualMapClasses_le (E s V h : ℕ)
    (hs : 0 < s) (hE : 0 < E) (hEV : V + h = E) :
    Nat.card (Ribbon.ActualMapClass.Classes E s V) ≤
      (64 * 4 ^ s) ^ E * E ^ (h + s) :=
  (ActualMapSurjection.card_actualClasses_le_signedMapClasses
      (E := E) (s := s) (V := V)).trans
    (card_reducedSignedMapClasses_le E s V h hs hE hEV)

end GinibreProducts.Tails
