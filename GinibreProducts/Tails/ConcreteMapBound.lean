import GinibreProducts.Tails.SignedMapEnumeration
import GinibreProducts.Tails.VertexCycles
import GinibreProducts.Tails.PairingCount

/-!
# An unconditional enumeration bound for reduced signed maps

The rotation fiber is the set of permutations with the prescribed number of
actual vertex cycles. The pairing fiber is the set of fixed-point-free
involutions. Hence the two finite-cardinality inputs of the abstract marked
map count can be discharged for the reduced marked class itself.
-/

set_option autoImplicit false

namespace GinibreProducts.Tails

open RelabelAction

/-- Relabeling classes of connected signed vertex presentations with `E`
edges, `V` vertices, minimum vertex degree three, and `s` indexed oriented
face marks. -/
abbrev ReducedSignedMapClasses (E s V : ℕ) :=
  SignedMapClasses
    (reducedMarkedClass (Dart := Fin (2 * E)) (s := s) V)

/-- The rotation quotient in a vertex presentation is exactly the cycle
quotient counted by `cycleCount`. -/
theorem rotationOrbit_card_eq_cycleCount {Dart : Type*} [Finite Dart]
    (P : Ribbon.VertexPresentation.Data Dart) :
    Nat.card P.RotationOrbit = cycleCount P.rotation := by
  rfl

/-- The concrete reduced signed-map class has at most
`(64·4^s)^E E^(h+s)` members when `V+h=E` and a face mark exists. -/
theorem card_reducedSignedMapClasses_le
    (E s V h : ℕ) (hs : 0 < s) (hE : 0 < E) (hEV : V + h = E) :
    Nat.card (ReducedSignedMapClasses E s V) ≤
      (64 * 4 ^ s) ^ E * E ^ (h + s) := by
  classical
  let C : InvariantPredicate (Fin (2 * E)) s := reducedMarkedClass V
  have hconnected : ∀ M, C.valid M → M.presentation.IsConnected := by
    intro M hM
    exact hM.1
  have hrotation_membership : ∀ M : RestrictedData C,
      M.1.presentation.rotation ∈ rotationSet (2 * E) V := by
    intro M
    rw [mem_rotationSet]
    rw [← rotationOrbit_card_eq_cycleCount M.1.presentation]
    exact M.2.2.1
  have hpairing_membership : ∀ M : RestrictedData C,
      M.1.presentation.partner ∈ allPerfectMatchings (2 * E) := by
    intro M
    rw [mem_allPerfectMatchings]
    exact ⟨M.1.presentation.partner_involutive,
      M.1.presentation.partner_free⟩
  have hrotation_count :
      (rotationSet (2 * E) V).card * V.factorial ≤
        4 ^ E * (2 * E).factorial :=
    rotationSet_two_mul_bound E V
  have hpairing_count :
      (allPerfectMatchings (2 * E)).card * E.factorial ≤
        (2 * E).factorial := by
    rw [← card_perfectMatching]
    exact card_perfectMatching_mul_factorial_le_factorial E
  exact card_signedMapClasses_le C
    (rotationSet (2 * E) V) (allPerfectMatchings (2 * E))
    hs hE hEV hconnected hrotation_membership hpairing_membership
    hrotation_count hpairing_count

end GinibreProducts.Tails
