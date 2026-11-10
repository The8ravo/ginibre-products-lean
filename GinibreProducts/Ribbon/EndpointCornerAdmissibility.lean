import GinibreProducts.Ribbon.EndpointCorner
import GinibreProducts.Ribbon.EndpointColorChoices

set_option autoImplicit false

namespace GinibreProducts.Ribbon.CornerFactors

theorem fromOutward_admissible_of_allowed {K : ℕ} (c : Fin (K + 1)) (a b : Bool)
    (ha : edgeSignAllowed c a) (hb : edgeSignAllowed c b) :
    Admissible K (fromOutward c.val (!a) (!b)) := by
  cases a <;> cases b
  · exact ⟨ha, Nat.le_of_lt_succ c.isLt⟩
  · exact ⟨ha, hb⟩
  · exact ⟨hb, ha⟩
  · exact ha

/-- Two outward edge states with a common source color yield an admissible
retained corner. -/
theorem fromOutward_admissible_of_sourceColors {K : ℕ} {c : Fin (K + 1)}
    {u v : EdgeState K} (hu : u.sourceColor = c) (hv : v.sourceColor = c) :
    Admissible K (fromOutward c.val (!u.2) (!v.2)) := by
  apply fromOutward_admissible_of_allowed
  · simpa only [edgeStateAtColorEquiv_val] using
      (edgeStateAtColorEquiv c ⟨u, hu⟩).property
  · simpa only [edgeStateAtColorEquiv_val] using
      (edgeStateAtColorEquiv c ⟨v, hv⟩).property

end GinibreProducts.Ribbon.CornerFactors

namespace GinibreProducts.Ribbon.VertexPresentation.Data

theorem dartVertex_flag_r1 {Dart : Type} (P : VertexPresentation.Data Dart) (a : P.Flag) :
    P.dartVertex (P.flagMap.r1 a).1 = P.dartVertex a.1 := by
  rcases a with ⟨d, b⟩
  cases b <;> simp [flagMap]

end GinibreProducts.Ribbon.VertexPresentation.Data

namespace GinibreProducts.Ribbon.EdgeSubdivisionColors.EndpointAssignment

/-- The two outward directions at every actual retained corner are admissible. -/
theorem corner_admissible {Dart : Type} {P : VertexPresentation.Data Dart} {K : ℕ}
    (A : EndpointAssignment P K) (a : P.Flag) :
    CornerFactors.Admissible K
      (CornerFactors.fromOutward (A.colors (P.dartVertex a.1)).val
        (!(A.state (P.flagMap.r1 a).1).2) (!(A.state a.1).2)) := by
  apply CornerFactors.fromOutward_admissible_of_sourceColors
    (c := A.colors (P.dartVertex a.1)) (u := A.state (P.flagMap.r1 a).1) (v := A.state a.1)
  · rw [A.source_eq, P.dartVertex_flag_r1]
  · exact A.source_eq a.1

end GinibreProducts.Ribbon.EdgeSubdivisionColors.EndpointAssignment
