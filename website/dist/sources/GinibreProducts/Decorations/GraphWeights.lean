import GinibreProducts.Decorations.VertexCorners
import GinibreProducts.Ribbon.CornerFactors
import GinibreProducts.Decorations.EndChainMass
import GinibreProducts.Series.CriticalMass
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient

/-! Critical weights of literal retained corners and finite end chains.
The corners are the corner orbits of the actual signed flag map. A twist
does not identify the two darts of a loop or change a retained corner factor.
The definitions here do not assert a global reconstruction correspondence. -/

set_option autoImplicit false
open scoped BigOperators



namespace GinibreProducts.Decorations
noncomputable section
attribute [local instance] Classical.propDecidable
open Ribbon.CornerFactors

/-- Read outward first steps at the two ends of a retained corner.
`true` means decreasing, so two decreasing steps form an upper turn. -/
def retainedCorner (c : ℕ) (a b : Bool) : Corner :=
  ⟨c, if a then (if b then .upper else .monotone)
      else (if b then .monotone else .lower)⟩

/-- The genuine corner-table factor, evaluated at the critical tree mass. -/
def retainedCornerFactor (K c : ℕ) (a b : Bool) : ℝ :=
  sideFactor K (rho K) (tau K) (retainedCorner c a b)

@[simp] theorem retainedCornerFactor_minus_minus (K c : ℕ) :
    retainedCornerFactor K c true true = rho K * tau K ^ (K - c + 1) := by
  simp [retainedCornerFactor, retainedCorner]

@[simp] theorem retainedCornerFactor_plus_plus (K c : ℕ) :
    retainedCornerFactor K c false false = tau K ^ (c + 1) := by
  simp [retainedCornerFactor, retainedCorner]

@[simp] theorem retainedCornerFactor_minus_plus (K c : ℕ) :
    retainedCornerFactor K c true false = tau K := by
  simp [retainedCornerFactor, retainedCorner]

@[simp] theorem retainedCornerFactor_plus_minus (K c : ℕ) :
    retainedCornerFactor K c false true = tau K := by
  simp [retainedCornerFactor, retainedCorner]

/-- Real admissible end choices force exactly the color restrictions in
the literal retained-corner table, including the extreme colors. -/
theorem retainedCorner_admissible {K c : ℕ} (hc : c ≤ K)
    (e f : EndChainData K c) :
    Admissible K (retainedCorner c (endChainIsDecreasing e)
      (endChainIsDecreasing f)) := by
  cases he : endChainIsDecreasing e <;> cases hf : endChainIsDecreasing f
  · have hlt := endChain_increasing_color_lt e he
    simpa [retainedCorner, he, hf, Admissible] using hlt
  · have hlt := endChain_increasing_color_lt e he
    have hpos := endChain_decreasing_color_pos f hf
    simpa [retainedCorner, he, hf, Admissible] using And.intro hpos hlt
  · have hpos := endChain_decreasing_color_pos e he
    have hlt := endChain_increasing_color_lt f hf
    simpa [retainedCorner, he, hf, Admissible] using And.intro hpos hlt
  · have hpos := endChain_decreasing_color_pos e he
    simpa [retainedCorner, he, hf, Admissible] using And.intro hpos hc

/-- The upper-turn entry of the critical retained-corner table follows
from the actual critical tree equation, rather than being postulated. -/
theorem retainedCornerFactor_minus_minus_critical {K c : ℕ}
    (hK : 0 < K) (hc : c ≤ K) :
    retainedCornerFactor K c true true =
      (K : ℝ)⁻¹ * (tau K ^ c)⁻¹ := by
  rw [retainedCornerFactor_minus_minus]
  have ht : tau K ^ c ≠ 0 := pow_ne_zero _ (tau_pos hK).ne'
  apply (mul_left_inj' ht).mp
  calc
    (rho K * tau K ^ (K - c + 1)) * tau K ^ c =
        rho K * tau K ^ (K + 1) := by
      rw [mul_assoc, ← pow_add]
      congr 2
      omega
    _ = (K : ℝ)⁻¹ := by simpa only [one_div] using rho_mul_tau_pow hK
    _ = ((K : ℝ)⁻¹ * (tau K ^ c)⁻¹) * tau K ^ c := by
      rw [mul_assoc, inv_mul_cancel₀ ht, mul_one]

theorem retainedCornerFactor_nonneg {K c : ℕ} (hK : 0 < K) (a b : Bool) :
    0 ≤ retainedCornerFactor K c a b := by
  cases a <;> cases b <;> simp only [retainedCornerFactor_minus_minus,
    retainedCornerFactor_plus_plus, retainedCornerFactor_minus_plus,
    retainedCornerFactor_plus_minus]
  · exact pow_nonneg (tau_pos hK).le _
  · exact (tau_pos hK).le
  · exact (tau_pos hK).le
  · exact mul_nonneg (rho_pos hK).le (pow_nonneg (tau_pos hK).le _)

/-- The local product over literal end chains and literal retained corners
in a specified cyclic incidence order. No color mass is supplied as a field. -/
def localColorWeight {Slot : Type*} [Fintype Slot]
    (K c : ℕ) (next : Equiv.Perm Slot) (ends : Slot → EndChainData K c) : ℝ :=
  (∏ d : Slot, endChainWeight K c (ends d)) *
    ∏ d : Slot, retainedCornerFactor K c
      (endChainIsDecreasing (ends d)) (endChainIsDecreasing (ends (next d)))

def localColorMass {Slot : Type*} [Fintype Slot]
    (K c : ℕ) (next : Equiv.Perm Slot) : ℝ :=
  ∑ ends : Slot → EndChainData K c, localColorWeight K c next ends

/-- Actual vertex-local choices consist of a retained color and one end
chain at each of the vertex's original darts. -/
abbrev LocalDecoration (K : ℕ) (Slot : Type*) :=
  Σ c : Fin (K + 1), Slot → EndChainData K c.val

def localDecorationWeight {Slot : Type*} [Fintype Slot]
    (K : ℕ) (next : Equiv.Perm Slot) (δ : LocalDecoration K Slot) : ℝ :=
  localColorWeight K δ.1.val next δ.2

def localDecorationMass {Slot : Type*} [Fintype Slot]
    (K : ℕ) (next : Equiv.Perm Slot) : ℝ :=
  ∑ δ : LocalDecoration K Slot, localDecorationWeight K next δ

section ActualGraph

variable {Dart : Type*} (P : Ribbon.VertexPresentation.Data Dart)

/-- A finite retained decoration prescribes one color at every actual
vertex orbit and one literal end chain at every original dart. -/
abbrev RetainedDecoration (K : ℕ) :=
  Σ colors : P.RotationOrbit → Fin (K + 1),
    ∀ d : Dart, EndChainData K (colors (P.dartVertex d)).val

/-- The first-step sign belongs to an actual dart, even at a loop. -/
def retainedDecorationSign {K : ℕ} (δ : RetainedDecoration P K) (d : Dart) : Bool :=
  endChainIsDecreasing (δ.2 d)

/-- The end-chain factor at a specified dart. -/
def retainedEndFactor {K : ℕ} (δ : RetainedDecoration P K) (d : Dart) : ℝ :=
  endChainWeight K (δ.1 (P.dartVertex d)).val (δ.2 d)

/-- The retained-corner factor is indexed by a genuine corner orbit of the
signed flag map, rather than merely by its supporting vertex. -/
def actualRetainedCornerFactor {K : ℕ} (δ : RetainedDecoration P K)
    (q : (P.flagMap).Corner) : ℝ :=
  let d := P.cornerEquiv q
  retainedCornerFactor K (δ.1 (P.dartVertex d)).val
    (retainedDecorationSign P δ d) (retainedDecorationSign P δ (P.rotation d))

def retainedGraphWeight [Fintype Dart] [Fintype (P.flagMap).Corner]
    {K : ℕ} (δ : RetainedDecoration P K) : ℝ :=
  (∏ d : Dart, retainedEndFactor P δ d) *
    ∏ q : (P.flagMap).Corner, actualRetainedCornerFactor P δ q

theorem retainedGraphWeight_nonneg [Fintype Dart] [Fintype (P.flagMap).Corner]
    {K : ℕ} (hK : 0 < K) (δ : RetainedDecoration P K) :
    0 ≤ retainedGraphWeight P δ := by
  apply mul_nonneg
  · exact Finset.prod_nonneg fun d _ => endChainWeight_nonneg hK (δ.2 d)
  · exact Finset.prod_nonneg fun q _ =>
      retainedCornerFactor_nonneg hK _ _

/-- Reindexing the actual corner orbits by their ordered dart occurrences
is a theorem about the concrete signed flag map. -/
theorem retainedGraphWeight_eq_dart_products
    [Fintype Dart] [Fintype (P.flagMap).Corner]
    {K : ℕ} (δ : RetainedDecoration P K) :
    retainedGraphWeight P δ =
      (∏ d : Dart, retainedEndFactor P δ d) *
        ∏ d : Dart, retainedCornerFactor K (δ.1 (P.dartVertex d)).val
          (retainedDecorationSign P δ d)
          (retainedDecorationSign P δ (P.rotation d)) := by
  unfold retainedGraphWeight actualRetainedCornerFactor
  congr 1
  exact Equiv.prod_comp P.cornerEquiv
    (fun d : Dart => retainedCornerFactor K (δ.1 (P.dartVertex d)).val
      (retainedDecorationSign P δ d) (retainedDecorationSign P δ (P.rotation d)))

/-- The alternative vertex coordinates use the actual incidence fibers.
The equivalence with `RetainedDecoration` and its weight identity are proved
in `VertexFactorization`; neither is a field of this data type. -/
abbrev VertexDecoration (K : ℕ) :=
  ∀ v : P.RotationOrbit, LocalDecoration K (P.DartsAt v)

end ActualGraph

end
end GinibreProducts.Decorations

