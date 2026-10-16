import GinibreProducts.Ribbon.SignedTreeNoncrossing
import GinibreProducts.Ribbon.TraceContourMatching
import GinibreProducts.Ribbon.TraceTreeFibre
import GinibreProducts.Ribbon.WickTreeFaceBound
import GinibreProducts.Series.ContourCounting

/-!
# The actual tree fibre in the connected Ginibre Wick sum

The signed flag map is relabelled by the literal one-trace side coordinates.
Its graph defect is preserved, so the proved generic tree criterion applies
to the original Wick matching.  The resulting equivalence with actual
colored contours identifies the original coefficient with the Fuss--Catalan
count.  No graph acceptance criterion or counting bijection is a hypothesis.
-/

set_option autoImplicit false
open scoped BigOperators

noncomputable section

namespace GinibreProducts.Ribbon

open GinibreProducts.TraceExpansion
open GinibreProducts.Probability
open GinibreProducts.Series
open GinibreProducts.Series.TreeContour

variable (K n : ℕ) [NeZero K] [NeZero n]

/-- The original signed pairing, with each actual side at its cyclic position. -/
def oneTraceCyclicPairing (M : PerfectMatching (OneTraceSlots K n)) :
    SignedPairing (ZMod (2 * K * n)) :=
  (traceSignedPairing K (fun _ : Fin 1 => n) M).relabel (oneTraceSlotEquivZMod K n)

@[simp] theorem oneTraceCyclicPairing_partner_image
    (M : PerfectMatching (OneTraceSlots K n)) (t : OneTraceSlots K n) :
    (oneTraceCyclicPairing K n M).partner (oneTraceSlotEquivZMod K n t) =
      oneTraceSlotEquivZMod K n (M.partner t) :=
  (traceSignedPairing K (fun _ : Fin 1 => n) M).relabel_partner
    (oneTraceSlotEquivZMod K n) t

@[simp] theorem oneTraceCyclicPairing_transpose_image
    (M : PerfectMatching (OneTraceSlots K n)) (t : OneTraceSlots K n) :
    (oneTraceCyclicPairing K n M).transpose (oneTraceSlotEquivZMod K n t) =
      (slotLetter K (fun _ : Fin 1 => n) t).2 :=
  (traceSignedPairing K (fun _ : Fin 1 => n) M).relabel_transpose
    (oneTraceSlotEquivZMod K n) t

/-- Relabel the actual boundary permutation together with the matching. -/
theorem oneTraceNext_permCongr :
    (oneTraceSlotEquivZMod K n).permCongr (traceNext K (fun _ : Fin 1 => n)) =
      SignedPairing.cyclicNext (2 * K * n) := by
  apply Equiv.ext
  intro a
  change oneTraceSlotEquivZMod K n
    (traceNext K (fun _ : Fin 1 => n) ((oneTraceSlotEquivZMod K n).symm a)) = a + 1
  rw [oneTraceSlotEquivZMod_traceNext, Equiv.apply_symm_apply]

/-- Resolve the boundary successor on the actual flag map before taking any
finite incidence counts. -/
def oneTraceCyclicPairingFlagIso (M : PerfectMatching (OneTraceSlots K n)) :
    FlagIso (traceFlagMap K (fun _ : Fin 1 => n) M)
      ((oneTraceCyclicPairing K n M).flagMap
        (SignedPairing.cyclicNext (2 * K * n))) := by
  rw [← oneTraceNext_permCongr K n]
  exact (traceSignedPairing K (fun _ : Fin 1 => n) M).relabelFlagIso
    (oneTraceSlotEquivZMod K n) (traceNext K (fun _ : Fin 1 => n))

/-- The literal flag isomorphism preserves the actual matrix-index defect. -/
theorem oneTraceCyclicPairing_defect (M : PerfectMatching (OneTraceSlots K n)) :
    ((oneTraceCyclicPairing K n M).flagMap
      (SignedPairing.cyclicNext (2 * K * n))).toMultigraph.defect =
        (traceGraph K (fun _ : Fin 1 => n) M).defect :=
  (oneTraceCyclicPairingFlagIso K n M).incidenceEquiv.defect_eq.symm

theorem oneTraceCyclicPairing_conditions_iff
    (M : PerfectMatching (OneTraceSlots K n)) :
    ((∀ a, (oneTraceCyclicPairing K n M).transpose a ≠
        (oneTraceCyclicPairing K n M).transpose
          ((oneTraceCyclicPairing K n M).partner a)) ∧
      (∀ a c, ¬ Crossing a ((oneTraceCyclicPairing K n M).partner a)
        c ((oneTraceCyclicPairing K n M).partner c))) ↔
      OneTraceOpposite K n M ∧ OneTraceNoncrossing K n M := by
  constructor
  · rintro ⟨hsign, hnc⟩
    constructor
    · intro t
      have h := hsign (oneTraceSlotEquivZMod K n t)
      rw [oneTraceCyclicPairing_partner_image,
        oneTraceCyclicPairing_transpose_image, oneTraceCyclicPairing_transpose_image] at h
      exact h
    · intro t u
      simpa only [oneTraceCyclicPairing_partner_image] using
        hnc (oneTraceSlotEquivZMod K n t) (oneTraceSlotEquivZMod K n u)
  · rintro ⟨hsign, hnc⟩
    constructor
    · intro a
      obtain ⟨t, rfl⟩ := (oneTraceSlotEquivZMod K n).surjective a
      rw [oneTraceCyclicPairing_partner_image,
        oneTraceCyclicPairing_transpose_image, oneTraceCyclicPairing_transpose_image]
      exact hsign t
    · intro a c
      obtain ⟨t, rfl⟩ := (oneTraceSlotEquivZMod K n).surjective a
      obtain ⟨u, rfl⟩ := (oneTraceSlotEquivZMod K n).surjective c
      simpa only [oneTraceCyclicPairing_partner_image] using hnc t u

/-- Exact acceptance in the original Wick carrier, including the actual signs. -/
theorem traceGraph_oneTrace_tree_iff_contour_conditions
    (M : PerfectMatching (OneTraceSlots K n)) :
    (traceGraph K (fun _ : Fin 1 => n) M).defect = -1 ↔
      OneTraceOpposite K n M ∧ OneTraceNoncrossing K n M := by
  have h := (oneTraceCyclicPairing K n M).tree_iff_contour_conditions
  rw [oneTraceCyclicPairing_defect] at h
  exact h.trans (oneTraceCyclicPairing_conditions_iff K n M)

/-- Both sides retain exactly the original Wick involution. -/
def oneTraceTreeMatchingEquivContourMatching :
    OneTraceTreeMatching K n ≃ OneTraceContourMatching K n :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun M =>
    and_congr_right fun _ => traceGraph_oneTrace_tree_iff_contour_conditions K n M)

/-- The actual graph tree fibre is the actual colored noncrossing contour class. -/
def oneTraceTreeMatchingEquivContour :
    OneTraceTreeMatching K n ≃ NonemptyGinibreContour K n 0 :=
  (oneTraceTreeMatchingEquivContourMatching K n).trans
    (oneTraceContourMatchingEquiv K n)

/-- The accepted contour retains the partner of every original Wick side. -/
@[simp] theorem oneTraceTreeMatchingEquivContour_partner_image
    (M : OneTraceTreeMatching K n) (t : OneTraceSlots K n) :
    (oneTraceTreeMatchingEquivContour K n M).1.partner
        (oneTraceSlotEquivZMod K n t) =
      oneTraceSlotEquivZMod K n (M.1.partner t) :=
  contourMatchingToGinibreContour_partner_image K n
    (oneTraceTreeMatchingEquivContourMatching K n M) t

/-- The tree coefficient of the original connected Wick sum is Fuss--Catalan. -/
theorem connectedGraphDefectCount_oneTrace_tree :
    connectedGraphDefectCount K (fun _ : Fin 1 => n) (-1) =
      fussCatalanCoefficient K n := by
  rw [connectedGraphDefectCount_oneTrace_eq_card_treeMatching]
  calc
    Nat.card (OneTraceTreeMatching K n) = Nat.card (NonemptyGinibreContour K n 0) :=
      Nat.card_congr (oneTraceTreeMatchingEquivContour K n)
    _ = contourCount K 0 n := by
      have hpos := NeZero.pos n
      cases n with
      | zero => omega
      | succ n =>
          exact Nat.card_eq_fintype_card (α := GinibreContour K 0 (n + 1))
    _ = _ := contourCount_eq_fussCatalanCoefficient K 0 n

theorem connectedGraphDefectCount_oneTrace_tree_closed :
    connectedGraphDefectCount K (fun _ : Fin 1 => n) (-1) =
      Nat.choose ((K + 1) * n) n / (K * n + 1) := by
  rw [connectedGraphDefectCount_oneTrace_tree, fussCatalanCoefficient_closed]

/-- Several positive trace faces have no tree term; the single face has the
original Fuss--Catalan coefficient. -/
theorem connectedGraphDefectCount_tree_formula {s : ℕ} (K : ℕ) [NeZero K]
    (n : Fin s → ℕ) (hs : 0 < s) (hn : ∀ j : Fin s, 0 < n j) :
    connectedGraphDefectCount K n (-1) =
      if s = 1 then fussCatalanCoefficient K (∑ j : Fin s, n j) else 0 := by
  by_cases hsone : s = 1
  · subst s
    letI : NeZero (n 0) := ⟨by have h := hn 0; omega⟩
    rw [oneTracePowers_eq_const n]
    simp only [Fin.sum_univ_one]
    exact connectedGraphDefectCount_oneTrace_tree K (n 0)
  · rw [if_neg hsone]
    exact connectedGraphDefectCount_neg_one_eq_zero_of_two_le K n
      (by omega) (NeZero.pos K) hn

end GinibreProducts.Ribbon
