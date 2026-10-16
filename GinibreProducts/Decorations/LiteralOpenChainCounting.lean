import GinibreProducts.Ribbon.BoundaryCornerSeries
import GinibreProducts.Ribbon.OpenChainCornerLists
import GinibreProducts.Series.GradedFiniteBigrades
import GinibreProducts.Limits.LiteralFullSeries
import GinibreProducts.Series.MatrixGeometric
import GinibreProducts.Decorations.LiteralOpenChainCoding
import GinibreProducts.Decorations.LiteralMiddleChainSeries

/-!
# Counts of actual independent open-chain corner forests

Each occurrence retains its two independent grades, phases, and actual
partial contour matchings.  The product formula below is derived from
those finite carriers and the proved local corner-contour enumeration.
-/

set_option autoImplicit false
open scoped BigOperators
universe u

namespace GinibreProducts.Decorations.LiteralOpenChainCounting
noncomputable section
attribute [local instance] Classical.propDecidable

open Ribbon Ribbon.CornerFactors Series.GradedFiniteProducts PowerSeries

variable {α : Type u} [Fintype α] (K : ℕ) [NeZero K]

/-- Two independently chosen actual contours at the same original corner. -/
abbrev CornerForestPair (phase : α → Bool → ZMod (2 * K))
    (c : α → Corner) (a : α) (p q : ℕ) :=
  CornerContourAtPeaks K (phase a false) (c a) p ×
    CornerContourAtPeaks K (phase a true) (c a) q

/-- Independent per-occurrence allocations and actual matching data. -/
abbrev ActualCornerForests (phase : α → Bool → ZMod (2 * K))
    (c : α → Corner) (N M : ℕ) :=
  TotalBigrade (CornerForestPair K phase c) N M

def cornerForestSeriesNat (c : Corner) : BivariateSeries ℕ :=
  bivariateUMap (sideFactor K X (fussCatalanSeries K) c) *
    bivariateVMap (sideFactor K X (fussCatalanSeries K) c)

def cornerForestSeries (c : Corner) : BivariateSeries ℝ :=
  bivariateUMap (sideFactor K X (fussCatalanSeriesOver ℝ K) c) *
    bivariateVMap (sideFactor K X (fussCatalanSeriesOver ℝ K) c)

omit [Fintype α] in

theorem bigradeSeries_cornerForestPair (phase : α → Bool → ZMod (2 * K))
    (c : α → Corner) (a : α) (hc : Admissible K (c a)) :
    bigradeSeries (CornerForestPair K phase c) a = cornerForestSeriesNat K (c a) := by
  apply PowerSeries.ext
  intro p
  apply PowerSeries.ext
  intro q
  change bivariateCoeff p q (bigradeSeries (CornerForestPair K phase c) a) = _
  rw [coeff_bigradeSeries, Nat.card_prod]
  rw [natCard_cornerContourAtPeaks K (phase a false) (c a) p hc,
    natCard_cornerContourAtPeaks K (phase a true) (c a) q hc]
  exact (bivariateCoeff_uMap_mul_vMap _ _ p q).symm

theorem natCard_actualCornerForests (phase : α → Bool → ZMod (2 * K))
    (c : α → Corner) (hc : ∀ a, Admissible K (c a)) (N M : ℕ) :
    Nat.card (ActualCornerForests K phase c N M) =
      bivariateCoeff N M (∏ a, cornerForestSeriesNat K (c a)) := by
  rw [card_totalBigrade]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  exact bigradeSeries_cornerForestPair K phase c a (hc a)

def bivariateNatCast : BivariateSeries ℕ →+* BivariateSeries ℝ :=
  PowerSeries.map (PowerSeries.map (Nat.castRingHom ℝ))

theorem coeff_bivariateNatCast (A : BivariateSeries ℕ) (p q : ℕ) :
    bivariateCoeff p q (bivariateNatCast A) = ((bivariateCoeff p q A : ℕ) : ℝ) := by
  simp only [bivariateNatCast, bivariateCoeff, PowerSeries.coeff_map]
  rfl
omit [NeZero K] in

theorem cast_coeff_sideFactor (c : Corner) (p : ℕ) :
    ((PowerSeries.coeff p (sideFactor K X (fussCatalanSeries K) c) : ℕ) : ℝ) =
      PowerSeries.coeff p (sideFactor K X (fussCatalanSeriesOver ℝ K) c) := by
  have hm : PowerSeries.map (Nat.castRingHom ℝ)
      (sideFactor K X (fussCatalanSeries K) c) =
      sideFactor K X (fussCatalanSeriesOver ℝ K) c := by
    simp only [sideFactor, map_mul, map_pow, PowerSeries.map_X, fussCatalanSeriesOver]
  rw [← hm, PowerSeries.coeff_map]
  rfl

omit [NeZero K] in

theorem bivariateNatCast_cornerForestSeries (c : Corner) :
    bivariateNatCast (cornerForestSeriesNat K c) = cornerForestSeries K c := by
  apply PowerSeries.ext
  intro p
  apply PowerSeries.ext
  intro q
  change bivariateCoeff p q (bivariateNatCast (cornerForestSeriesNat K c)) =
    bivariateCoeff p q (cornerForestSeries K c)
  rw [coeff_bivariateNatCast]
  unfold cornerForestSeriesNat cornerForestSeries
  rw [bivariateCoeff_uMap_mul_vMap, bivariateCoeff_uMap_mul_vMap]
  simp only [Nat.cast_mul, cast_coeff_sideFactor]

theorem cast_natCard_actualCornerForests (phase : α → Bool → ZMod (2 * K))
    (c : α → Corner) (hc : ∀ a, Admissible K (c a)) (N M : ℕ) :
    (Nat.card (ActualCornerForests K phase c N M) : ℝ) =
      bivariateCoeff N M (∏ a, cornerForestSeries K (c a)) := by
  rw [natCard_actualCornerForests K phase c hc]
  rw [← coeff_bivariateNatCast, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  exact bivariateNatCast_cornerForestSeries K (c a)
omit [NeZero K] in

theorem cornerForestSeries_eq_pairFactor (c : Corner) :
    cornerForestSeries K c = pairFactor K bivariateU bivariateV
      (bivariateFussLeft K) (bivariateFussRight K) c := by
  have hu : bivariateUMap (X : PowerSeries ℝ) = bivariateU := by
    simp only [bivariateUMap, PowerSeries.map_X, bivariateU]
  have hv : bivariateVMap (X : PowerSeries ℝ) = bivariateV := rfl
  unfold cornerForestSeries
  rw [pairFactor_eq_two_sides]
  simp only [sideFactor, map_mul, map_pow, hu, hv,
    bivariateFussLeft, bivariateFussRight]

/-- The list index keeps repeated occurrences distinct. -/
theorem cast_natCard_actualCornerForests_list (cs : List Corner)
    (phase : Fin cs.length → Bool → ZMod (2 * K))
    (hc : ∀ c ∈ cs, Admissible K c) (N M : ℕ) :
    (Nat.card (ActualCornerForests K phase (fun a : Fin cs.length => cs[a.val]) N M) : ℝ) =
      bivariateCoeff N M (pieceFactor K bivariateU bivariateV
        (bivariateFussLeft K) (bivariateFussRight K) cs) := by
  rw [cast_natCard_actualCornerForests K phase _
    (fun a => hc _ (List.getElem_mem a.isLt))]
  simp_rw [cornerForestSeries_eq_pairFactor]
  exact congrArg (bivariateCoeff N M) (Fin.prod_univ_fun_getElem cs _)

abbrev ActualSideForests (cs : List Corner)
    (phase : Fin cs.length → ZMod (2 * K)) (N : ℕ) :=
  TotalGrade (fun a : Fin cs.length => CornerContourAtPeaks K (phase a) cs[a.val]) N

theorem natCard_actualSideForests (cs : List Corner)
    (phase : Fin cs.length → ZMod (2 * K))
    (hc : ∀ c ∈ cs, Admissible K c) (N : ℕ) :
    Nat.card (ActualSideForests K cs phase N) =
      coeff N (sidePieceFactor K X (fussCatalanSeries K) cs) := by
  rw [card_totalGrade]
  apply congrArg (coeff N)
  calc
    (∏ a : Fin cs.length,
        gradeSeries (fun a : Fin cs.length => CornerContourAtPeaks K (phase a) cs[a.val]) a) =
        ∏ a : Fin cs.length, sideFactor K X (fussCatalanSeries K) cs[a.val] := by
      apply Finset.prod_congr rfl
      intro a _
      apply PowerSeries.ext
      intro n
      rw [coeff_gradeSeries]
      exact natCard_cornerContourAtPeaks K (phase a) cs[a.val] n
        (hc _ (List.getElem_mem a.isLt))
    _ = sidePieceFactor K X (fussCatalanSeries K) cs :=
      Fin.prod_univ_fun_getElem cs _

theorem cast_natCard_actualSideForests (cs : List Corner)
    (phase : Fin cs.length → ZMod (2 * K))
    (hc : ∀ c ∈ cs, Admissible K c) (N : ℕ) :
    (Nat.card (ActualSideForests K cs phase N) : ℝ) =
      coeff N (sidePieceFactor K X (fussCatalanSeriesOver ℝ K) cs) := by
  rw [natCard_actualSideForests K cs phase hc N]
  have hm : PowerSeries.map (Nat.castRingHom ℝ)
      (sidePieceFactor K X (fussCatalanSeries K) cs) =
      sidePieceFactor K X (fussCatalanSeriesOver ℝ K) cs := by
    simp only [sidePieceFactor, map_list_prod, List.map_map, Function.comp_def,
      sideFactor, map_mul, map_pow, PowerSeries.map_X, fussCatalanSeriesOver]
    rfl
  rw [← hm, PowerSeries.coeff_map]
  rfl

theorem upperIndicator_le_grade (ph : ZMod (2 * K)) (c : Corner) (n : ℕ)
    (T : CornerContourAtPeaks K ph c n) : upperIndicator c ≤ n := by
  rcases c with ⟨i, passage⟩
  cases passage with
  | monotone => exact Nat.zero_le n
  | lower => exact Nat.zero_le n
  | upper =>
      cases n with
      | zero => exact PEmpty.elim T
      | succ n => exact Nat.succ_le_succ (Nat.zero_le n)

theorem upperCount_le_actualSideGrade (cs : List Corner)
    (phase : Fin cs.length → ZMod (2 * K)) (N : ℕ)
    (F : ActualSideForests K cs phase N) : upperCount cs ≤ N := by
  calc
    upperCount cs = ∑ a : Fin cs.length, upperIndicator cs[a.val] :=
      (Fin.sum_univ_fun_getElem cs upperIndicator).symm
    _ ≤ ∑ a : Fin cs.length, F.1.val a := by
      apply Finset.sum_le_sum
      intro a _
      exact upperIndicator_le_grade K (phase a) cs[a.val] (F.1.val a) (F.2 a)
    _ = N := F.1.property

abbrev ActualTwoSideForests (cs0 cs1 : List Corner)
    (phase0 : Fin cs0.length → ZMod (2 * K))
    (phase1 : Fin cs1.length → ZMod (2 * K)) (N M : ℕ) :=
  ActualSideForests K cs0 phase0 N × ActualSideForests K cs1 phase1 M

theorem cast_natCard_actualTwoSideForests (cs0 cs1 : List Corner)
    (phase0 : Fin cs0.length → ZMod (2 * K))
    (phase1 : Fin cs1.length → ZMod (2 * K))
    (hc0 : ∀ c ∈ cs0, Admissible K c) (hc1 : ∀ c ∈ cs1, Admissible K c)
    (N M : ℕ) :
    (Nat.card (ActualTwoSideForests K cs0 cs1 phase0 phase1 N M) : ℝ) =
      bivariateCoeff N M
        (bivariateUMap (sidePieceFactor K X (fussCatalanSeriesOver ℝ K) cs0) *
          bivariateVMap (sidePieceFactor K X (fussCatalanSeriesOver ℝ K) cs1)) := by
  rw [Nat.card_prod, Nat.cast_mul,
    cast_natCard_actualSideForests K cs0 phase0 hc0 N,
    cast_natCard_actualSideForests K cs1 phase1 hc1 M]
  exact (bivariateCoeff_uMap_mul_vMap _ _ N M).symm

section ListProducts

variable {R : Type*} [CommSemiring R]
omit [NeZero K] in

theorem pieceFactor_append (u v f g : R) (cs ds : List Corner) :
    pieceFactor K u v f g (cs ++ ds) =
      pieceFactor K u v f g cs * pieceFactor K u v f g ds := by
  simp only [pieceFactor, List.map_append, List.prod_append]
omit [NeZero K] in

theorem sidePieceFactor_append (z f : R) (cs ds : List Corner) :
    sidePieceFactor K z f (cs ++ ds) =
      sidePieceFactor K z f cs * sidePieceFactor K z f ds := by
  simp only [sidePieceFactor, List.map_append, List.prod_append]
omit [NeZero K] in

theorem pieceFactor_singleton (u v f g : R) (c : Corner) :
    pieceFactor K u v f g [c] = pairFactor K u v f g c := by
  simp only [pieceFactor, List.map_singleton, List.prod_singleton]

omit [NeZero K] in

theorem pieceFactor_assemble (u v f g : R) (n : ℕ) :
    ∀ (pieces : Fin (n + 1) → List Corner) (cuts : Fin n → Corner),
      pieceFactor K u v f g (OpenChainCornerLists.assemble n pieces cuts) =
        (∏ t, pieceFactor K u v f g (pieces t)) *
          ∏ t, pairFactor K u v f g (cuts t) := by
  induction n with
  | zero => intro pieces cuts; simp [OpenChainCornerLists.assemble]
  | succ n ih =>
      intro pieces cuts
      simp only [OpenChainCornerLists.assemble, pieceFactor_append,
        pieceFactor_singleton, ih, Fin.prod_univ_castSucc]
      ring

theorem sum_pi_prod_mul {I : Type*} [Fintype I]
    {U : I → Type*} [∀ i, Fintype (U i)] (f : ∀ i, U i → R) (z : R) :
    (∑ p : ∀ i, U i, (∏ i, f i (p i)) * z) =
      (∏ i, ∑ q : U i, f i q) * z := by
  rw [← Finset.sum_mul]
  exact congrArg (fun x : R => x * z) (Fintype.prod_sum f).symm

end ListProducts

omit [NeZero K] in

theorem pairedSideSeries_eq_pieceFactor (cs : List Corner) :
    bivariateUMap (sidePieceFactor K X (fussCatalanSeriesOver ℝ K) cs) *
        bivariateVMap (sidePieceFactor K X (fussCatalanSeriesOver ℝ K) cs) =
      pieceFactor K bivariateU bivariateV
        (bivariateFussLeft K) (bivariateFussRight K) cs := by
  induction cs with
  | nil => simp [sidePieceFactor, pieceFactor]
  | cons c cs ih =>
      have hs : sidePieceFactor K (X : PowerSeries ℝ) (fussCatalanSeriesOver ℝ K) (c :: cs) =
          sideFactor K X (fussCatalanSeriesOver ℝ K) c *
            sidePieceFactor K X (fussCatalanSeriesOver ℝ K) cs := rfl
      have hp : pieceFactor K (bivariateU : BivariateSeries ℝ) bivariateV
          (bivariateFussLeft K) (bivariateFussRight K) (c :: cs) =
          pairFactor K bivariateU bivariateV (bivariateFussLeft K) (bivariateFussRight K) c *
            pieceFactor K bivariateU bivariateV (bivariateFussLeft K) (bivariateFussRight K) cs := rfl
      rw [hs, map_mul, map_mul, hp, ← ih, ← cornerForestSeries_eq_pairFactor]
      unfold cornerForestSeries
      ring



def sigmaCutoffEquiv (T : ℕ → Type*) (N : ℕ)
    (h : ∀ n, T n → n < N + 1) :
    (Σ n : ℕ, T n) ≃ (Σ n : Fin (N + 1), T n.val) where
  toFun x := ⟨⟨x.1, h x.1 x.2⟩, x.2⟩
  invFun x := ⟨x.1.val, x.2⟩
  left_inv x := rfl
  right_inv x := by rcases x with ⟨⟨n, hn⟩, t⟩; rfl

theorem cast_natCard_sigma_cutoff (T : ℕ → Type*) [∀ n, Finite (T n)]
    (N : ℕ) (h : ∀ n, T n → n < N + 1) :
    (Nat.card (Σ n : ℕ, T n) : ℝ) =
      ∑ n : Fin (N + 1), (Nat.card (T n.val) : ℝ) := by
  rw [Nat.card_congr (sigmaCutoffEquiv T N h), Nat.card_sigma, Nat.cast_sum]



def openChainForestList {i j : Fin K} (before after : Bool → List Corner)
    (d : LiteralMiddleChain K i j) (side : Bool) : List Corner :=
  before side ++ d.corners ++ after side

abbrev OpenChainPhases (i j : Fin K) (before after : Bool → List Corner) :=
  (d : LiteralMiddleChain K i j) → (side : Bool) →
    Fin (openChainForestList K before after d side).length → ZMod (2 * K)

/-- A fixed middle retains every actual contour at every ordered occurrence. -/
abbrev ActualFixedMiddleForests {i j : Fin K} (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after) (d : LiteralMiddleChain K i j)
    (N M : ℕ) :=
  ActualTwoSideForests K (openChainForestList K before after d false)
    (openChainForestList K before after d true) (phase d false) (phase d true) N M

theorem actualFixedMiddleForests_finite {i j : Fin K} (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after) (d : LiteralMiddleChain K i j)
    (N M : ℕ) : Finite (ActualFixedMiddleForests K before after phase d N M) := by
  infer_instance
omit [NeZero K] in

theorem openChainForestList_admissible {i j : Fin K} (before after : Bool → List Corner)
    (hb : ∀ s c, c ∈ before s → Admissible K c)
    (ha : ∀ s c, c ∈ after s → Admissible K c) (d : LiteralMiddleChain K i j) :
    ∀ s c, c ∈ openChainForestList K before after d s → Admissible K c := by
  intro s c h
  simp only [openChainForestList, List.mem_append] at h
  rcases h with (h | h) | h
  · exact hb s c h
  · exact d.corners_admissible c h
  · exact ha s c h

def openChainPrefix (before after : Bool → List Corner) : BivariateSeries ℝ :=
  bivariateUMap (sidePieceFactor K X (fussCatalanSeriesOver ℝ K) (before false) *
      sidePieceFactor K X (fussCatalanSeriesOver ℝ K) (after false)) *
    bivariateVMap (sidePieceFactor K X (fussCatalanSeriesOver ℝ K) (before true) *
      sidePieceFactor K X (fussCatalanSeriesOver ℝ K) (after true))

omit [NeZero K] in

theorem openChainForest_series {i j : Fin K} (before after : Bool → List Corner)
    (d : LiteralMiddleChain K i j) :
    bivariateUMap (sidePieceFactor K X (fussCatalanSeriesOver ℝ K)
        (openChainForestList K before after d false)) *
      bivariateVMap (sidePieceFactor K X (fussCatalanSeriesOver ℝ K)
        (openChainForestList K before after d true)) =
      openChainPrefix K before after * pieceFactor K bivariateU bivariateV
        (bivariateFussLeft K) (bivariateFussRight K) d.corners := by
  rw [← pairedSideSeries_eq_pieceFactor K d.corners]
  unfold openChainPrefix openChainForestList
  simp only [sidePieceFactor_append, map_mul]
  ring

theorem cast_natCard_actualFixedMiddleForests {i j : Fin K} (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after)
    (hb : ∀ s c, c ∈ before s → Admissible K c)
    (ha : ∀ s c, c ∈ after s → Admissible K c) (d : LiteralMiddleChain K i j)
    (N M : ℕ) :
    (Nat.card (ActualFixedMiddleForests K before after phase d N M) : ℝ) =
      bivariateCoeff N M (openChainPrefix K before after *
        pieceFactor K bivariateU bivariateV (bivariateFussLeft K) (bivariateFussRight K) d.corners) := by
  rw [cast_natCard_actualTwoSideForests K
    (openChainForestList K before after d false) (openChainForestList K before after d true)
    (phase d false) (phase d true)
    (openChainForestList_admissible K before after hb ha d false)
    (openChainForestList_admissible K before after hb ha d true) N M]
  exact congrArg (bivariateCoeff N M) (openChainForest_series K before after d)

theorem actualFixedMiddleForests_turn_bound {i j : Fin K} (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after) (d : LiteralMiddleChain K i j)
    (N M : ℕ) (F : ActualFixedMiddleForests K before after phase d N M) :
    d.turns + 1 ≤ N ∧ d.turns + 1 ≤ M := by
  have h0 := upperCount_le_actualSideGrade K (openChainForestList K before after d false)
    (phase d false) N F.1
  have h1 := upperCount_le_actualSideGrade K (openChainForestList K before after d true)
    (phase d true) M F.2
  simp only [openChainForestList, upperCount_append, LiteralMiddleChain.upperCount_corners] at h0 h1
  constructor <;> omega

def literalDirectCornerList (d : LiteralDirectEdgeData K) (side : Bool) : List Corner :=
  directSideCorners (d.sideData (!side))

abbrev LiteralDirectPhases (d : LiteralDirectEdgeData K) :=
  (side : Bool) → Fin (literalDirectCornerList K d side).length → ZMod (2 * K)

abbrev LiteralDirectForests (d : LiteralDirectEdgeData K)
    (phase : LiteralDirectPhases K d) (N M : ℕ) :=
  ActualTwoSideForests K (literalDirectCornerList K d false) (literalDirectCornerList K d true)
    (phase false) (phase true) N M

abbrev literalDirectForests (d : LiteralDirectEdgeData K)
    (phase : LiteralDirectPhases K d) (N M : ℕ) := LiteralDirectForests K d phase N M

theorem literalDirectForests_finite (d : LiteralDirectEdgeData K)
    (phase : LiteralDirectPhases K d) (N M : ℕ) :
    Finite (LiteralDirectForests K d phase N M) := by infer_instance
omit [NeZero K] in

theorem literalDirectCornerList_admissible (d : LiteralDirectEdgeData K)
    (hc0 : Admissible K d.corner0.corner) (hc1 : Admissible K d.corner1.corner) :
    ∀ side c, c ∈ literalDirectCornerList K d side → Admissible K c := by
  intro side c h
  change c ∈ directWordCorners d.word ++ [directSideRetainedCorner (d.sideData (!side))] at h
  rcases List.mem_append.mp h with h | h
  · exact directWordCorners_admissible d.word c h
  · have he : c = directSideRetainedCorner (d.sideData (!side)) := List.mem_singleton.mp h
    subst c
    cases side with
    | false => exact hc0
    | true => exact hc1

omit [NeZero K] in

theorem literalDirectCornerSeries_eq (d : LiteralDirectEdgeData K) (side : Bool) :
    sidePieceFactor K X (fussCatalanSeriesOver ℝ K) (literalDirectCornerList K d side) =
      directSideSeries (d.sideData (!side)) := by
  unfold literalDirectCornerList directSideSeries directSideFactor directSideCorners
  rw [sidePieceFactor_append]
  simp only [sidePieceFactor, List.map_singleton, List.prod_singleton]

/-- The two genuine independent direct-word forest carriers have the exact
coefficient of the literal direct edge series. -/
theorem cast_natCard_literalDirectForests (d : LiteralDirectEdgeData K)
    (phase : LiteralDirectPhases K d)
    (hc0 : Admissible K d.corner0.corner) (hc1 : Admissible K d.corner1.corner)
    (N M : ℕ) :
    (Nat.card (LiteralDirectForests K d phase N M) : ℝ) = bivariateCoeff N M d.series := by
  rw [cast_natCard_actualTwoSideForests K (literalDirectCornerList K d false)
    (literalDirectCornerList K d true) (phase false) (phase true)
    (literalDirectCornerList_admissible K d hc0 hc1 false)
    (literalDirectCornerList_admissible K d hc0 hc1 true) N M]
  rw [literalDirectCornerSeries_eq, literalDirectCornerSeries_eq]
  rfl


/-- The left outward end keeps its complete literal ordered list. -/
def literalBlockBefore (d : LiteralBlockEdgeData K) (_side : Bool) : List Corner :=
  endChainCorners d.leftEnd

/-- The right outward end is read in reverse, followed by this side's retained corner. -/
def literalBlockAfter (d : LiteralBlockEdgeData K) (side : Bool) : List Corner :=
  (endChainCorners d.rightEnd).reverse ++ [(d.sideCorner (!side)).corner]

abbrev LiteralBlockPhases (d : LiteralBlockEdgeData K) :=
  OpenChainPhases K
    (endChainTerminalFin (Nat.le_of_lt_succ d.leftColor.isLt) d.leftEnd)
    (endChainTerminalFin (Nat.le_of_lt_succ d.rightColor.isLt) d.rightEnd)
    (literalBlockBefore K d) (literalBlockAfter K d)

abbrev literalBlockFixedForests (d : LiteralBlockEdgeData K)
    (phase : LiteralBlockPhases K d)
    (middle : LiteralMiddleChain K
      (endChainTerminalFin (Nat.le_of_lt_succ d.leftColor.isLt) d.leftEnd)
      (endChainTerminalFin (Nat.le_of_lt_succ d.rightColor.isLt) d.rightEnd))
    (N M : ℕ) :=
  ActualFixedMiddleForests K (literalBlockBefore K d) (literalBlockAfter K d)
    phase middle N M

/-- No cutoff is built into this carrier: all literal middles are retained. -/
abbrev literalBlockFullForests (d : LiteralBlockEdgeData K)
    (phase : LiteralBlockPhases K d) (N M : ℕ) :=
  Sigma fun middle : LiteralMiddleChain K
    (endChainTerminalFin (Nat.le_of_lt_succ d.leftColor.isLt) d.leftEnd)
    (endChainTerminalFin (Nat.le_of_lt_succ d.rightColor.isLt) d.rightEnd) =>
      literalBlockFixedForests K d phase middle N M
omit [NeZero K] in

theorem literalBlockBefore_admissible (d : LiteralBlockEdgeData K) :
    ∀ side c, c ∈ literalBlockBefore K d side → Admissible K c := by
  intro side c h
  exact endChainCorners_admissible (Nat.le_of_lt_succ d.leftColor.isLt) d.leftEnd c h
omit [NeZero K] in

theorem literalBlockAfter_admissible (d : LiteralBlockEdgeData K)
    (hc0 : Admissible K d.corner0.corner) (hc1 : Admissible K d.corner1.corner) :
    ∀ side c, c ∈ literalBlockAfter K d side → Admissible K c := by
  intro side c h
  change c ∈ (endChainCorners d.rightEnd).reverse ++ [(d.sideCorner (!side)).corner] at h
  rcases List.mem_append.mp h with h | h
  · exact endChainCorners_admissible (Nat.le_of_lt_succ d.rightColor.isLt) d.rightEnd c
      (List.mem_reverse.mp h)
  · have he : c = (d.sideCorner (!side)).corner := List.mem_singleton.mp h
    subst c
    cases side with
    | false => exact hc0
    | true => exact hc1
omit [NeZero K] in

theorem sidePieceFactor_reverse {R : Type*} [CommMonoid R] (z f : R) (cs : List Corner) :
    sidePieceFactor K z f cs.reverse = sidePieceFactor K z f cs := by
  simp only [sidePieceFactor, List.map_reverse, List.prod_reverse]
omit [NeZero K] in

theorem literalBlockPrefix_eq (d : LiteralBlockEdgeData K) :
    openChainPrefix K (literalBlockBefore K d) (literalBlockAfter K d) =
      bivariateUMap (d.sidePrefix true X (fussCatalanSeriesOver ℝ K)) *
        bivariateVMap (d.sidePrefix false X (fussCatalanSeriesOver ℝ K)) := by
  unfold openChainPrefix literalBlockBefore literalBlockAfter LiteralBlockEdgeData.sidePrefix
  simp only [sidePieceFactor, List.map_append, List.prod_append,
    List.map_reverse, List.prod_reverse, List.map_singleton, List.prod_singleton,
    Bool.not_false, Bool.not_true,
    LiteralRetainedCorner.factor]
  simp only [mul_assoc]

theorem cast_natCard_literalBlockFixedForests (d : LiteralBlockEdgeData K)
    (phase : LiteralBlockPhases K d)
    (hc0 : Admissible K d.corner0.corner) (hc1 : Admissible K d.corner1.corner)
    (middle : LiteralMiddleChain K
      (endChainTerminalFin (Nat.le_of_lt_succ d.leftColor.isLt) d.leftEnd)
      (endChainTerminalFin (Nat.le_of_lt_succ d.rightColor.isLt) d.rightEnd))
    (N M : ℕ) :
    (Nat.card (literalBlockFixedForests K d phase middle N M) : ℝ) =
      bivariateCoeff N M
        ((bivariateUMap (d.sidePrefix true X (fussCatalanSeriesOver ℝ K)) *
          bivariateVMap (d.sidePrefix false X (fussCatalanSeriesOver ℝ K))) *
          pieceFactor K bivariateU bivariateV
            (bivariateFussLeft K) (bivariateFussRight K) middle.corners) := by
  rw [cast_natCard_actualFixedMiddleForests K (literalBlockBefore K d) (literalBlockAfter K d)
    phase (literalBlockBefore_admissible K d) (literalBlockAfter_admissible K d hc0 hc1)
    middle N M, literalBlockPrefix_eq]


abbrev OpenChainAt {i j : Fin K} (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after) (N M n : ℕ) :=
  Sigma fun q : LiteralMiddleChainSeries.MiddleChoices K i j n =>
    ActualFixedMiddleForests K before after phase (LiteralMiddleChainSeries.middleOfChoice q) N M

/-- All actual middles and all their actual independent side forests. -/
abbrev ActualOpenChainForests {i j : Fin K} (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after) (N M : ℕ) :=
  Sigma (OpenChainAt K before after phase N M)

def middleForestCoordinatesEquiv {i j : Fin K} (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after) (N M : ℕ) :
    (Σ d : LiteralMiddleChain K i j, ActualFixedMiddleForests K before after phase d N M) ≃
      ActualOpenChainForests K before after phase N M where
  toFun x := by
    rcases x with ⟨⟨n, w, u⟩, F⟩
    exact ⟨n, ⟨w, u⟩, F⟩
  invFun x := ⟨LiteralMiddleChainSeries.middleOfChoice x.2.1, x.2.2⟩
  left_inv x := by rcases x with ⟨⟨n, w, u⟩, F⟩; rfl
  right_inv x := by rcases x with ⟨n, ⟨w, u⟩, F⟩; rfl

theorem openChainAt_turn_bound {i j : Fin K} (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after) (N M n : ℕ)
    (x : OpenChainAt K before after phase N M n) : n < N + 1 := by
  have h := (actualFixedMiddleForests_turn_bound K before after phase
    (LiteralMiddleChainSeries.middleOfChoice x.1) N M x.2).1
  change n + 1 ≤ N at h
  omega

def actualOpenChainCutoffEquiv {i j : Fin K} (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after) (N M : ℕ) :
    ActualOpenChainForests K before after phase N M ≃
      (Σ n : Fin (N + 1), OpenChainAt K before after phase N M n.val) :=
  sigmaCutoffEquiv (fun n => OpenChainAt K before after phase N M n) N
    (fun n x => openChainAt_turn_bound K before after phase N M n x)

instance finiteActualOpenChainForests {i j : Fin K} (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after) (N M : ℕ) :
    Finite (ActualOpenChainForests K before after phase N M) :=
  Finite.of_equiv (Σ n : Fin (N + 1), OpenChainAt K before after phase N M n.val)
    (actualOpenChainCutoffEquiv K before after phase N M).symm

noncomputable instance fintypeActualOpenChainForests {i j : Fin K}
    (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after) (N M : ℕ) :
    Fintype (ActualOpenChainForests K before after phase N M) := Fintype.ofFinite _

theorem finite_middleForestFamily {i j : Fin K} (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after) (N M : ℕ) :
    Finite (Σ d : LiteralMiddleChain K i j, ActualFixedMiddleForests K before after phase d N M) :=
  Finite.of_equiv (ActualOpenChainForests K before after phase N M)
    (middleForestCoordinatesEquiv K before after phase N M).symm

theorem cast_natCard_openChainAt {i j : Fin K} (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after)
    (hb : ∀ s c, c ∈ before s → Admissible K c)
    (ha : ∀ s c, c ∈ after s → Admissible K c) (N M n : ℕ) :
    (Nat.card (OpenChainAt K before after phase N M n) : ℝ) =
      bivariateCoeff N M (openChainPrefix K before after *
        ∑ q : LiteralMiddleChainSeries.MiddleChoices K i j n,
          pieceFactor K bivariateU bivariateV (bivariateFussLeft K) (bivariateFussRight K)
            (LiteralMiddleChainSeries.middleOfChoice q).corners) := by
  rw [Nat.card_sigma, Nat.cast_sum]
  calc
    (∑ q : LiteralMiddleChainSeries.MiddleChoices K i j n,
        (Nat.card (ActualFixedMiddleForests K before after phase
          (LiteralMiddleChainSeries.middleOfChoice q) N M) : ℝ)) =
        ∑ q : LiteralMiddleChainSeries.MiddleChoices K i j n,
          bivariateCoeff N M (openChainPrefix K before after *
            pieceFactor K bivariateU bivariateV (bivariateFussLeft K) (bivariateFussRight K)
              (LiteralMiddleChainSeries.middleOfChoice q).corners) := by
      apply Finset.sum_congr rfl
      intro q _
      exact cast_natCard_actualFixedMiddleForests K before after phase hb ha _ N M
    _ = _ := by simp only [Finset.mul_sum, bivariateCoeff, map_sum]

/-- The full chain coefficient counts the actual finite graded support,
although the set of ungraded middle chains is unbounded. -/
theorem cast_natCard_actualOpenChainForests {i j : Fin K} (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after)
    (hb : ∀ s c, c ∈ before s → Admissible K c)
    (ha : ∀ s c, c ∈ after s → Admissible K c) (N M : ℕ) :
    (Nat.card (ActualOpenChainForests K before after phase N M) : ℝ) =
      bivariateCoeff N M (openChainPrefix K before after *
        bivariateFussChain K (lowerColorChainEquiv K i) (lowerColorChainEquiv K j)) := by
  calc
    (Nat.card (ActualOpenChainForests K before after phase N M) : ℝ) =
        ∑ n : Fin (N + 1), (Nat.card (OpenChainAt K before after phase N M n.val) : ℝ) :=
      cast_natCard_sigma_cutoff (fun n => OpenChainAt K before after phase N M n) N
        (fun n x => openChainAt_turn_bound K before after phase N M n x)
    _ = ∑ n : Fin (N + 1), bivariateCoeff N M (openChainPrefix K before after *
        ∑ q : LiteralMiddleChainSeries.MiddleChoices K i j n.val,
          pieceFactor K bivariateU bivariateV (bivariateFussLeft K) (bivariateFussRight K)
            (LiteralMiddleChainSeries.middleOfChoice q).corners) := by
      apply Finset.sum_congr rfl
      intro n _
      exact cast_natCard_openChainAt K before after phase hb ha N M n.val
    _ = _ := (LiteralMiddleChainSeries.bivariateCoeff_prefix_fussChain K N M i j
      (openChainPrefix K before after)).symm

theorem cast_natCard_middleForestFamily {i j : Fin K} (before after : Bool → List Corner)
    (phase : OpenChainPhases K i j before after)
    (hb : ∀ s c, c ∈ before s → Admissible K c)
    (ha : ∀ s c, c ∈ after s → Admissible K c) (N M : ℕ) :
    (Nat.card (Σ d : LiteralMiddleChain K i j,
      ActualFixedMiddleForests K before after phase d N M) : ℝ) =
      bivariateCoeff N M (openChainPrefix K before after *
        bivariateFussChain K (lowerColorChainEquiv K i) (lowerColorChainEquiv K j)) := by
  rw [Nat.card_congr (middleForestCoordinatesEquiv K before after phase N M)]
  exact cast_natCard_actualOpenChainForests K before after phase hb ha N M


instance finiteLiteralBlockFullForests (d : LiteralBlockEdgeData K)
    (phase : LiteralBlockPhases K d) (N M : ℕ) :
    Finite (literalBlockFullForests K d phase N M) :=
  finite_middleForestFamily K (literalBlockBefore K d) (literalBlockAfter K d) phase N M

noncomputable instance fintypeLiteralBlockFullForests (d : LiteralBlockEdgeData K)
    (phase : LiteralBlockPhases K d) (N M : ℕ) :
    Fintype (literalBlockFullForests K d phase N M) := Fintype.ofFinite _

/-- The full literal block series counts actual end, middle and retained-corner forests. -/
theorem cast_natCard_literalBlockFullForests (d : LiteralBlockEdgeData K)
    (phase : LiteralBlockPhases K d)
    (hc0 : Admissible K d.corner0.corner) (hc1 : Admissible K d.corner1.corner)
    (N M : ℕ) :
    (Nat.card (literalBlockFullForests K d phase N M) : ℝ) =
      bivariateCoeff N M d.fullSeries := by
  rw [cast_natCard_middleForestFamily K (literalBlockBefore K d) (literalBlockAfter K d)
    phase (literalBlockBefore_admissible K d) (literalBlockAfter_admissible K d hc0 hc1) N M,
    literalBlockPrefix_eq]
  rfl

section GraphEdgeCounts

variable {Dart : Type} [Fintype Dart] (P : Ribbon.VertexPresentation.Data Dart)
    [Fintype P.RotationOrbit] [Fintype P.Pair] [Fintype P.flagMap.Corner]
    (cornerOwner : P.Pair × Bool ≃ Dart)
omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.Pair] [Fintype P.flagMap.Corner] in

theorem cast_natCard_graphLiteralBlockFullForests
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) (e : P.Pair)
    (q : BlockData K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)))
    (phase : LiteralBlockPhases K (graphLiteralBlock P cornerOwner colors sign e q))
    (hc0 : Admissible K (graphLiteralCorner P colors sign (cornerOwner (e, false))).corner)
    (hc1 : Admissible K (graphLiteralCorner P colors sign (cornerOwner (e, true))).corner)
    (N M : ℕ) :
    (Nat.card (literalBlockFullForests K (graphLiteralBlock P cornerOwner colors sign e q)
      phase N M) : ℝ) =
        bivariateCoeff N M (graphLiteralFullEdgeSeries P cornerOwner colors sign e false q) :=
  cast_natCard_literalBlockFullForests K _ phase hc0 hc1 N M
omit [Fintype Dart] [Fintype P.RotationOrbit] [Fintype P.Pair] [Fintype P.flagMap.Corner] in

theorem cast_natCard_graphLiteralDirectForests
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Bool) (e : P.Pair)
    (q : DirectChainData K (mixedGraphEndpointColor P colors e false)
      (mixedGraphEndpointColor P colors e true)
      (sign (P.pairEndpoint e false)) (sign (P.pairEndpoint e true)))
    (phase : LiteralDirectPhases K (graphLiteralDirect P cornerOwner colors sign e q))
    (hc0 : Admissible K (graphLiteralCorner P colors sign (cornerOwner (e, false))).corner)
    (hc1 : Admissible K (graphLiteralCorner P colors sign (cornerOwner (e, true))).corner)
    (N M : ℕ) :
    (Nat.card (LiteralDirectForests K (graphLiteralDirect P cornerOwner colors sign e q)
      phase N M) : ℝ) =
        bivariateCoeff N M (graphLiteralFullEdgeSeries P cornerOwner colors sign e true q) :=
  cast_natCard_literalDirectForests K _ phase hc0 hc1 N M

end GraphEdgeCounts

end
end GinibreProducts.Decorations.LiteralOpenChainCounting
