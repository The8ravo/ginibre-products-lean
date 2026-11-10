import GinibreProducts.Ribbon.TraceWeight
import GinibreProducts.Ribbon.TraceConnected
import GinibreProducts.Main.ProfileComparison
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Preimage

/-!
# Finite defect truncation of actual connected trace cumulants

The coefficients in this module count the actual compatible connected Wick
matchings.  A cutoff retains the tree and cycle sectors and positive defects
`1 ≤ h ≤ H`; its exact remainder is the actual finite image with `H < h`.
The algebraic identities require positive dimension, factor count, and trace
powers.  The comparison theorems explicitly assume fixed-defect comparison,
bounds, and uniformly small tails.  They assert no unproved graph estimate
and require no infinite limiting profile or continuity of such a profile.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter

namespace GinibreProducts
noncomputable section

namespace Cumulants

open MeasureTheory

section

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ]

private theorem sup_map_blocks (f : ι ↪ κ) (A : Finset (Finset ι)) :
    (A.map (Finset.mapEmbedding f).toEmbedding).sup id = (A.sup id).map f := by
  rw [Finset.sup_map]
  exact (Finset.apply_sup_eq_sup_comp (s := A) (f := id) (fun B : Finset ι => B.map f)
    (fun B C => Finset.map_union (f := f) B C) (Finset.map_empty f)).symm

private theorem supIndep_map_blocks (f : ι ↪ κ) (A : Finset (Finset ι)) :
    (A.map (Finset.mapEmbedding f).toEmbedding).SupIndep id ↔ A.SupIndep id := by
  rw [Finset.supIndep_map, Finset.supIndep_iff_pairwiseDisjoint,
    Finset.supIndep_iff_pairwiseDisjoint]
  change (∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → a ≠ b → Disjoint (a.map f) (b.map f)) ↔
    (∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → a ≠ b → Disjoint a b)
  simp only [Finset.disjoint_map]

private def finpartitionMapEquiv (f : ι ↪ κ) (t : Finset ι) :
    Finpartition t ≃ Finpartition (t.map f) := by
  let map := (Finset.mapEmbedding f).toEmbedding
  have map_bot (A : Finset (Finset ι)) : ⊥ ∈ A.map map ↔ ⊥ ∈ A := by
    change (∅ : Finset κ) ∈ A.map map ↔ (∅ : Finset ι) ∈ A
    rw [← Finset.map_empty f]
    exact Finset.mem_map' map (s := A) (a := ∅)
  let transport (P : Finpartition t) : Finpartition (t.map f) :=
    ⟨P.parts.map map, (supIndep_map_blocks f P.parts).mpr P.supIndep,
      (sup_map_blocks f P.parts).trans (congrArg (Finset.map f) P.sup_parts),
      P.bot_notMem ∘ (map_bot _).mp⟩
  refine Equiv.ofBijective transport ⟨fun P Q h =>
    Finpartition.ext (Finset.map_injective map (congrArg Finpartition.parts h)), ?_⟩
  intro Q
  have hsub : Q.parts ⊆ t.powerset.map map := by
    intro B hB
    obtain ⟨C, hC, rfl⟩ := Finset.subset_map_iff.mp (Q.le hB)
    exact Finset.mem_map_of_mem map (Finset.mem_powerset.mpr hC)
  obtain ⟨A, _, hA⟩ := Finset.subset_map_iff.mp hsub
  refine ⟨⟨A, (supIndep_map_blocks f A).mp (hA ▸ Q.supIndep), ?_,
    fun h => Q.bot_notMem (hA ▸ (map_bot _).mpr h)⟩, Finpartition.ext hA.symm⟩
  exact Finset.map_injective f ((sup_map_blocks f A).symm.trans (hA ▸ Q.sup_parts))

/-- Relabeling the faces relabels each block in the partition sum. -/
private theorem partitionSum_map [CommSemiring R] (w : Finset κ → R)
    (f : ι ↪ κ) (t : Finset ι) :
    partitionSum (fun B => w (B.map f)) t = partitionSum w (t.map f) := by
  unfold partitionSum
  apply Fintype.sum_equiv (finpartitionMapEquiv f t)
  intro P
  exact (Finset.prod_map P.parts (Finset.mapEmbedding f).toEmbedding w).symm

end

private theorem traceSubsetMoment_map {r s : ℕ} (N K : ℕ) (n : Fin s → ℕ)
    (f : Fin r ↪ Fin s) (t : Finset (Fin r)) :
    traceSubsetMoment N K (fun a => n (f a)) t = traceSubsetMoment N K n (t.map f) := by
  unfold traceSubsetMoment
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    exact (Finset.prod_coe_sort t (fun j => normalizedTrace N K (n (f j)) ω)).trans
      ((Finset.prod_map t f (fun j => normalizedTrace N K (n j) ω)).symm.trans
        (Finset.prod_coe_sort (t.map f) (fun j => normalizedTrace N K (n j) ω)).symm)

/-- The connected weight for a selected block is the connected weight of its enumeration. -/
theorem traceConnectedSum_subset_relabeling {s : ℕ} (N K : ℕ)
    (n : Fin s → ℕ) (B : Finset (Fin s)) (e : Fin B.card ≃ B)
    (hB : B.Nonempty) :
    traceConnectedSum N K n B =
      traceConnectedSum N K (fun a => n (e a).1) Finset.univ := by
  classical
  let f : Fin B.card ↪ Fin s := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
  have hmap : Finset.univ.map f = B := by
    dsimp only [f]
    rw [← Finset.map_map, Finset.map_univ_equiv, Finset.univ_eq_attach, Finset.attach_map_val]
  have hfull : (Finset.univ : Finset (Fin B.card)).Nonempty :=
    Finset.map_nonempty.mp (hmap.symm ▸ hB)
  let w (t : Finset (Fin B.card)) := traceConnectedSum N K n (t.map f)
  have hw : SatisfiesMomentCumulantRelation (traceSubsetMoment N K (fun a => n (f a))) w := by
    intro t
    rw [traceSubsetMoment_map, traceSubsetMoment_eq_partitionSum]
    exact (partitionSum_map (traceConnectedSum N K n) f t).symm
  have h := momentCumulant_unique_nonempty hw
    (traceSubsetMoment_eq_partitionSum N K (fun a => n (f a))) Finset.univ hfull
  have hf : (fun a => n (f a)) = (fun a => n (e a).1) := by
    funext a
    rfl
  simpa only [w, hmap, hf] using h

end Cumulants

/-- The exact finite partition identity for the model's mixed trace moment. -/
theorem mixedTraceMoment_eq_partitionSum {s : ℕ}
    (N K : ℕ) (n : Fin s → ℕ) :
    mixedTraceMoment N K n =
      Cumulants.partitionSum (Cumulants.traceConnectedSum N K n) Finset.univ := by
  exact (Cumulants.traceSubsetMoment_univ_eq_mixedTraceMoment N K n).symm.trans
    (Cumulants.traceSubsetMoment_eq_partitionSum N K n Finset.univ)

namespace DefectTruncation

open Ribbon UniformAssembly

/-- One exact normalized graph-defect sector of the actual connected cumulant. -/
def defectTerm {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) (h : ℤ) : ℝ :=
  (lambda K)⁻¹ ^ (∑ j, n j) *
    ((connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h))

/-- The exact normalized contribution from all defects through `H`. -/
def lowCutoff {s : ℕ} (H N K : ℕ) (n : Fin s → ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc (-1 : ℤ) (H : ℤ), defectTerm N K n h

/-- The literal remaining finite defect image.  The threshold is strict. -/
def imageTail {s : ℕ} (H N K : ℕ) (n : Fin s → ℕ) : ℝ :=
  (lambda K)⁻¹ ^ (∑ j, n j) *
    ∑ h ∈ (connectedGraphDefectImage K n).filter (fun h => (H : ℤ) < h),
      (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h)

theorem defectTerm_nonneg {s : ℕ} (N K : ℕ) (n : Fin s → ℕ) (h : ℤ)
    (hK : 0 < K) : 0 ≤ defectTerm N K n h := by
  exact mul_nonneg (pow_nonneg (rho_pos hK).le _)
    (mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (Nat.cast_nonneg N) _))

theorem imageTail_nonneg {s : ℕ} (H N K : ℕ) (n : Fin s → ℕ)
    (hK : 0 < K) : 0 ≤ imageTail H N K n := by
  simp only [imageTail, Finset.mul_sum]
  exact Finset.sum_nonneg fun h _ => defectTerm_nonneg N K n h hK

/-- The same strict tail may be supplied by an estimate starting at `H + 1`. -/
theorem imageTail_eq_ge_succ {s : ℕ} (H N K : ℕ) (n : Fin s → ℕ) :
    imageTail H N K n =
      (lambda K)⁻¹ ^ (∑ j, n j) *
        ∑ h ∈ (connectedGraphDefectImage K n).filter
            (fun h => ((H + 1 : ℕ) : ℤ) ≤ h),
          (connectedGraphDefectCount K n h : ℝ) * (N : ℝ) ^ (-h) := by
  simp only [imageTail, Nat.cast_add, Nat.cast_one, Int.add_one_le_iff]

/-- Split the exact grouped Wick sum at `H`, filling in absent defects by zero. -/
theorem traceConnectedSum_eq_lowCutoff_add_imageTail {s : ℕ}
    (H N K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hN : 0 < N) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    Cumulants.traceConnectedSum N K n Finset.univ =
      lowCutoff H N K n + imageTail H N K n := by
  let S := connectedGraphDefectImage K n
  let F := defectTerm N K n
  have hfill : (∑ h ∈ S.filter (fun h => h ≤ (H : ℤ)), F h) =
      ∑ h ∈ Finset.Icc (-1 : ℤ) (H : ℤ), F h := by
    apply Finset.sum_subset
    · intro h hh
      obtain ⟨him, hle⟩ := Finset.mem_filter.mp hh
      refine Finset.mem_Icc.mpr ⟨?_, hle⟩
      change h ∈ connectedGraphDefectImage K n at him
      unfold connectedGraphDefectImage at him
      obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp him
      exact traceGraph_defect_ge_neg_one_of_traceMatchingConnected K n M.1.1 hs
        (traceWordLength_pos_of_pos K n hK hn) M.1.2
    · intro h hh hnot
      have hzero : connectedGraphDefectCount K n h = 0 := Nat.eq_zero_of_not_pos fun hpos =>
        hnot (Finset.mem_filter.mpr
          ⟨(connectedGraphDefectCount_pos_iff_mem_image K n h).mp hpos, (Finset.mem_Icc.mp hh).2⟩)
      simp [F, defectTerm, hzero]
  have hu : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  rw [← Cumulants.jointCumulant_traceSubsetMoment_eq_connectedSum N K n Finset.univ hu,
    jointCumulant_eq_grouped_graph_defect_sum N K n hs hN hK hn]
  unfold lowCutoff imageTail
  simp only [Finset.mul_sum]
  change (∑ h ∈ S, F h) = (∑ h ∈ Finset.Icc (-1 : ℤ) (H : ℤ), F h) +
    ∑ h ∈ S.filter (fun h => (H : ℤ) < h), F h
  rw [← Finset.sum_filter_add_sum_filter_not S (fun h => h ≤ (H : ℤ)) F, hfill]
  simp only [not_le]

theorem norm_traceConnectedSum_sub_lowCutoff {s : ℕ}
    (H N K : ℕ) (n : Fin s → ℕ)
    (hs : 0 < s) (hN : 0 < N) (hK : 0 < K) (hn : ∀ j, 0 < n j) :
    ‖Cumulants.traceConnectedSum N K n Finset.univ - lowCutoff H N K n‖ =
      imageTail H N K n := by
  rw [traceConnectedSum_eq_lowCutoff_add_imageTail H N K n hs hN hK hn,
    add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg (imageTail_nonneg H N K n hK)]

/-! The remaining declarations are explicitly conditional analytic assembly. -/

/-- Eventual uniform smallness of the actual image tails for every sufficiently
large fixed cutoff.  The dimension threshold may depend on the cutoff. -/
def UniformImageTails (K : ℕ → ℕ) (s : ℕ) (ε M : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ H₀ : ℕ, ∀ H ≥ H₀,
    ∀ᶠ N : ℕ in atTop, ∀ n : Fin s → ℕ,
      powerWindow N (K N) ε M n → imageTail H N (K N) n < η

private theorem norm_sub_lowCutoff_eventually_lt
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s) {ε M : ℝ}
    (htail : UniformImageTails K s ε M) (η : ℝ) (hη : 0 < η) :
    ∃ H : ℕ, ∀ J ≥ H, ∀ᶠ N : ℕ in atTop, ∀ n ∈ tracePowerWindow K s ε M N,
      ‖Cumulants.traceConnectedSum N (K N) n Finset.univ - lowCutoff J N (K N) n‖ < η := by
  obtain ⟨H, hH⟩ := htail η hη
  refine ⟨H, fun J hJ => ?_⟩
  filter_upwards [hH J hJ, eventually_gt_atTop 0] with N ht hN n hn
  simpa only [norm_traceConnectedSum_sub_lowCutoff J N (K N) n hs hN
    (hK.1 N hN) (fun j => (hn j).1)] using ht n hn

theorem eventuallyBoundedOn_finset_sum {I X D : Type*} {L : Filter I}
    {W : I → Set X} (S : Finset D) (a : D → I → X → ℝ)
    (ha : ∀ h ∈ S, EventuallyBoundedOn L W (a h)) :
    EventuallyBoundedOn L W (fun N n => ∑ h ∈ S, a h N n) := by
  classical
  choose! C hC hb using ha
  refine ⟨∑ h ∈ S, C h, Finset.sum_nonneg hC, ?_⟩
  filter_upwards [(S.eventually_all).mpr hb] with N hN
  intro n hn
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => hN h hh n hn)

theorem lowCutoff_eventuallyBoundedOn_of_fixedDefects
    {K : ℕ → ℕ} {s : ℕ} {ε M : ℝ}
    (hfixed : ∀ h : ℤ, -1 ≤ h →
      EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
        (fun N n => defectTerm N (K N) n h)) (H : ℕ) :
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => lowCutoff H N (K N) n) := by
  unfold lowCutoff
  exact eventuallyBoundedOn_finset_sum (Finset.Icc (-1 : ℤ) (H : ℤ)) _
    (fun h hh => hfixed h (Finset.mem_Icc.mp hh).1)

/-- Fixed finite-cutoff comparison and separate actual image tails compare
the full connected Gaussian trace sums. -/
theorem fullConnected_uniformlyCloseOn_of_truncations
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s)
    {ε M : ℝ} (hε : 0 < ε)
    (hfinite : ∀ H : ℕ, UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => lowCutoff H N (K N) n)
      (fun N n => lowCutoff H N 1 (matchedPowers (K N) n)))
    (htailK : UniformImageTails K s ε M)
    (htailOne : UniformImageTails (fun _ => 1) s (ε / 2) (M + 1)) :
    UniformlyCloseOn atTop (tracePowerWindow K s ε M)
      (fun N n => Cumulants.traceConnectedSum N (K N) n Finset.univ)
      (fun N n => Cumulants.traceConnectedSum N 1
        (matchedPowers (K N) n) Finset.univ) := by
  refine uniformlyCloseOn_of_separate_truncations
    (fun H N n => lowCutoff H N (K N) n)
    (fun H N n => lowCutoff H N 1 (matchedPowers (K N) n)) hfinite
    (norm_sub_lowCutoff_eventually_lt hK hs htailK) ?_
  intro η hη
  obtain ⟨H, hH⟩ := norm_sub_lowCutoff_eventually_lt sublinearFactors_one hs htailOne η hη
  refine ⟨H, fun J hJ => ?_⟩
  filter_upwards [hH J hJ, matchedPowers_eventually_powerWindow hK hε] with N ht hw n hn
  exact ht _ (hw n hn)

/-- One bounded fixed cutoff and a unit tail estimate bound the full family. -/
theorem fullConnected_eventuallyBoundedOn_of_truncations
    {K : ℕ → ℕ} (hK : sublinearFactors K) {s : ℕ} (hs : 0 < s) {ε M : ℝ}
    (hfinite : ∀ H : ℕ, EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => lowCutoff H N (K N) n))
    (htail : UniformImageTails K s ε M) :
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => Cumulants.traceConnectedSum N (K N) n Finset.univ) := by
  obtain ⟨H, hH⟩ := norm_sub_lowCutoff_eventually_lt hK hs htail 1 zero_lt_one
  obtain ⟨C, hC, hbound⟩ := hfinite H
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [hH H le_rfl, hbound] with N ht hb n hn
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hb n hn) (ht n hn).le)

/-- The moment partition formula transfers comparison and boundedness together. -/
private theorem mixedTraceMoment_control_of_fullConnectedSums
    (K : ℕ → ℕ) (s : ℕ) (ε M : ℝ)
    (hclose : ∀ r : ℕ, 0 < r → r ≤ s →
      UniformlyCloseOn atTop (tracePowerWindow K r ε M)
        (fun N n => Cumulants.traceConnectedSum N (K N) n Finset.univ)
        (fun N n => Cumulants.traceConnectedSum N 1
          (matchedPowers (K N) n) Finset.univ))
    (hbound : ∀ r : ℕ, 0 < r → r ≤ s →
      EventuallyBoundedOn atTop (tracePowerWindow K r ε M)
        (fun N n => Cumulants.traceConnectedSum N (K N) n Finset.univ)) :
    WishartComparisonUniform K s ε M ∧
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => mixedTraceMoment N (K N) n) := by
  classical
  have hcard (B : Finset (Fin s)) : B.card ≤ s := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ B
  have hblock (B : Finset (Fin s)) (hB : B.Nonempty) :
      UniformlyCloseOn atTop (tracePowerWindow K s ε M)
        (fun N n => Cumulants.traceConnectedSum N (K N) n B)
        (fun N n => Cumulants.traceConnectedSum N 1 (matchedPowers (K N) n) B) ∧
      EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
        (fun N n => Cumulants.traceConnectedSum N (K N) n B) := by
    let e : Fin B.card ≃ B := B.equivFin.symm
    have hw {N : ℕ} {n : Fin s → ℕ} (hn : n ∈ tracePowerWindow K s ε M N) :
        (fun a => n (e a).1) ∈ tracePowerWindow K B.card ε M N := fun a => hn (e a).1
    have hBpos := Finset.card_pos.mpr hB
    constructor
    · intro η hη
      filter_upwards [hclose B.card hBpos (hcard B) η hη] with N hN n hn
      rw [Cumulants.traceConnectedSum_subset_relabeling N (K N) n B e hB,
        Cumulants.traceConnectedSum_subset_relabeling N 1 (matchedPowers (K N) n) B e hB]
      exact hN _ (hw hn)
    · obtain ⟨C, hC, hN⟩ := hbound B.card hBpos (hcard B)
      refine ⟨C, hC, hN.mono fun N hb n hn => ?_⟩
      change ‖Cumulants.traceConnectedSum N (K N) n B‖ ≤ C
      rw [Cumulants.traceConnectedSum_subset_relabeling N (K N) n B e hB]
      exact hb _ (hw hn)
  let Part := Finpartition (Finset.univ : Finset (Fin s))
  let a (P : Part) N n := Cumulants.partitionProduct (Cumulants.traceConnectedSum N (K N) n) P
  let b (P : Part) N n := Cumulants.partitionProduct
    (Cumulants.traceConnectedSum N 1 (matchedPowers (K N) n)) P
  have ha (P : Part) : EventuallyBoundedOn atTop (tracePowerWindow K s ε M) (a P) :=
    eventuallyBoundedOn_finset_prod P.parts _ (fun B hB => (hblock B (P.nonempty_of_mem_parts hB)).2)
  have hab (P : Part) : UniformlyCloseOn atTop (tracePowerWindow K s ε M) (a P) (b P) :=
    uniformlyCloseOn_finset_prod P.parts _ _
      (fun B hB => (hblock B (P.nonempty_of_mem_parts hB)).1)
      (fun B hB => (hblock B (P.nonempty_of_mem_parts hB)).2)
      (fun B hB => (hblock B (P.nonempty_of_mem_parts hB)).1.symm.eventuallyBoundedOn
        (hblock B (P.nonempty_of_mem_parts hB)).2)
  rw [wishartComparisonUniform_iff_uniformlyCloseOn]
  simp only [mixedTraceMoment_eq_partitionSum, Cumulants.partitionSum]
  exact ⟨uniformlyCloseOn_finset_sum Finset.univ a b (fun P _ => hab P),
    eventuallyBoundedOn_finset_sum Finset.univ a (fun P _ => ha P)⟩

/-- Direct finite-defect assembly for the actual moments.  Its remaining
analytic inputs concern individual exact defect sectors and actual tails. -/
theorem mixedTraceMoment_control_of_fixedDefects
    {K : ℕ → ℕ} (hK : sublinearFactors K) (s : ℕ) {ε M : ℝ} (hε : 0 < ε)
    (hclose : ∀ r : ℕ, 0 < r → r ≤ s → ∀ h : ℤ, -1 ≤ h →
      UniformlyCloseOn atTop (tracePowerWindow K r ε M)
        (fun N n => defectTerm N (K N) n h)
        (fun N n => defectTerm N 1 (matchedPowers (K N) n) h))
    (hboundK : ∀ r : ℕ, 0 < r → r ≤ s → ∀ h : ℤ, -1 ≤ h →
      EventuallyBoundedOn atTop (tracePowerWindow K r ε M)
        (fun N n => defectTerm N (K N) n h))
    (htailK : ∀ r : ℕ, 0 < r → r ≤ s → UniformImageTails K r ε M)
    (htailOne : ∀ r : ℕ, 0 < r → r ≤ s →
      UniformImageTails (fun _ => 1) r (ε / 2) (M + 1)) :
    WishartComparisonUniform K s ε M ∧
    EventuallyBoundedOn atTop (tracePowerWindow K s ε M)
      (fun N n => mixedTraceMoment N (K N) n) := by
  apply mixedTraceMoment_control_of_fullConnectedSums K s ε M
  · intro r hr hrs
    exact fullConnected_uniformlyCloseOn_of_truncations hK hr hε
      (fun H => uniformlyCloseOn_finset_sum (Finset.Icc (-1 : ℤ) (H : ℤ)) _ _
        (fun h hh => hclose r hr hrs h (Finset.mem_Icc.mp hh).1))
      (htailK r hr hrs) (htailOne r hr hrs)
  · intro r hr hrs
    exact fullConnected_eventuallyBoundedOn_of_truncations hK hr
      (lowCutoff_eventuallyBoundedOn_of_fixedDefects (hboundK r hr hrs))
      (htailK r hr hrs)

end DefectTruncation
end
end GinibreProducts
