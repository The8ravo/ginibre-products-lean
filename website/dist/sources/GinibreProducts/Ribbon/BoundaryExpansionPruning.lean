import GinibreProducts.Ribbon.BoundaryExpansionIntervals
import GinibreProducts.Ribbon.PruningFirstReturn
import GinibreProducts.Ribbon.LinearLeafCoordinates
import GinibreProducts.Ribbon.LeafPruningNaturality

/-! Literal leaf pruning of inserted noncrossing intervals. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

noncomputable section
open FirstReturn

variable {α : Type}

private theorem adjacent_in_survivors {N : ℕ} (P : SignedPairing (Fin N))
    (hnc : P.LinearNoncrossing) (S : Fin N → Prop)
    (hclosed : ∀ i, S i → S (P.partner i)) (hne : ∃ i, S i) :
    ∃ a, S a ∧ a < P.partner a ∧ ∀ i, a < i → i < P.partner a → ¬ S i := by
  classical
  let openings := Finset.univ.filter fun i : Fin N => S i ∧ i < P.partner i
  have hm : openings.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    rcases lt_or_gt_of_ne (Ne.symm (P.free i)) with h | h
    · exact ⟨i, by simp [openings, hi, h]⟩
    · exact ⟨P.partner i, by simp [openings, hclosed i hi, P.involutive i, h]⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image openings Fin.val hm
  obtain ⟨haS, haP⟩ : S a ∧ a < P.partner a := by simpa [openings] using ha
  refine ⟨a, haS, haP, fun i hai hip hi => ?_⟩
  have hin := P.linear_partner_inside hnc a i hai hip
  rcases lt_or_gt_of_ne (Ne.symm (P.free i)) with h | h
  · exact (not_lt_of_ge (hmax i (by simp [openings, hi, h]))) hai
  · exact (not_lt_of_ge
      (hmax (P.partner i) (by simp [openings, hclosed i hi, P.involutive i, h]))) hin.1

/-- A gap between surviving slots of one original block is a first-return arc. -/
private theorem nextHit_inside_block (ℓ : α → ℕ) (next : Equiv.Perm α)
    (S : Set (BoundarySlots ℓ)) (a : α) (i j : Fin (ℓ a + 1))
    (hij : i < j) (hj : ⟨a, j⟩ ∈ S)
    (hgap : ∀ v : Fin (ℓ a + 1), i < v → v < j → ⟨a, v⟩ ∉ S) :
    NextHit (boundaryExpandNext ℓ next) S ⟨a, i⟩ ⟨a, j⟩ := by
  let v : Fin (ℓ a) := ⟨i.val, by have := j.isLt; omega⟩
  have hi : i = v.castSucc := Fin.ext rfl
  have hstep : boundaryExpandNext ℓ next ⟨a, i⟩ = ⟨a, v.succ⟩ := by
    rw [hi, boundaryExpandNext_apply_interior]
  have hvval : v.succ.val = i.val + 1 := rfl
  by_cases he : v.succ = j
  · have heq : boundaryExpandNext ℓ next ⟨a, i⟩ = ⟨a, j⟩ := by rw [hstep, he]
    have hh : NextHit (boundaryExpandNext ℓ next) S ⟨a, i⟩
        (boundaryExpandNext ℓ next ⟨a, i⟩) := .step _ (heq.symm ▸ hj)
    rwa [heq] at hh
  · have hv : v.succ < j := by
      have hn := fun h : v.succ.val = j.val => he (Fin.ext h)
      change v.succ.val < j.val
      change i.val < j.val at hij
      omega
    have hiv : i < v.succ := by change i.val < v.succ.val; omega
    apply NextHit.skip _ (show boundaryExpandNext ℓ next ⟨a, i⟩ ∉ S by
      rw [hstep]
      exact hgap _ hiv hv)
    rw [hstep]
    exact nextHit_inside_block ℓ next S a v.succ j hv hj (fun z hz hjz =>
      hgap z (lt_trans hiv hz) hjz)
termination_by j.val - i.val
decreasing_by
  change j.val - (i.val + 1) < j.val - i.val
  omega

variable {β : Type} [Fintype β]

/-- The finite oriented ribbon with the prescribed literal block order. -/
def boundaryRibbon (ℓ : β → ℕ) (R : SignedPairing (BoundarySlots ℓ))
    (next : Equiv.Perm β) : FiniteOrientedRibbon :=
  FiniteOrientedRibbon.ofMap (R.flagMap (boundaryExpandNext ℓ next))
    (R.faceOrientation (boundaryExpandNext ℓ next))

variable (P : SignedPairing β) (next : Equiv.Perm β) (ℓ : β → ℕ)
    (Q : ∀ a, SignedPairing (Fin (ℓ a)))

variable {H : FiniteOrientedRibbon} (t : RibbonPruningTransport (boundaryRibbon ℓ (P.boundaryExpand ℓ Q) next) H)

private def originalSlot (f : H.Flag) : BoundarySlots ℓ :=
  (t.inclusion f : BoundarySlots ℓ × Bool).1

private theorem originalSlot_along (f : H.Flag) :
    originalSlot P next ℓ Q t (H.map.r0 f) = originalSlot P next ℓ Q t f := by
  unfold originalSlot
  rw [t.along]
  rfl

private theorem originalSlot_strip (f : H.Flag) :
    originalSlot P next ℓ Q t (H.map.r2 f) =
      (P.boundaryExpand ℓ Q).partner (originalSlot P next ℓ Q t f) :=
  congrArg Prod.fst (t.strip f)

private theorem originalSlot_eq_of_flag {f g : H.Flag}
    (h : originalSlot P next ℓ Q t f = originalSlot P next ℓ Q t g)
    (hb : H.orientation.endpoint f = H.orientation.endpoint g) : f = g := by
  apply t.inclusion.injective
  exact Prod.ext h ((t.orientation f).symm.trans (hb.trans (t.orientation g)))

private def originalStart (f : H.orientation.StartFlag) : BoundarySlots ℓ :=
  originalSlot P next ℓ Q t f.val

private theorem originalStart_injective :
    Function.Injective (originalStart P next ℓ Q t) :=
  fun f g h => Subtype.ext (originalSlot_eq_of_flag P next ℓ Q t h
    (f.property.trans g.property.symm))

private theorem originalSlot_mem (f : H.Flag) :
    originalSlot P next ℓ Q t f ∈ Set.range (originalStart P next ℓ Q t) := by
  cases hb : H.orientation.endpoint f with
  | false => exact ⟨⟨f, hb⟩, rfl⟩
  | true =>
    exact ⟨⟨H.map.r0 f, by simp [H.orientation.along, hb]⟩,
      originalSlot_along P next ℓ Q t f⟩

private theorem originalStart_strip_mem (f : H.orientation.StartFlag) :
    (P.boundaryExpand ℓ Q).partner (originalStart P next ℓ Q t f) ∈
      Set.range (originalStart P next ℓ Q t) := by
  change (P.boundaryExpand ℓ Q).partner (originalSlot P next ℓ Q t f.val) ∈ _
  rw [← originalSlot_strip P next ℓ Q t]
  exact originalSlot_mem P next ℓ Q t (H.map.r2 f.val)

private theorem originalStart_nextHit (ht : t.FirstReturnCompatible)
    (f : H.orientation.StartFlag) :
    NextHit (boundaryExpandNext ℓ next) (Set.range (originalStart P next ℓ Q t))
      (originalStart P next ℓ Q t f)
      (originalStart P next ℓ Q t (H.orientation.boundaryStep f)) := by
  let e := ((P.boundaryExpand ℓ Q).startFlagEquiv (boundaryExpandNext ℓ next)).symm.toEmbedding
  have hstep (x : (boundaryRibbon ℓ (P.boundaryExpand ℓ Q) next).orientation.StartFlag) :
      NextHit (boundaryExpandNext ℓ next) (Set.range e) (e x)
        (e ((boundaryRibbon ℓ (P.boundaryExpand ℓ Q) next).orientation.boundaryStep x)) := by
    let E := (P.boundaryExpand ℓ Q).startFlagEquiv (boundaryExpandNext ℓ next)
    have he : e ((boundaryRibbon ℓ (P.boundaryExpand ℓ Q) next).orientation.boundaryStep x) =
        boundaryExpandNext ℓ next (e x) := by
      obtain ⟨a, rfl⟩ := E.surjective x
      change E.symm (((P.boundaryExpand ℓ Q).faceOrientation (boundaryExpandNext ℓ next)).boundaryStep (E a)) =
        boundaryExpandNext ℓ next (E.symm (E a))
      rw [boundaryStep_startFlag, E.symm_apply_apply, E.symm_apply_apply]
    rw [he]
    exact NextHit.step (e x) ⟨(boundaryRibbon ℓ (P.boundaryExpand ℓ Q) next).orientation.boundaryStep x, he⟩
  have h := (ht f).map_induced e hstep
  have hset : e '' Set.range t.startFlagEmbedding = Set.range (originalStart P next ℓ Q t) := by
    ext a
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨t.startFlagEmbedding b, ⟨b, rfl⟩, rfl⟩
  change NextHit (boundaryExpandNext ℓ next) (e '' Set.range t.startFlagEmbedding)
    (originalStart P next ℓ Q t f)
    (originalStart P next ℓ Q t (H.orientation.boundaryStep f)) at h
  exact hset ▸ h

private theorem laterSurvivor (ht : t.FirstReturnCompatible)
    (f : H.orientation.StartFlag) (a : β) (i : Fin (ℓ a))
    (hf : originalStart P next ℓ Q t f = ⟨a, i.castSucc⟩)
    (ha : boundaryLastEmbedding ℓ a ∈ (Set.range (originalStart P next ℓ Q t))) :
    ∃ j : Fin (ℓ a + 1), i.castSucc < j ∧
      originalStart P next ℓ Q t (H.orientation.boundaryStep f) = ⟨a, j⟩ := by
  classical
  let later := Finset.univ.filter (fun j : Fin (ℓ a + 1) => i.castSucc < j ∧ (⟨a, j⟩ : BoundarySlots ℓ) ∈ (Set.range (originalStart P next ℓ Q t)))
  have hlt : i.castSucc < Fin.last (ℓ a) := i.isLt
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image later Fin.val
    ⟨Fin.last (ℓ a), by simp only [later, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hlt, ha⟩⟩
  obtain ⟨hij, hjS⟩ : i.castSucc < j ∧ (⟨a, j⟩ : BoundarySlots ℓ) ∈ (Set.range (originalStart P next ℓ Q t)) := by
    simpa only [later, Finset.mem_filter, Finset.mem_univ, true_and] using hj
  refine ⟨j, hij, ?_⟩
  have hit := originalStart_nextHit P next ℓ Q t ht f
  rw [hf] at hit
  exact hit.unique (nextHit_inside_block ℓ next (Set.range (originalStart P next ℓ Q t)) a i.castSucc j hij hjS
    (fun v hiv hvj hvS => (not_lt_of_ge (hmin v
      (by simp only [later, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hiv, hvS⟩))) hvj))

private theorem existsLeaf (hnc : ∀ a, (Q a).LinearNoncrossing)
    (hsign : ∀ a, (Q a).OppositePartners) (ht : t.FirstReturnCompatible)
    (hLast : ∀ a, boundaryLastEmbedding ℓ a ∈ (Set.range (originalStart P next ℓ Q t)))
    (a : β) (ha : ∃ i : Fin (ℓ a), (⟨a, i.castSucc⟩ : BoundarySlots ℓ) ∈ (Set.range (originalStart P next ℓ Q t))) :
    ∃ D : H.map.LocalLeafData, ∀ b, boundaryLastEmbedding ℓ b ∈
      Set.range (originalStart P next ℓ Q (t.trans (H.leafTransport D))) := by
  classical
  have hclosed (i : Fin (ℓ a))
      (hi : (⟨a, i.castSucc⟩ : BoundarySlots ℓ) ∈ Set.range (originalStart P next ℓ Q t)) :
      (⟨a, ((Q a).partner i).castSucc⟩ : BoundarySlots ℓ) ∈ Set.range (originalStart P next ℓ Q t) := by
    obtain ⟨u, hu⟩ := hi
    have h := originalStart_strip_mem P next ℓ Q t u
    rwa [hu, boundaryExpand_partner_interior] at h
  obtain ⟨i, hi, hij, hgap⟩ := adjacent_in_survivors (Q a) (hnc a)
    (fun i => (⟨a, i.castSucc⟩ : BoundarySlots ℓ) ∈ Set.range (originalStart P next ℓ Q t)) hclosed ha
  let j := (Q a).partner i
  obtain ⟨f, hf⟩ := hi
  have hjS : (⟨a, j.castSucc⟩ : BoundarySlots ℓ) ∈ (Set.range (originalStart P next ℓ Q t)) := by
    have h := originalStart_strip_mem P next ℓ Q t f
    rwa [hf, boundaryExpand_partner_interior] at h
  obtain ⟨g, hg⟩ := hjS
  have hArc := nextHit_inside_block ℓ next (Set.range (originalStart P next ℓ Q t)) a i.castSucc j.castSucc hij ⟨g, hg⟩
    (fun v hiv hvj => by
      let w : Fin (ℓ a) := ⟨v.val, lt_trans hvj j.isLt⟩
      exact hgap w hiv hvj)
  have hfstep : H.orientation.boundaryStep f = g := by
    apply originalStart_injective P next ℓ Q t
    have h := originalStart_nextHit P next ℓ Q t ht f
    rw [hf] at h
    exact (h.unique hArc).trans hg.symm
  let c := H.map.r0 f.val
  have h1 : H.map.r1 c = g.val := congrArg Subtype.val hfstep
  have h2 : H.map.r2 c = g.val := by
    apply originalSlot_eq_of_flag P next ℓ Q t
    · rw [originalSlot_strip, show originalSlot P next ℓ Q t c = ⟨a, i.castSucc⟩ from
        (originalSlot_along P next ℓ Q t f.val).trans hf, boundaryExpand_partner_interior]
      exact hg.symm
    · rw [t.orientation, t.strip]
      change ((P.boundaryExpand ℓ Q).across (t.inclusion c)).2 = H.orientation.endpoint g.val
      have hc : t.inclusion c = (⟨a, i.castSucc⟩, true) := by
        apply Prod.ext
        · exact (originalSlot_along P next ℓ Q t f.val).trans hf
        · rw [t.along]
          exact congrArg Bool.not ((t.orientation f.val).symm.trans f.property)
      rw [hc, across_of_opposite_sign]
      · exact g.property.symm
      · simpa only [boundaryExpand_transpose_interior, boundaryExpand_partner_interior] using hsign a i
  have hNotIsolated : H.map.r1 (H.map.r0 c) ≠ H.map.r2 (H.map.r0 c) := by
    intro he
    change H.map.r1 (H.map.r0 (H.map.r0 f.val)) =
      H.map.r2 (H.map.r0 (H.map.r0 f.val)) at he
    rw [H.map.involutive0] at he
    have hBack : H.orientation.boundaryStep g = f := by
      apply Subtype.ext
      rw [FaceOrientation.boundaryStep_val, ← h2, show c = H.map.r0 f.val from rfl,
        ← H.map.commute02 f.val, H.map.involutive0, ← he, H.map.involutive1]
    obtain ⟨v, hv, hNext⟩ := laterSurvivor P next ℓ Q t ht g a j hg (hLast a)
    rw [hBack, hf] at hNext
    have heq := congrArg (fun x : BoundarySlots ℓ => x.2.val) hNext
    change i.val = v.val at heq
    change j.val < v.val at hv
    change i.val < j.val at hij
    omega
  let D : H.map.LocalLeafData := ⟨c, h1.trans h2.symm, hNotIsolated⟩
  refine ⟨D, fun b => ?_⟩
  obtain ⟨u, hu⟩ := hLast b
  have hRemove (v : H.Flag) (hv : D.removed v) :
      originalSlot P next ℓ Q t v = ⟨a, i.castSucc⟩ ∨
        originalSlot P next ℓ Q t v = ⟨a, j.castSucc⟩ := by
    have hc : originalSlot P next ℓ Q t D.c = ⟨a, i.castSucc⟩ :=
      (originalSlot_along P next ℓ Q t f.val).trans hf
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl hc
    · exact Or.inr (by simp [FlagMap.LocalLeafData.tip, originalSlot_strip, hc, j])
    · exact Or.inl (by simp [FlagMap.LocalLeafData.a, originalSlot_along, hc])
    · exact Or.inr (by simp [FlagMap.LocalLeafData.b, FlagMap.LocalLeafData.a,
        originalSlot_strip, originalSlot_along, hc, j])
  have hAlive : ¬ D.removed u.val := by
    intro hBad
    have hmem := boundaryLastEmbedding_mem ℓ b
    rw [← hu] at hmem
    rcases hRemove u.val hBad with h | h
    · exact boundaryInterior_not_mem ℓ a i (h ▸ hmem)
    · exact boundaryInterior_not_mem ℓ a j (h ▸ hmem)
  exact ⟨⟨⟨u.val, hAlive⟩, u.property⟩, hu⟩

private theorem terminalIso (ht : t.FirstReturnCompatible)
    (hLast : ∀ a, boundaryLastEmbedding ℓ a ∈ (Set.range (originalStart P next ℓ Q t)))
    (hNo : ¬ ∃ a, ∃ i : Fin (ℓ a), (⟨a, i.castSucc⟩ : BoundarySlots ℓ) ∈ (Set.range (originalStart P next ℓ Q t))) :
    ∃ e : FlagIso H.map (P.flagMap next),
      (∀ f, (e.equiv f).2 = H.orientation.endpoint f) ∧
      ∀ f, t.inclusion f = (boundaryLastEmbedding ℓ (e.equiv f).1, (e.equiv f).2) := by
  classical
  have hset : (Set.range (originalStart P next ℓ Q t)) = boundaryRetainedSet ℓ := by
    ext x
    constructor
    · rcases x with ⟨a, i⟩
      refine Fin.lastCases ?_ (fun j h => ?_) i
      · exact fun _ => boundaryLastEmbedding_mem ℓ a
      · exact (hNo ⟨a, j, h⟩).elim
    · rintro ⟨a, rfl⟩
      exact hLast a
  let z (a : β) : H.orientation.StartFlag := Classical.choose (hLast a)
  have hz (a : β) : originalStart P next ℓ Q t (z a) = boundaryLastEmbedding ℓ a :=
    Classical.choose_spec (hLast a)
  let u (f : P.Flag) : H.Flag := if f.2 then H.map.r0 (z f.1).val else (z f.1).val
  have hu (f : P.Flag) : t.inclusion (u f) = (boundaryLastEmbedding ℓ f.1, f.2) := by
    have h (a : β) : t.inclusion (z a).val = (boundaryLastEmbedding ℓ a, false) :=
      Prod.ext (hz a) ((t.orientation (z a).val).symm.trans (z a).property)
    rcases f with ⟨a, b⟩
    cases b
    · exact h a
    · change t.inclusion (H.map.r0 (z a).val) = _
      rw [t.along, h]
      rfl
  have hu_step (a : β) : H.orientation.boundaryStep (z a) = z (next a) := by
    apply originalStart_injective P next ℓ Q t
    have h := originalStart_nextHit P next ℓ Q t ht (z a)
    rw [hset, hz] at h
    have lastHit := (boundaryExpand_firstReturn_previous ℓ next (next a)).nextHit
    have lastPos := boundaryExpand_iterate_from_previous ℓ next (next a) (Fin.last (ℓ (next a)))
    simp only [Fin.val_last, next.symm_apply_apply] at lastHit lastPos
    rw [lastPos] at lastHit
    exact (h.unique lastHit).trans (hz (next a)).symm
  have h1 (a : β) : H.map.r1 (u (a, true)) = u (next a, false) :=
    congrArg Subtype.val (hu_step a)
  let e : FlagIso (P.flagMap next) H.map := {
    equiv := Equiv.ofBijective u ⟨by
      intro f g h
      have hv := congrArg t.inclusion h
      rw [hu, hu] at hv
      exact congrArg (fun x : BoundarySlots ℓ × Bool => (x.1.1, x.2)) hv, by
      intro f
      have h := originalSlot_mem P next ℓ Q t f
      rw [hset] at h
      obtain ⟨a, ha⟩ := h
      refine ⟨(a, (t.inclusion f).2), t.inclusion.injective ?_⟩
      rw [hu]
      exact Prod.ext ha rfl⟩
    map0 f := by
      change u ((P.flagMap next).r0 f) = H.map.r0 (u f)
      apply t.inclusion.injective
      rw [hu, t.along, hu]
      rfl
    map1 f := by
      rcases f with ⟨a, b⟩
      cases b
      · change u (next.symm a, true) = H.map.r1 (u (a, false))
        have h := h1 (next.symm a)
        rw [next.apply_symm_apply] at h
        rw [← h, H.map.involutive1]
      · exact (h1 a).symm
    map2 f := by
      change u ((P.flagMap next).r2 f) = H.map.r2 (u f)
      apply t.inclusion.injective
      rw [hu, t.strip, hu]
      rcases f with ⟨a, b⟩
      change (boundaryLastEmbedding ℓ (P.partner a),
        Bool.xor (Bool.xor b (P.transpose a)) (P.transpose (P.partner a))) =
          (P.boundaryExpand ℓ Q).across (boundaryLastEmbedding ℓ a, b)
      simp [SignedPairing.across, boundaryLastEmbedding] }
  refine ⟨e.symm, ?_, ?_⟩
  · intro f
    have h := congrArg Prod.snd (hu (e.equiv.symm f))
    change (t.inclusion (e.equiv (e.equiv.symm f))).2 = (e.equiv.symm f).2 at h
    rw [e.equiv.apply_symm_apply] at h
    exact h.symm.trans (t.orientation f).symm
  · intro f
    have h := hu (e.equiv.symm f)
    change t.inclusion (e.equiv (e.equiv.symm f)) = _ at h
    rw [e.equiv.apply_symm_apply] at h
    exact h

/-- Select the next actual leaf without renumbering the original slots. -/
private theorem finish (hnc : ∀ a, (Q a).LinearNoncrossing)
    (hsign : ∀ a, (Q a).OppositePartners) (H : FiniteOrientedRibbon)
    (t : RibbonPruningTransport (boundaryRibbon ℓ (P.boundaryExpand ℓ Q) next) H) (ht : t.FirstReturnCompatible)
    (hLast : ∀ a, boundaryLastEmbedding ℓ a ∈ Set.range (originalStart P next ℓ Q t)) :
    ∃ C : FiniteOrientedRibbon, ∃ u : RibbonPruningTransport H C,
      u.IsLeafPruning ∧ ∃ e : FlagIso C.map (P.flagMap next),
        (∀ f, (e.equiv f).2 = C.orientation.endpoint f) ∧
        ∀ f, t.inclusion (u.inclusion f) =
          (boundaryLastEmbedding ℓ (e.equiv f).1, (e.equiv f).2) := by
  classical
  by_cases h : ∃ a, ∃ i : Fin (ℓ a), (⟨a, i.castSucc⟩ : BoundarySlots ℓ) ∈
      Set.range (originalStart P next ℓ Q t)
  · obtain ⟨a, ha⟩ := h
    obtain ⟨D, hNext⟩ := existsLeaf P next ℓ Q t hnc hsign ht hLast a ha
    obtain ⟨C, u, hHistory, e, hRole, hInclusion⟩ :=
      finish hnc hsign (H.removeLeaf D) (t.trans (H.leafTransport D))
        (ht.trans (RibbonPruningTransport.firstReturnCompatible_leaf H D)) hNext
    exact ⟨C, (H.leafTransport D).trans u, .leaf H D u hHistory, e, hRole, hInclusion⟩
  · obtain ⟨e, hRole, hInclusion⟩ := terminalIso P next ℓ Q t ht hLast h
    exact ⟨H, .refl H, .refl H, e, hRole, hInclusion⟩
termination_by Fintype.card H.Flag
decreasing_by
  exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
    (b := D.c) (by rintro ⟨f, hf⟩; exact f.property (Or.inl hf))

/-- Arbitrary noncrossing opposite-signed interior matchings admit an
actual finite leaf history ending at the literal last-slot flags. -/
theorem boundaryExpand_exists_leafPruning
    (hnc : ∀ a, (Q a).LinearNoncrossing)
    (hsign : ∀ a, (Q a).OppositePartners) :
    ∃ C : FiniteOrientedRibbon,
      ∃ t : RibbonPruningTransport (boundaryRibbon ℓ (P.boundaryExpand ℓ Q) next) C,
        t.IsLeafPruning ∧ ∃ e : FlagIso C.map (P.flagMap next),
          (∀ f, (e.equiv f).2 = C.orientation.endpoint f) ∧
          ∀ f, t.inclusion f =
            (⟨(e.equiv f).1, Fin.last (ℓ (e.equiv f).1)⟩, (e.equiv f).2) :=
  finish P next ℓ Q hnc hsign (boundaryRibbon ℓ (P.boundaryExpand ℓ Q) next) (.refl (boundaryRibbon ℓ (P.boundaryExpand ℓ Q) next))
    (RibbonPruningTransport.firstReturnCompatible_refl (boundaryRibbon ℓ (P.boundaryExpand ℓ Q) next)) fun a =>
      ⟨(P.boundaryExpand ℓ Q).startFlagEquiv (boundaryExpandNext ℓ next)
        (boundaryLastEmbedding ℓ a), rfl⟩

end
end GinibreProducts.Ribbon.SignedPairing
