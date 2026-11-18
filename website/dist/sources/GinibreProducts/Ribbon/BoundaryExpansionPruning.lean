import GinibreProducts.Ribbon.BoundaryExpansionReturn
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
  let p := boundaryExpandNext ℓ next
  have hjval : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij.le
  have hend : (p^[j.val - i.val]) (⟨a, i⟩ : BoundarySlots ℓ) = ⟨a, j⟩ := by
    rw [boundaryExpand_iterate_inside ℓ next a i _ (hjval.symm ▸ j.isLt)]
    exact boundarySlot_ext_of_face_val rfl hjval
  have hit : IsFirst p S (⟨a, i⟩ : BoundarySlots ℓ) (j.val - i.val) := by
    refine ⟨Nat.sub_pos_of_lt hij, hend.symm ▸ hj, fun m hm hmk => ?_⟩
    have hjlt := j.isLt
    change i.val < j.val at hij
    have hlt : i.val + m < j.val := by omega
    rw [boundaryExpand_iterate_inside ℓ next a i m (hlt.trans hjlt)]
    exact hgap _ (by change i.val < i.val + m; omega) hlt
  exact hend ▸ hit.nextHit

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
  change NextHit (boundaryExpandNext ℓ next) (Set.range (e ∘ t.startFlagEmbedding))
    (originalStart P next ℓ Q t f)
    (originalStart P next ℓ Q t (H.orientation.boundaryStep f))
  rw [Set.range_comp]
  exact (ht f).map_induced e hstep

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
  let project (f : H.Flag) : P.Flag := ((t.inclusion f).1.1, (t.inclusion f).2)
  have hinclusion (f : H.Flag) :
      t.inclusion f = (boundaryLastEmbedding ℓ (project f).1, (project f).2) := by
    have h := originalSlot_mem P next ℓ Q t f
    rw [hset] at h
    obtain ⟨a, ha⟩ := h
    change boundaryLastEmbedding ℓ a = (t.inclusion f).1 at ha
    change t.inclusion f = (boundaryLastEmbedding ℓ (t.inclusion f).1.1, _)
    exact Prod.ext (by rw [← ha]; rfl) rfl
  have hnext (f : H.orientation.StartFlag) :
      (project (H.orientation.boundaryStep f).val).1 = next (project f.val).1 := by
    have h := originalStart_nextHit P next ℓ Q t ht f
    rw [hset] at h
    change NextHit _ _ (t.inclusion f.val).1
      (t.inclusion (H.orientation.boundaryStep f).val).1 at h
    rw [hinclusion f.val] at h
    exact congrArg Sigma.fst (h.unique (boundaryExpand_nextHit ℓ next (project f.val).1))
  have hstart (f : H.orientation.StartFlag) : (project f.val).2 = false :=
    (t.orientation f.val).symm.trans f.property
  have halong (f : H.Flag) : project (H.map.r0 f) = (P.flagMap next).r0 (project f) := by
    unfold project
    rw [t.along]
    rfl
  have hcorner (f : H.orientation.StartFlag) :
      project (H.map.r1 (H.map.r0 f.val)) = (P.flagMap next).r1 (project (H.map.r0 f.val)) := by
    rw [halong]
    change project (H.orientation.boundaryStep f).val = P.around next (P.along (project f.val))
    rw [show project f.val = ((project f.val).1, false) from Prod.ext rfl (hstart f)]
    exact Prod.ext (hnext f) (hstart (H.orientation.boundaryStep f))
  let e : FlagIso H.map (P.flagMap next) := {
    equiv := Equiv.ofBijective project ⟨
      fun f g h => t.inclusion.injective (by rw [hinclusion f, hinclusion g, h]), by
      rintro ⟨a, b⟩
      obtain ⟨f, hf⟩ := hLast a
      have hp : project f.val = (a, false) := Prod.ext (congrArg Sigma.fst hf) (hstart f)
      cases b with
      | false => exact ⟨f, hp⟩
      | true => exact ⟨H.map.r0 f, by rw [halong, hp]; rfl⟩⟩
    map0 := halong
    map1 f := by
      change project (H.map.r1 f) = (P.flagMap next).r1 (project f)
      cases hf : H.orientation.endpoint f with
      | false =>
        let g : H.orientation.StartFlag := ⟨H.map.r0 (H.map.r1 f), by simp [H.orientation.along, H.orientation.corner, hf]⟩
        have hg := hcorner g
        change project (H.map.r1 (H.map.r0 (H.map.r0 (H.map.r1 f)))) =
          (P.flagMap next).r1 (project (H.map.r0 (H.map.r0 (H.map.r1 f)))) at hg
        rw [H.map.involutive0, H.map.involutive1] at hg
        rw [hg, (P.flagMap next).involutive1]
      | true =>
        let g : H.orientation.StartFlag := ⟨H.map.r0 f, by simp [H.orientation.along, hf]⟩
        have hg := hcorner g
        change project (H.map.r1 (H.map.r0 (H.map.r0 f))) =
          (P.flagMap next).r1 (project (H.map.r0 (H.map.r0 f))) at hg
        rwa [H.map.involutive0] at hg
    map2 f := by
      change project (H.map.r2 f) = (P.flagMap next).r2 (project f)
      unfold project
      rw [t.strip, hinclusion f]
      change (let y := (P.boundaryExpand ℓ Q).across (boundaryLastEmbedding ℓ (project f).1, (project f).2)
        (y.1.1, y.2)) = P.across (project f)
      simp [SignedPairing.across, boundaryLastEmbedding] }
  exact ⟨e, fun f => (t.orientation f).symm, hinclusion⟩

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
