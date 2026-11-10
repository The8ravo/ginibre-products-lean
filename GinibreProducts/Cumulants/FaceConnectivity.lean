import GinibreProducts.Probability.WickMatching
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Setoid.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Relation

/-!
# Matching components of a face partition

Gluing and restriction identify a block-preserving matching with its local
matchings. The connected face partition is obtained from the equivalence
closure of the relation induced by the matching edges.
-/

set_option autoImplicit false

namespace GinibreProducts.Cumulants.PairingComponents

open GinibreProducts.Probability
open GinibreProducts.Probability.WickMatching

noncomputable section

variable {ι : Type*}

/-- Slots attached to the faces of a finite set. -/
def FaceSlots (S : ι → Type*) (t : Finset ι) := Σ i : t, S i.1

instance faceSlotsFintype (S : ι → Type*) (t : Finset ι) [∀ i, Fintype (S i)] :
    Fintype (FaceSlots S t) :=
  inferInstanceAs (Fintype (Σ i : t, S i.1))

variable [DecidableEq ι] {S : ι → Type*} {t : Finset ι}

/-- Include the slots of one block among all slots. -/
def blockEmbedding (P : Finpartition t) (B : P.parts)
    (x : FaceSlots S B.1) : FaceSlots S t :=
  ⟨⟨x.1.1, P.subset B.2 x.1.2⟩, x.2⟩

theorem blockEmbedding_injective (P : Finpartition t) (B : P.parts) :
    Function.Injective (blockEmbedding (S := S) P B) := by
  rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ h
  cases h
  rfl

/-- Reindex all slots by the unique partition block containing their face. -/
def faceSlotsEquiv (P : Finpartition t) :
    FaceSlots S t ≃ Σ B : P.parts, FaceSlots S B.1 :=
  ((Equiv.sigmaAssoc (fun (B : P.parts) (i : B.1) => S i.1)).symm.trans
    (Equiv.sigmaCongrLeft (β := fun i : t => S i.1) P.equivSigmaParts.symm)).symm

@[simp] theorem faceSlotsEquiv_symm_apply (P : Finpartition t) (B : P.parts)
    (x : FaceSlots S B.1) :
    (faceSlotsEquiv (S := S) P).symm ⟨B, x⟩ = blockEmbedding P B x := rfl

@[simp] theorem faceSlotsEquiv_blockEmbedding (P : Finpartition t) (B : P.parts)
    (x : FaceSlots S B.1) :
    faceSlotsEquiv (S := S) P (blockEmbedding P B x) = ⟨B, x⟩ :=
  (faceSlotsEquiv (S := S) P).apply_symm_apply ⟨B, x⟩

@[simp] theorem part_blockEmbedding (P : Finpartition t) (B : P.parts)
    (x : FaceSlots S B.1) : P.part (blockEmbedding P B x).1.1 = B.1 :=
  P.part_eq_of_mem B.2 x.1.2

/-- The disjoint union of a family of perfect matchings. -/
def sigmaMatching {β : Type*} {T : β → Type*}
    (A : ∀ b, PerfectMatching (T b)) : PerfectMatching (Σ b, T b) where
  partner x := ⟨x.1, (A x.1).partner x.2⟩
  involutive x := by
    rcases x with ⟨b, x⟩
    change Sigma.mk b ((A b).partner ((A b).partner x)) = Sigma.mk b x
    rw [(A b).involutive]
  no_fixed x := by
    rcases x with ⟨b, x⟩
    intro h
    apply (A b).no_fixed x
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h

/-- Assemble one matching on each partition block into a global matching. -/
def glueMatching (P : Finpartition t)
    (A : ∀ B : P.parts, PerfectMatching (FaceSlots S B.1)) :
    PerfectMatching (FaceSlots S t) :=
  transportMatching (faceSlotsEquiv P).symm (sigmaMatching A)

@[simp] theorem glueMatching_partner_blockEmbedding (P : Finpartition t)
    (A : ∀ B : P.parts, PerfectMatching (FaceSlots S B.1))
    (B : P.parts) (x : FaceSlots S B.1) :
    (glueMatching P A).partner (blockEmbedding P B x) =
      blockEmbedding P B ((A B).partner x) := by
  change (transportMatching (faceSlotsEquiv P).symm (sigmaMatching A)).partner
    ((faceSlotsEquiv P).symm ⟨B, x⟩) = _
  rw [transportMatching_apply_image]
  rfl

/-- Every matching edge remains inside its partition block. -/
def Respects (P : Finpartition t) (M : PerfectMatching (FaceSlots S t)) : Prop :=
  ∀ x, P.part (M.partner x).1.1 = P.part x.1.1

theorem glueMatching_respects (P : Finpartition t)
    (A : ∀ B : P.parts, PerfectMatching (FaceSlots S B.1)) :
    Respects P (glueMatching P A) := by
  rintro x
  obtain ⟨⟨B, y⟩, rfl⟩ := (faceSlotsEquiv (S := S) P).symm.surjective x
  simp only [faceSlotsEquiv_symm_apply, glueMatching_partner_blockEmbedding, part_blockEmbedding]

/-- The partner map induced on one preserved block. -/
def restrictPartner (P : Finpartition t) (M : PerfectMatching (FaceSlots S t))
    (h : Respects P M) (B : P.parts) (x : FaceSlots S B.1) : FaceSlots S B.1 :=
  let y := M.partner (blockEmbedding P B x)
  ⟨⟨y.1.1, (P.part_eq_iff_mem B.2).1
    ((h (blockEmbedding P B x)).trans (part_blockEmbedding P B x))⟩, y.2⟩

@[simp] theorem restrictPartner_blockEmbedding (P : Finpartition t)
    (M : PerfectMatching (FaceSlots S t)) (h : Respects P M)
    (B : P.parts) (x : FaceSlots S B.1) :
    blockEmbedding P B (restrictPartner P M h B x) =
      M.partner (blockEmbedding P B x) := rfl

/-- Restrict a block-preserving matching to one of its blocks. -/
def restrictMatching (P : Finpartition t) (M : PerfectMatching (FaceSlots S t))
    (h : Respects P M) (B : P.parts) : PerfectMatching (FaceSlots S B.1) where
  partner := restrictPartner P M h B
  involutive x := by
    apply blockEmbedding_injective P B
    rw [restrictPartner_blockEmbedding, restrictPartner_blockEmbedding, M.involutive]
  no_fixed x := by
    intro hx
    apply M.no_fixed (blockEmbedding P B x)
    simpa only [restrictPartner_blockEmbedding] using congrArg (blockEmbedding P B) hx

@[simp] theorem restrictMatching_partner_blockEmbedding (P : Finpartition t)
    (M : PerfectMatching (FaceSlots S t)) (h : Respects P M)
    (B : P.parts) (x : FaceSlots S B.1) :
    blockEmbedding P B ((restrictMatching P M h B).partner x) =
      M.partner (blockEmbedding P B x) := rfl

@[simp] theorem restrictMatching_glueMatching (P : Finpartition t)
    (A : ∀ B : P.parts, PerfectMatching (FaceSlots S B.1)) (B : P.parts) :
    restrictMatching P (glueMatching P A) (glueMatching_respects P A) B = A B := by
  apply perfectMatching_ext
  intro x
  apply blockEmbedding_injective P B
  rw [restrictMatching_partner_blockEmbedding, glueMatching_partner_blockEmbedding]

@[simp] theorem glueMatching_restrictMatching (P : Finpartition t)
    (M : PerfectMatching (FaceSlots S t)) (h : Respects P M) :
    glueMatching P (restrictMatching P M h) = M := by
  apply perfectMatching_ext
  intro x
  obtain ⟨⟨B, y⟩, rfl⟩ := (faceSlotsEquiv (S := S) P).symm.surjective x
  simp only [faceSlotsEquiv_symm_apply, glueMatching_partner_blockEmbedding,
    restrictMatching_partner_blockEmbedding]

end

section

variable {ι : Type*} {S : ι → Type*} {t : Finset ι}

/-- Forget that the face of a slot lies in the selected face set. -/
def totalSlot (x : FaceSlots S t) : Sigma S := ⟨x.1.1, x.2⟩

theorem totalSlot_injective : Function.Injective (totalSlot (S := S) (t := t)) := by
  rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ h
  cases h
  rfl

@[simp]
theorem totalSlot_blockEmbedding [DecidableEq ι] (P : Finpartition t)
    (B : P.parts) (x : FaceSlots S B.1) :
    totalSlot (blockEmbedding P B x) = totalSlot x := rfl

end

noncomputable section

variable {ι : Type*} [DecidableEq ι] {S : ι → Type*} {t : Finset ι}

/-- A matching edge has one endpoint on each of the indicated faces. -/
def FaceAdjacent (M : PerfectMatching (FaceSlots S t)) (a b : ι) : Prop :=
  ∃ x, x.1.1 = a ∧ (M.partner x).1.1 = b

/-- Faces belong to the same component when a chain of matching edges joins them. -/
def FaceRelated (M : PerfectMatching (FaceSlots S t)) : ι → ι → Prop :=
  Relation.EqvGen (FaceAdjacent M)
omit [DecidableEq ι] in

theorem faceRelated_refl (M : PerfectMatching (FaceSlots S t)) (a : ι) :
    FaceRelated M a a := Relation.EqvGen.refl a
/-- The equivalence relation on all face labels generated by matching edges. -/
def faceSetoid (M : PerfectMatching (FaceSlots S t)) : Setoid ι :=
  Relation.EqvGen.setoid (FaceAdjacent M)

/-- Actual connected components of the matching, including isolated empty faces. -/
def componentPartition (M : PerfectMatching (FaceSlots S t)) : Finpartition t := by
  classical
  exact Finpartition.ofSetSetoid (faceSetoid M) t

theorem mem_componentPart_iff (M : PerfectMatching (FaceSlots S t)) {a b : ι} :
    b ∈ (componentPartition M).part a ↔ a ∈ t ∧ b ∈ t ∧ FaceRelated M a b := by
  classical
  exact Finpartition.mem_part_ofSetSetoid_iff_rel t

theorem componentPart_eq_iff (M : PerfectMatching (FaceSlots S t))
    {a b : ι} (ha : a ∈ t) (hb : b ∈ t) :
    (componentPartition M).part a = (componentPartition M).part b ↔
      FaceRelated M a b := by
  constructor
  · intro h
    exact (mem_componentPart_iff M).1 (h.symm ▸ (componentPartition M).mem_part hb) |>.2.2
  · intro h
    exact ((componentPartition M).mem_part_iff_part_eq_part ha hb).1
      ((mem_componentPart_iff M).2 ⟨hb, ha, Relation.EqvGen.symm _ _ h⟩)

theorem faceRelated_of_mem_component (M : PerfectMatching (FaceSlots S t))
    {B : Finset ι} (hB : B ∈ (componentPartition M).parts)
    {a b : ι} (ha : a ∈ B) (hb : b ∈ B) : FaceRelated M a b := by
  apply (componentPart_eq_iff M ((componentPartition M).le hB ha)
    ((componentPartition M).le hB hb)).1
  exact ((componentPartition M).part_eq_of_mem hB ha).trans
    ((componentPartition M).part_eq_of_mem hB hb).symm

/-- Each matching edge stays inside its actual face component. -/
theorem respects_componentPartition (M : PerfectMatching (FaceSlots S t)) :
    Respects (componentPartition M) M := by
  intro x
  apply (componentPart_eq_iff M (M.partner x).1.2 x.1.2).2
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨x, rfl, rfl⟩)

/-- The partition map is constant along every face path. -/
private theorem part_eq_of_faceRelated (P : Finpartition t)
    (M : PerfectMatching (FaceSlots S t)) (hP : Respects P M)
    {a b : ι} (h : FaceRelated M a b) : P.part a = P.part b := by
  let r := Setoid.ker P.part
  haveI : IsEquiv ι r.r := r.iseqv.isEquiv
  refine Relation.EqvGen.eqvGen_le (r' := r.r) ?_ h
  rintro _ _ ⟨x, rfl, rfl⟩
  exact (hP x).symm

omit [DecidableEq ι] in
/-- Slot embeddings commuting with partners send local face paths to global paths. -/
theorem faceRelated_map_slots {u : Finset ι}
    (M : PerfectMatching (FaceSlots S t)) (N : PerfectMatching (FaceSlots S u))
    (e : FaceSlots S u → FaceSlots S t)
    (hface : ∀ x, (e x).1.1 = x.1.1)
    (hpartner : ∀ x, M.partner (e x) = e (N.partner x))
    {a b : ι} (h : FaceRelated N a b) : FaceRelated M a b := by
  refine Relation.EqvGen.eqvGen_le (r := FaceAdjacent N)
    (r' := Relation.EqvGen (FaceAdjacent M)) ?_ h
  rintro a b ⟨x, hxa, hxb⟩
  apply Relation.EqvGen.rel
  refine ⟨e x, (hface x).trans hxa, ?_⟩
  rw [hpartner]
  exact (hface (N.partner x)).trans hxb

/-- Every pair of faces of the support is connected by matching edges. -/
def Connected (M : PerfectMatching (FaceSlots S t)) : Prop :=
  ∀ a ∈ t, ∀ b ∈ t, FaceRelated M a b

/-- Restricting to a block preserves paths between faces in that block. -/
private theorem faceRelated_restrictMatching (P : Finpartition t)
    (M : PerfectMatching (FaceSlots S t)) (hP : Respects P M)
    (B : P.parts) {a b : ι} (ha : a ∈ B.1) (hb : b ∈ B.1)
    (h : FaceRelated M a b) : FaceRelated (restrictMatching P M hP B) a b := by
  let N := restrictMatching P M hP B
  let f (i : ι) := if i ∈ B.1 then i else a
  let r := Setoid.comap f (faceSetoid N)
  haveI : IsEquiv ι r.r := r.iseqv.isEquiv
  have hmap : Subrelation (FaceAdjacent M) r.r := by
    rintro _ _ ⟨⟨⟨i, hi⟩, x⟩, rfl, rfl⟩
    let z : FaceSlots S t := ⟨⟨i, hi⟩, x⟩
    have hj : (M.partner z).1.1 ∈ B.1 ↔ i ∈ B.1 := by
      rw [← P.part_eq_iff_mem B.2, ← P.part_eq_iff_mem B.2, hP z]
    change FaceRelated N (f i) (f (M.partner z).1.1)
    by_cases hiB : i ∈ B.1
    · simp only [f, if_pos hiB, if_pos (hj.mpr hiB)]
      exact Relation.EqvGen.rel _ _ ⟨⟨⟨i, hiB⟩, x⟩, rfl, rfl⟩
    · simp only [f, if_neg hiB, if_neg (mt hj.mp hiB)]
      exact faceRelated_refl N a
  change FaceRelated N a b
  have h' : FaceRelated N (f a) (f b) :=
    Relation.EqvGen.eqvGen_le (r := FaceAdjacent M) (r' := r.r) hmap h
  simpa only [f, if_pos ha, if_pos hb] using h'

/-- The actual restriction to each component is connected. -/
theorem connected_restrict_component (M : PerfectMatching (FaceSlots S t))
    (B : (componentPartition M).parts) :
    Connected (restrictMatching (componentPartition M) M (respects_componentPartition M) B) := by
  intro a ha b hb
  apply faceRelated_restrictMatching _ M _ B ha hb
  exact faceRelated_of_mem_component M B.2 ha hb

/-- Gluing connected local matchings has exactly the prescribed face components. -/
theorem componentPartition_glue_connected (P : Finpartition t)
    (A : ∀ B : P.parts, PerfectMatching (FaceSlots S B.1))
    (hA : ∀ B, Connected (A B)) : componentPartition (glueMatching P A) = P := by
  let M := glueMatching P A
  let Q := componentPartition M
  have hpart (a : ι) (ha : a ∈ t) : Q.part a = P.part a := by
    ext b
    change b ∈ (componentPartition M).part a ↔ b ∈ P.part a
    rw [mem_componentPart_iff]
    constructor
    · rintro ⟨_, hb, hab⟩
      rw [P.mem_part_iff_part_eq_part hb ha]
      exact (part_eq_of_faceRelated P M (glueMatching_respects P A) hab).symm
    · intro hb
      let B : P.parts := ⟨P.part a, P.part_mem.2 ha⟩
      refine ⟨ha, P.part_subset a hb, ?_⟩
      exact faceRelated_map_slots M (A B) (blockEmbedding P B) (fun _ => rfl)
        (glueMatching_partner_blockEmbedding P A B) (hA B a (P.mem_part ha) b hb)
  have image_part (R : Finpartition t) : t.image R.part = R.parts :=
    Finset.image_eq_iff_surjOn_mapsTo.mpr ⟨R.part_surjOn, fun _ ha => R.part_mem.2 ha⟩
  exact Finpartition.ext
    ((image_part Q).symm.trans ((Finset.image_congr hpart).trans (image_part P)))

/-- Matchings whose actual matching-edge face relation is connected. -/
def ConnectedMatching (S : ι → Type*) (t : Finset ι) :=
  {M : PerfectMatching (FaceSlots S t) // Connected M}

instance connectedMatchingFintype [∀ i, Fintype (S i)] :
    Fintype (ConnectedMatching S t) :=
  Fintype.ofFinite {M : PerfectMatching (FaceSlots S t) // Connected M}

/-- The actual component partition allows restriction to any of its blocks. -/
private theorem respects_of_componentPartition_eq
    (P : Finpartition t) (M : PerfectMatching (FaceSlots S t))
    (hM : componentPartition M = P) : Respects P M :=
  hM ▸ respects_componentPartition M

private theorem connected_restrict_of_componentPartition_eq
    (P : Finpartition t) (M : PerfectMatching (FaceSlots S t))
    (hM : componentPartition M = P) (B : P.parts) :
    Connected (restrictMatching P M (respects_of_componentPartition_eq P M hM) B) := by
  subst P
  exact connected_restrict_component M B

/-- For a fixed partition, restrict a matching to its connected blocks. -/
def componentFiberEquiv (P : Finpartition t) :
    {M : PerfectMatching (FaceSlots S t) // componentPartition M = P} ≃
      ∀ B : P.parts, ConnectedMatching S B.1 where
  toFun M B :=
    ⟨restrictMatching P M.1 (respects_of_componentPartition_eq P M.1 M.2) B,
      connected_restrict_of_componentPartition_eq P M.1 M.2 B⟩
  invFun A := ⟨glueMatching P (fun B => (A B).1),
    componentPartition_glue_connected P (fun B => (A B).1) (fun B => (A B).2)⟩
  left_inv M := Subtype.ext (glueMatching_restrictMatching P M.1 _)
  right_inv A := funext fun B =>
    Subtype.ext (restrictMatching_glueMatching P (fun B => (A B).1) B)

/-- Every matching has a unique partition of faces into components, together
with a connected matching on each block. -/
def connectedDecompositionEquiv (S : ι → Type*) (t : Finset ι) :
    PerfectMatching (FaceSlots S t) ≃
      Σ P : Finpartition t, ∀ B : P.parts, ConnectedMatching S B.1 :=
  (Equiv.sigmaFiberEquiv (componentPartition (S := S) (t := t))).symm.trans
    (Equiv.sigmaCongrRight componentFiberEquiv)

@[simp]
theorem connectedDecompositionEquiv_symm_apply
    (A : Σ P : Finpartition t, ∀ B : P.parts, ConnectedMatching S B.1) :
    (connectedDecompositionEquiv S t).symm A =
      glueMatching A.1 (fun B => (A.2 B).1) := rfl

end

end GinibreProducts.Cumulants.PairingComponents
