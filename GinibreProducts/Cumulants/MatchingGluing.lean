import GinibreProducts.Probability.WickMatching
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Partition.Finpartition

/-!
# Gluing and restricting perfect matchings along face partitions

The equivalence in this file is a concrete bijection: a matching preserving the
blocks of a finite face partition is exactly a matching on each block's slots.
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
  intro x
  let z := faceSlotsEquiv (S := S) P x
  have hx : blockEmbedding P z.1 z.2 = x :=
    (faceSlotsEquiv (S := S) P).symm_apply_apply x
  rw [← hx, glueMatching_partner_blockEmbedding]
  simp only [part_blockEmbedding]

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
  let z := faceSlotsEquiv (S := S) P x
  have hx : blockEmbedding P z.1 z.2 = x :=
    (faceSlotsEquiv (S := S) P).symm_apply_apply x
  rw [← hx, glueMatching_partner_blockEmbedding, restrictMatching_partner_blockEmbedding]

/-- Concrete restriction/gluing equivalence for all matchings preserving a partition. -/
def matchingAssemblyEquiv (P : Finpartition t) :
    {M : PerfectMatching (FaceSlots S t) // Respects P M} ≃
      ∀ B : P.parts, PerfectMatching (FaceSlots S B.1) where
  toFun M := restrictMatching P M.1 M.2
  invFun A := ⟨glueMatching P A, glueMatching_respects P A⟩
  left_inv M := Subtype.ext (glueMatching_restrictMatching P M.1 M.2)
  right_inv A := funext (restrictMatching_glueMatching P A)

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

end GinibreProducts.Cumulants.PairingComponents
