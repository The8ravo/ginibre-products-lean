import GinibreProducts.Ribbon.CycleBlockWords
import GinibreProducts.Ribbon.CycleBlockContourData
import GinibreProducts.Ribbon.CycleColoredContours

/-!
# Lower-rooted height words and actual block data

The length is retained while cutting a word into its literal lower-to-lower
blocks. Forgetting that length loses no data: it is the sum of the actual
canonical block lengths. No rotation or colour-period quotient is taken.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Ribbon.CycleRootedBlockWords
noncomputable section
attribute [local instance] Classical.propDecidable

open CycleBlockWords CycleColorBlocks CycleBlockContourCounting ColorChain

variable {K r L : ℕ}

/-- The general packet's height word with its actual number of lower turns. -/
abbrev WordAt (K r L : ℕ) :=
  {W : CycleColoredContours.HeightWord K L //
    IsLower W.colors 0 ∧ Nat.card (lowerSet W.colors) = r}

/-- The original circuit length is part of the source data. -/
abbrev Words (K r : ℕ) := Sigma fun L : ℕ => WordAt K r L

namespace RootedBlockData

def blockLength (B : RootedBlockData K r) (t : Fin r) : ℕ :=
  canonicalLength (B.lower t).val (B.lower (finRotate r t)).val (B.upper t).val.val

def totalLength (B : RootedBlockData K r) : ℕ := ∑ t, blockLength B t

theorem blockLength_two_le (B : RootedBlockData K r) (t : Fin r) :
    2 ≤ blockLength B t := by
  have hl := (B.upper t).property.1
  have hr := (B.upper t).property.2
  unfold blockLength canonicalLength
  omega

theorem totalLength_pos (B : RootedBlockData K r) (hr : 0 < r) :
    0 < totalLength B := by
  let t : Fin r := ⟨0, hr⟩
  have h := Finset.single_le_sum (fun u _ => Nat.zero_le (blockLength B u))
    (Finset.mem_univ t)
  have ht := blockLength_two_le B t
  unfold totalLength
  omega

/-- The block list carries exactly its derived length. -/
def toBlockList (B : RootedBlockData K r) : BlockList K r (totalLength B) where
  lower := B.lower
  upper t := (B.upper t).val
  upper_gt t := max_lt_iff.mpr (B.upper t).property
  length_sum := rfl

end RootedBlockData

namespace BlockList

def toRootedBlockData (B : BlockList K r L) : RootedBlockData K r where
  lower := B.lower
  upper t := ⟨B.upper t, max_lt_iff.mp (B.upper_gt t)⟩

theorem toRootedBlockData_totalLength (B : BlockList K r L) :
    RootedBlockData.totalLength (toRootedBlockData B) = L := B.length_sum

theorem length_pos_of_blocks (B : BlockList K r L) (hr : 0 < r) : 0 < L := by
  rw [← toRootedBlockData_totalLength B]
  exact RootedBlockData.totalLength_pos (toRootedBlockData B) hr

end BlockList

def wordAtEquivActual (K r L : ℕ) (hL : 0 < L) :
    WordAt K r L ≃ ActualRootedWords K r L where
  toFun W := ⟨W.val.colors, W.val.unitSteps, W.property⟩
  invFun W := ⟨⟨hL, W.val, W.property.1⟩, W.property.2⟩
  left_inv W := by
    apply Subtype.ext
    cases W.val
    rfl
  right_inv W := Subtype.ext rfl

/-- Cut and closure also cover the empty-length fibre, which is impossible
on either side when there is a lower occurrence. -/
def wordAtEquivBlockList (K r L : ℕ) (hr : 0 < r) :
    WordAt K r L ≃ BlockList K r L := by
  by_cases hL : 0 < L
  · letI : NeZero L := ⟨Nat.ne_of_gt hL⟩
    letI : NeZero r := ⟨Nat.ne_of_gt hr⟩
    exact (wordAtEquivActual K r L hL).trans
      (actualRootedWordsEquivBlockList K r L)
  · letI : IsEmpty (WordAt K r L) := ⟨fun W => hL W.val.length_pos⟩
    letI : IsEmpty (BlockList K r L) :=
      ⟨fun B => hL (BlockList.length_pos_of_blocks B hr)⟩
    exact Equiv.equivOfIsEmpty _ _

/-- Forgetting the length of the literal block list is invertible. -/
def blockListsEquivData (K r : ℕ) :
    (Sigma fun L : ℕ => BlockList K r L) ≃ RootedBlockData K r where
  toFun p := BlockList.toRootedBlockData p.2
  invFun B := ⟨RootedBlockData.totalLength B, RootedBlockData.toBlockList B⟩
  left_inv p := by
    rcases p with ⟨L, ⟨lower, upper, hgt, hlen⟩⟩
    cases hlen
    rfl
  right_inv B := by
    cases B
    rfl

/-- Exact reindexing of all lower-rooted words, including their full length. -/
def wordsEquivData (K r : ℕ) (hr : 0 < r) : Words K r ≃ RootedBlockData K r :=
  (Equiv.sigmaCongrRight fun L => wordAtEquivBlockList K r L hr).trans
    (blockListsEquivData K r)

theorem finite_words (hr : 0 < r) : Finite (Words K r) :=
  Finite.of_injective (wordsEquivData K r hr) (wordsEquivData K r hr).injective

theorem natCard_words (hr : 0 < r) :
    Nat.card (Words K r) = Nat.card (RootedBlockData K r) :=
  Nat.card_congr (wordsEquivData K r hr)

end
end GinibreProducts.Ribbon.CycleRootedBlockWords
