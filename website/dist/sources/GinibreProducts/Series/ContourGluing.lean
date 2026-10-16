import GinibreProducts.Series.ContourDecomposition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Fin

/-!
# Gluing the actual side occurrences of a first-spine forest

The side occurrences are the opening sides, their closing sides, and the
occurrences of the ordered child contours.  The position map puts each child
immediately before its closing side, and puts the last child after all closing
sides.  In particular, the first child ends before the first closing side.
-/

set_option autoImplicit false

namespace GinibreProducts.Series.TreeContour

/-- A matching on a finite line.  The last field excludes alternating chords.
At length zero its set of side occurrences is empty. -/
@[ext] structure LinearMatching (N : ℕ) where
  partner : Fin N → Fin N
  involutive : Function.Involutive partner
  no_fixed : ∀ a, partner a ≠ a
  noncrossing : ∀ a c, ¬ (a.val < c.val ∧ c.val < (partner a).val ∧
    (partner a).val < (partner c).val)

def emptyLinearMatching : LinearMatching 0 where
  partner := Fin.elim0
  involutive a := Fin.elim0 a
  no_fixed a := Fin.elim0 a
  noncrossing a := Fin.elim0 a

/-- The exact finite-line coordinates of a nonzero cyclic contour. -/
def contourFinEquiv (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun a := (a.val : ZMod N)
  invFun a := ⟨a.val, a.val_lt⟩
  left_inv a := by apply Fin.ext; exact ZMod.val_natCast_of_lt a.isLt
  right_inv a := by apply ZMod.val_injective N; exact ZMod.val_natCast_of_lt a.val_lt

@[simp] theorem contourFinEquiv_val (N : ℕ) [NeZero N] (a : Fin N) :
    (contourFinEquiv N a).val = a.val := ZMod.val_natCast_of_lt a.isLt

@[simp] theorem contourFinEquiv_symm_val (N : ℕ) [NeZero N] (a : ZMod N) :
    ((contourFinEquiv N).symm a).val = a.val := rfl

def Contour.toLinear {N : ℕ} [NeZero N] (T : Contour N) : LinearMatching N where
  partner a := (contourFinEquiv N).symm (T.partner (contourFinEquiv N a))
  involutive a := by simp only [Equiv.apply_symm_apply, T.involutive _,
    Equiv.symm_apply_apply]
  no_fixed a := by
    intro h
    apply T.no_fixed (contourFinEquiv N a)
    simpa only [Equiv.apply_symm_apply] using congrArg (contourFinEquiv N) h
  noncrossing a c := by
    intro h
    apply T.noncrossing (contourFinEquiv N a) (contourFinEquiv N c)
    apply crossing_of_val_order
    · simpa only [contourFinEquiv_val] using h.1
    · simpa only [contourFinEquiv_val, contourFinEquiv_symm_val] using h.2.1
    · simpa only [contourFinEquiv_symm_val] using h.2.2

/-- Involutivity turns a linear noncrossing proof into cyclic noncrossing. -/
theorem noncrossing_of_linear {N : ℕ} [NeZero N]
    (p : ZMod N → ZMod N) (hp : Function.Involutive p)
    (hn : ∀ a c, ¬ (a.val < c.val ∧ c.val < (p a).val ∧
      (p a).val < (p c).val)) :
    ∀ a c, ¬ Crossing a (p a) c (p c) := by
  intro a c h
  rcases (crossing_iff_val_order a (p a) c (p c)).1 h with h | h | h | h
  · exact hn a c h
  · exact hn c (p a) (by simpa only [hp a] using h)
  · exact hn (p a) (p c) (by simpa only [hp a, hp c] using h)
  · exact hn (p c) a (by simpa only [hp c] using h)

variable {K : ℕ}

/-- Total length of the children strictly before child `j`. -/
def spinePrefix (n : Fin (K + 1) → ℕ) (j : Fin (K + 1)) : ℕ :=
  ∑ i ∈ Finset.Iio j, n i

theorem spinePrefix_add_le (n : Fin (K + 1) → ℕ) {i j : Fin (K + 1)}
    (hij : i < j) : spinePrefix n i + n i ≤ spinePrefix n j := by
  have hi : i ∉ Finset.Iio i := by simp
  have hs : insert i (Finset.Iio i) ⊆ Finset.Iio j := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · subst x; exact Finset.mem_Iio.mpr hij
    · exact Finset.mem_Iio.mpr (lt_trans (Finset.mem_Iio.mp h) hij)
  have h := Finset.sum_le_sum_of_subset (f := n) hs
  simpa only [Finset.sum_insert hi, spinePrefix, Nat.add_comm] using h

theorem spinePrefix_add_le_sum (n : Fin (K + 1) → ℕ) (i : Fin (K + 1)) :
    spinePrefix n i + n i ≤ ∑ j, n j := by
  have hi : i ∉ Finset.Iio i := by simp
  have h := Finset.sum_le_sum_of_subset (f := n)
    (Finset.subset_univ (insert i (Finset.Iio i)))
  simpa only [Finset.sum_insert hi, spinePrefix, Nat.add_comm] using h

def spineChildStart (n : Fin (K + 1) → ℕ) (j : Fin (K + 1)) : ℕ :=
  K + j.val + spinePrefix n j

def spineChildEnd (n : Fin (K + 1) → ℕ) (j : Fin (K + 1)) : ℕ :=
  spineChildStart n j + n j

@[simp] theorem spinePrefix_zero (n : Fin (K + 1) → ℕ) : spinePrefix n 0 = 0 := by
  have hs : Finset.Iio (0 : Fin (K + 1)) = ∅ := by
    ext j
    simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false]
    exact not_lt_of_ge (Fin.zero_le j)
  simp only [spinePrefix, hs, Finset.sum_empty]

theorem spinePrefix_succ (n : Fin (K + 1) → ℕ) (i : Fin K) :
    spinePrefix n i.succ = spinePrefix n i.castSucc + n i.castSucc := by
  have hs : Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.ext_iff, Fin.lt_def,
      Fin.val_castSucc, Fin.val_succ]
    omega
  have hi : i.castSucc ∉ Finset.Iio i.castSucc := by simp
  simp only [spinePrefix, hs, Finset.sum_insert hi]
  omega

@[simp] theorem spineChildStart_zero (n : Fin (K + 1) → ℕ) :
    spineChildStart n 0 = K := by simp [spineChildStart]

theorem spineChildStart_succ (n : Fin (K + 1) → ℕ) (i : Fin K) :
    spineChildStart n i.succ = spineChildEnd n i.castSucc + 1 := by
  dsimp [spineChildStart, spineChildEnd]
  rw [spinePrefix_succ]
  omega

@[simp] theorem spineChildEnd_last (n : Fin (K + 1) → ℕ) :
    spineChildEnd n (Fin.last K) = 2 * K + ∑ j, n j := by
  have hs : insert (Fin.last K) (Finset.Iio (Fin.last K)) = Finset.univ := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_univ, iff_true,
      Fin.ext_iff, Fin.lt_def, Fin.val_last]
    have hj := j.isLt
    omega
  have hsum : (∑ j, n j) = n (Fin.last K) + spinePrefix n (Fin.last K) := by
    rw [← hs, Finset.sum_insert (by simp : Fin.last K ∉ Finset.Iio (Fin.last K))]
    rfl
  dsimp [spineChildEnd, spineChildStart]
  rw [hsum]
  omega

theorem spineChildEnd_lt_start (n : Fin (K + 1) → ℕ)
    {i j : Fin (K + 1)} (hij : i < j) :
    spineChildEnd n i < spineChildStart n j := by
  have h := spinePrefix_add_le n hij
  have hij' : i.val < j.val := hij
  dsimp [spineChildStart, spineChildEnd]
  omega

theorem spineChildStart_le_end (n : Fin (K + 1) → ℕ) (j : Fin (K + 1)) :
    spineChildStart n j ≤ spineChildEnd n j := by
  dsimp [spineChildEnd]; omega

theorem spineChildEnd_le_length (n : Fin (K + 1) → ℕ) (j : Fin (K + 1)) :
    spineChildEnd n j ≤ 2 * K + ∑ i, n i := by
  have h := spinePrefix_add_le_sum n j
  have hj := j.isLt
  dsimp [spineChildEnd, spineChildStart]
  omega

theorem spineChildEnd_lt_length (n : Fin (K + 1) → ℕ) (j : Fin K) :
    spineChildEnd n j.castSucc < 2 * K + ∑ i, n i := by
  have h := spinePrefix_add_le_sum n j.castSucc
  have hj := j.isLt
  dsimp [spineChildEnd, spineChildStart]
  omega

/-- Openings, their closing sides, and the literal child-side occurrences. -/
abbrev SpineSlot (K : ℕ) (n : Fin (K + 1) → ℕ) :=
  Fin K ⊕ (Fin K ⊕ (Σ j : Fin (K + 1), Fin (n j)))

def spineSlotPosition (n : Fin (K + 1) → ℕ) : SpineSlot K n → ℕ
  | .inl i => i.val
  | .inr (.inl i) => spineChildEnd n (Fin.rev i).castSucc
  | .inr (.inr ⟨j, x⟩) => spineChildStart n j + x.val

theorem spineSlotPosition_lt (n : Fin (K + 1) → ℕ) (a : SpineSlot K n) :
    spineSlotPosition n a < 2 * K + ∑ i, n i := by
  rcases a with i | (i | ⟨j, x⟩)
  · dsimp [spineSlotPosition]; have hi := i.isLt; omega
  · exact spineChildEnd_lt_length n (Fin.rev i)
  · have h := spineChildEnd_le_length n j
    have hx := x.isLt
    dsimp [spineSlotPosition, spineChildEnd] at *
    omega

theorem spineSlotPosition_injective (n : Fin (K + 1) → ℕ) :
    Function.Injective (spineSlotPosition n) := by
  have hstart (j : Fin (K + 1)) : K ≤ spineChildStart n j := by
    dsimp [spineChildStart]; omega
  have hend (j : Fin (K + 1)) : K ≤ spineChildEnd n j :=
    le_trans (hstart j) (spineChildStart_le_end n j)
  have hchild (j : Fin (K + 1)) (x : Fin (n j)) :
      spineChildStart n j + x.val < spineChildEnd n j := by
    dsimp [spineChildEnd]; exact Nat.add_lt_add_left x.isLt _
  have hends : Function.Injective (spineChildEnd n) := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · have := spineChildEnd_lt_start n hij
      have := spineChildStart_le_end n j
      omega
    · exact hij
    · have := spineChildEnd_lt_start n hij
      have := spineChildStart_le_end n i
      omega
  have hne (i j : Fin (K + 1)) (x : Fin (n j)) :
      spineChildEnd n i ≠ spineChildStart n j + x.val := by
    rcases lt_trichotomy i j with hij | hij | hij
    · have := spineChildEnd_lt_start n hij; omega
    · subst j; have := hchild i x; omega
    · have := spineChildEnd_lt_start n hij
      have := spineChildStart_le_end n i
      have := hchild j x
      omega
  intro a b h
  rcases a with i | (i | ⟨j, x⟩) <;>
    rcases b with i' | (i' | ⟨j', x'⟩)
  · exact congrArg Sum.inl (Fin.ext h)
  · have hi := i.isLt; have := hend (Fin.rev i').castSucc
    dsimp [spineSlotPosition] at h; omega
  · have hi := i.isLt; have := hstart j'
    dsimp [spineSlotPosition] at h; omega
  · have hi := i'.isLt; have := hend (Fin.rev i).castSucc
    dsimp [spineSlotPosition] at h; omega
  · have he := hends h
    have hr : Fin.rev i = Fin.rev i' := Fin.castSucc_injective K he
    have hi : i = i' := Fin.rev_injective hr
    subst i'; rfl
  · exact False.elim (hne (Fin.rev i).castSucc j' x' h)
  · have hi := i'.isLt; have := hstart j
    dsimp [spineSlotPosition] at h; omega
  · exact False.elim (hne (Fin.rev i').castSucc j x h.symm)
  · have hj : j = j' := by
      rcases lt_trichotomy j j' with hij | hij | hij
      · have := spineChildEnd_lt_start n hij
        have := hchild j x
        dsimp [spineSlotPosition] at h
        omega
      · exact hij
      · have := spineChildEnd_lt_start n hij
        have := hchild j' x'
        dsimp [spineSlotPosition] at h
        omega
    subst j'
    have hx : x = x' := by apply Fin.ext; dsimp [spineSlotPosition] at h; omega
    subst x'; rfl

/-- Ordered coordinates on all occurrences, with no quotient by tree symmetry. -/
noncomputable def spineSlotEquiv (n : Fin (K + 1) → ℕ) :
    SpineSlot K n ≃ Fin (2 * K + ∑ i, n i) := by
  classical
  let f : SpineSlot K n → Fin (2 * K + ∑ i, n i) :=
    fun a => ⟨spineSlotPosition n a, spineSlotPosition_lt n a⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).2
  constructor
  · intro a b h
    exact spineSlotPosition_injective n (congrArg Fin.val h)
  · simp only [SpineSlot, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    omega

@[simp] theorem spineSlotEquiv_val (n : Fin (K + 1) → ℕ) (a : SpineSlot K n) :
    (spineSlotEquiv n a).val = spineSlotPosition n a := rfl

/-- The root spine swaps each opening with its own closing side.  Child
occurrences keep their actual local partner. -/
def spineSlotPartner (n : Fin (K + 1) → ℕ) (T : ∀ j, LinearMatching (n j)) :
    SpineSlot K n → SpineSlot K n
  | .inl i => .inr (.inl i)
  | .inr (.inl i) => .inl i
  | .inr (.inr ⟨j, x⟩) => .inr (.inr ⟨j, (T j).partner x⟩)

theorem spineSlotPartner_involutive (n : Fin (K + 1) → ℕ)
    (T : ∀ j, LinearMatching (n j)) : Function.Involutive (spineSlotPartner n T) := by
  rintro (i | (i | ⟨j, x⟩))
  · rfl
  · rfl
  · simp only [spineSlotPartner, (T j).involutive x]

theorem spineSlotPartner_no_fixed (n : Fin (K + 1) → ℕ)
    (T : ∀ j, LinearMatching (n j)) (a : SpineSlot K n) :
    spineSlotPartner n T a ≠ a := by
  rcases a with i | (i | ⟨j, x⟩)
  · simp [spineSlotPartner]
  · simp [spineSlotPartner]
  · intro h
    have he : (T j).partner x = x := by
      simpa only [spineSlotPartner, Sum.inr.injEq, Sigma.mk.inj_iff,
        heq_eq_eq, true_and] using h
    exact (T j).no_fixed x he

theorem spineSlotPartner_noncrossing (n : Fin (K + 1) → ℕ)
    (T : ∀ j, LinearMatching (n j)) (a c : SpineSlot K n) :
    ¬ (spineSlotPosition n a < spineSlotPosition n c ∧
      spineSlotPosition n c < spineSlotPosition n (spineSlotPartner n T a) ∧
      spineSlotPosition n (spineSlotPartner n T a) <
        spineSlotPosition n (spineSlotPartner n T c)) := by
  have hstart (j : Fin (K + 1)) : K ≤ spineChildStart n j := by
    dsimp [spineChildStart]; omega
  have hend (j : Fin (K + 1)) : K ≤ spineChildEnd n j :=
    le_trans (hstart j) (spineChildStart_le_end n j)
  have hchild (j : Fin (K + 1)) (x : Fin (n j)) :
      spineChildStart n j + x.val < spineChildEnd n j := by
    dsimp [spineChildEnd]; exact Nat.add_lt_add_left x.isLt _
  intro h
  rcases a with i | (i | ⟨j, x⟩) <;>
    rcases c with i' | (i' | ⟨j', x'⟩) <;>
    dsimp [spineSlotPosition, spineSlotPartner] at h
  · have hij : (Fin.rev i').castSucc < (Fin.rev i).castSucc := by
      have hi := i.isLt
      have hi' := i'.isLt
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_rev]
      omega
    have := spineChildEnd_lt_start n hij
    have := spineChildStart_le_end n (Fin.rev i).castSucc
    omega
  · have hi' := i'.isLt; have := hend (Fin.rev i).castSucc; omega
  · rcases lt_trichotomy j' (Fin.rev i).castSucc with hij | hij | hij
    · have := spineChildEnd_lt_start n hij
      have := hchild j' ((T j').partner x')
      have := spineChildStart_le_end n (Fin.rev i).castSucc
      omega
    · subst j'; have := hchild (Fin.rev i).castSucc ((T _).partner x'); omega
    · have := spineChildEnd_lt_start n hij; omega
  · have hi := i.isLt; have := hend (Fin.rev i).castSucc; omega
  · have hi := i.isLt; have := hend (Fin.rev i).castSucc; omega
  · have hi := i.isLt; have := hend (Fin.rev i).castSucc; omega
  · have hi' := i'.isLt; have := hstart j; omega
  · have hi' := i'.isLt; have := hstart j; omega
  · rcases lt_trichotomy j j' with hij | hij | hij
    · have := spineChildEnd_lt_start n hij
      have := hchild j ((T j).partner x)
      omega
    · subst j'
      exact (T j).noncrossing x x' (by omega)
    · have := spineChildEnd_lt_start n hij
      have := hchild j' x'
      omega

/-- Transport a literal occurrence matching through a bijection of positions. -/
def contourAlongEquiv {S : Type*} {N : ℕ} (e : S ≃ ZMod N)
    (p : S → S) (hp : Function.Involutive p) (hf : ∀ a, p a ≠ a)
    (hn : ∀ a c, ¬ Crossing (e a) (e (p a)) (e c) (e (p c))) : Contour N where
  partner a := e (p (e.symm a))
  involutive a := by simp only [Equiv.symm_apply_apply, hp _, Equiv.apply_symm_apply]
  no_fixed a := by
    intro h
    apply hf (e.symm a)
    simpa only [Equiv.symm_apply_apply] using congrArg e.symm h
  noncrossing a c := by
    simpa only [Equiv.apply_symm_apply] using hn (e.symm a) (e.symm c)

@[simp] theorem contourAlongEquiv_partner {S : Type*} {N : ℕ}
    (e : S ≃ ZMod N) (p : S → S) (hp : Function.Involutive p)
    (hf : ∀ a, p a ≠ a)
    (hn : ∀ a c, ¬ Crossing (e a) (e (p a)) (e c) (e (p c))) (a : S) :
    (contourAlongEquiv e p hp hf hn).partner (e a) = e (p a) := by
  simp only [contourAlongEquiv, Equiv.symm_apply_apply]

/-- The generic uncolored glue on a finite line, including empty children. -/
noncomputable def glueSpineLinear (n : Fin (K + 1) → ℕ)
    (T : ∀ j, LinearMatching (n j)) : LinearMatching (2 * K + ∑ j, n j) := by
  let e := spineSlotEquiv n
  let p := spineSlotPartner n T
  refine ⟨fun a => e (p (e.symm a)), ?_, ?_, ?_⟩
  · intro a
    change e (p (e.symm (e (p (e.symm a))))) = a
    rw [Equiv.symm_apply_apply]
    dsimp [p]
    rw [spineSlotPartner_involutive _ _ _, Equiv.apply_symm_apply]
  · intro a h
    apply spineSlotPartner_no_fixed n T (e.symm a)
    simpa only [Equiv.symm_apply_apply] using congrArg e.symm h
  · intro a c h
    have hn := spineSlotPartner_noncrossing n T (e.symm a) (e.symm c)
    apply hn
    have ha : spineSlotPosition n (e.symm a) = a.val := by
      rw [← spineSlotEquiv_val]
      exact congrArg Fin.val (e.apply_symm_apply a)
    have hc : spineSlotPosition n (e.symm c) = c.val := by
      rw [← spineSlotEquiv_val]
      exact congrArg Fin.val (e.apply_symm_apply c)
    rw [ha, hc]
    simpa only [e, p, spineSlotEquiv_val] using h

@[simp] theorem glueSpineLinear_partner_slot (n : Fin (K + 1) → ℕ)
    (T : ∀ j, LinearMatching (n j)) (a : SpineSlot K n) :
    (glueSpineLinear n T).partner (spineSlotEquiv n a) =
      spineSlotEquiv n (spineSlotPartner n T a) := by
  simp only [glueSpineLinear, Equiv.symm_apply_apply]

/-- A finite linear matching is the same actual noncrossing matching when its
positions are read cyclically. -/
def LinearMatching.toContour {N : ℕ} [NeZero N] (T : LinearMatching N) : Contour N :=
  contourAlongEquiv (contourFinEquiv N) T.partner T.involutive T.no_fixed (by
    intro a c h
    rcases (crossing_iff_val_order _ _ _ _).1 h with h | h | h | h
    · exact T.noncrossing a c (by simpa only [contourFinEquiv_val] using h)
    · exact T.noncrossing c (T.partner a) (by
        simpa only [T.involutive a, contourFinEquiv_val] using h)
    · exact T.noncrossing (T.partner a) (T.partner c) (by
        simpa only [T.involutive a, T.involutive c, contourFinEquiv_val] using h)
    · exact T.noncrossing (T.partner c) a (by
        simpa only [T.involutive c, contourFinEquiv_val] using h))

@[simp] theorem LinearMatching.toContour_partner {N : ℕ} [NeZero N]
    (T : LinearMatching N) (a : Fin N) :
    T.toContour.partner (contourFinEquiv N a) = contourFinEquiv N (T.partner a) :=
  contourAlongEquiv_partner _ _ _ _ _ a

@[simp] theorem Contour.toLinear_toContour {N : ℕ} [NeZero N] (T : Contour N) :
    T.toLinear.toContour = T := by
  apply Contour.ext
  funext a
  obtain ⟨b, rfl⟩ := (contourFinEquiv N).surjective a
  rw [LinearMatching.toContour_partner]
  simp only [Contour.toLinear, Equiv.apply_symm_apply]

@[simp] theorem LinearMatching.toContour_toLinear {N : ℕ} [NeZero N]
    (T : LinearMatching N) : T.toContour.toLinear = T := by
  apply LinearMatching.ext
  funext a
  change (contourFinEquiv N).symm (T.toContour.partner (contourFinEquiv N a)) =
    T.partner a
  rw [LinearMatching.toContour_partner, Equiv.symm_apply_apply]

/-- A zero-size child has no side occurrences; every positive child retains
the exact partner of its given cyclic contour. -/
def ginibreChildLinear (K : ℕ) [NeZero K] (phase : ZMod (2 * K))
    (d : ℕ) (T : GinibreContour K phase d) : LinearMatching (2 * K * d) := by
  cases d with
  | zero => simpa only [Nat.mul_zero] using emptyLinearMatching
  | succ d => exact T.1.toLinear

theorem ginibreChildLinear_compatible (K : ℕ) [NeZero K]
    (phase : ZMod (2 * K)) (d : ℕ) (T : GinibreContour K phase d)
    (a : Fin (2 * K * d)) :
    ginibreLetter K (phase + (a.val : ZMod (2 * K))) =
      reverseLetter (ginibreLetter K
        (phase + ((ginibreChildLinear K phase d T).partner a).val)) := by
  cases d with
  | zero => exact Fin.elim0 (Fin.cast (Nat.mul_zero (2 * K)) a)
  | succ d =>
    have h := T.2 (contourFinEquiv (2 * K * (d + 1)) a)
    simpa only [periodMap_apply_val, contourFinEquiv_val, ginibreChildLinear,
      Contour.toLinear, contourFinEquiv_symm_val] using h

def spineChildLengths (d : Fin (K + 1) → ℕ) : Fin (K + 1) → ℕ :=
  fun j => 2 * K * d j

theorem spineChildLengths_total (d : Fin (K + 1) → ℕ) :
    2 * K + ∑ j, spineChildLengths d j = 2 * K * ((∑ j, d j) + 1) := by
  simp only [spineChildLengths, ← Finset.mul_sum, Nat.mul_add, Nat.mul_one]
  omega

@[simp] theorem spinePrefix_cast (d : Fin (K + 1) → ℕ) (j : Fin (K + 1)) :
    (spinePrefix (spineChildLengths d) j : ZMod (2 * K)) = 0 := by
  simp [spinePrefix, spineChildLengths, Nat.cast_sum, Nat.cast_mul]

@[simp] theorem spineChildStart_cast (d : Fin (K + 1) → ℕ) (j : Fin (K + 1)) :
    (spineChildStart (spineChildLengths d) j : ZMod (2 * K)) =
      ((K + j.val : ℕ) : ZMod (2 * K)) := by
  simp only [spineChildStart, Nat.cast_add, spinePrefix_cast, add_zero]

@[simp] theorem spineChildEnd_cast (d : Fin (K + 1) → ℕ) (j : Fin (K + 1)) :
    (spineChildEnd (spineChildLengths d) j : ZMod (2 * K)) =
      ((K + j.val : ℕ) : ZMod (2 * K)) := by
  simp [spineChildEnd, Nat.cast_add, spineChildLengths, Nat.cast_mul]

/-- Positions in the contour obtained by attaching the given ordered forest. -/
noncomputable def ginibreSpineSlotEquiv (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ) :
    SpineSlot K (spineChildLengths d) ≃ ZMod (2 * K * ((∑ j, d j) + 1)) :=
  ((spineSlotEquiv (spineChildLengths d)).trans
    (finCongr (spineChildLengths_total d))).trans
      (contourFinEquiv (2 * K * ((∑ j, d j) + 1)))

@[simp] theorem ginibreSpineSlotEquiv_val (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ) (a : SpineSlot K (spineChildLengths d)) :
    (ginibreSpineSlotEquiv K d a).val = spineSlotPosition (spineChildLengths d) a := by
  simp only [ginibreSpineSlotEquiv, Equiv.trans_apply, contourFinEquiv_val,
    finCongr_apply, Fin.val_cast, spineSlotEquiv_val]

theorem ginibreSpineSlotEquiv_eq_natCast (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ) (a : SpineSlot K (spineChildLengths d)) :
    ginibreSpineSlotEquiv K d a =
      (spineSlotPosition (spineChildLengths d) a :
        ZMod (2 * K * ((∑ j, d j) + 1))) := by
  apply ZMod.val_injective _
  rw [ginibreSpineSlotEquiv_val, ZMod.val_natCast_of_lt]
  simpa only [← spineChildLengths_total d] using
    spineSlotPosition_lt (spineChildLengths d) a

@[simp] theorem ginibreSpineSlotEquiv_opening (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ) (i : Fin K) :
    ginibreSpineSlotEquiv K d (.inl i) = ascendingSlot K ((∑ j, d j) + 1) i := by
  rw [ginibreSpineSlotEquiv_eq_natCast]
  rfl

@[simp] theorem ginibreSpineSlotEquiv_closing (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ) (i : Fin K) :
    ginibreSpineSlotEquiv K d (.inr (.inl i)) =
      ((spineChildEnd (spineChildLengths d) (Fin.rev i).castSucc : ℕ) :
        ZMod (2 * K * ((∑ j, d j) + 1))) := by
  rw [ginibreSpineSlotEquiv_eq_natCast]
  rfl

@[simp] theorem ginibreSpineSlotEquiv_child (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ) (j : Fin (K + 1)) (x : Fin (spineChildLengths d j)) :
    ginibreSpineSlotEquiv K d (.inr (.inr ⟨j, x⟩)) =
      ((spineChildStart (spineChildLengths d) j + x.val : ℕ) :
        ZMod (2 * K * ((∑ j, d j) + 1))) := by
  rw [ginibreSpineSlotEquiv_eq_natCast]
  rfl

def ginibreSpineChildren (K : ℕ) [NeZero K] (d : Fin (K + 1) → ℕ)
    (T : ∀ j, GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (d j)) :
    ∀ j, LinearMatching (spineChildLengths d j) :=
  fun j => ginibreChildLinear K ((K + j.val : ℕ) : ZMod (2 * K)) (d j) (T j)

theorem ginibreSpineSlot_noncrossing (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ)
    (T : ∀ j, GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (d j)) :
    ∀ a c : SpineSlot K (spineChildLengths d),
      ¬ Crossing (ginibreSpineSlotEquiv K d a)
        (ginibreSpineSlotEquiv K d
          (spineSlotPartner _ (ginibreSpineChildren K d T) a))
        (ginibreSpineSlotEquiv K d c)
        (ginibreSpineSlotEquiv K d
          (spineSlotPartner _ (ginibreSpineChildren K d T) c)) := by
  let e := ginibreSpineSlotEquiv K d
  let p := spineSlotPartner (spineChildLengths d) (ginibreSpineChildren K d T)
  let q : ZMod (2 * K * ((∑ j, d j) + 1)) → ZMod (2 * K * ((∑ j, d j) + 1)) :=
    fun a => e (p (e.symm a))
  have hq : Function.Involutive q := by
    intro a
    dsimp [q]
    rw [Equiv.symm_apply_apply]
    dsimp [p]
    rw [spineSlotPartner_involutive _ _ _, Equiv.apply_symm_apply]
  have hn : ∀ a c, ¬ (a.val < c.val ∧ c.val < (q a).val ∧
      (q a).val < (q c).val) := by
    intro a c h
    have h' := spineSlotPartner_noncrossing (spineChildLengths d)
      (ginibreSpineChildren K d T) (e.symm a) (e.symm c)
    apply h'
    have ha : spineSlotPosition (spineChildLengths d) (e.symm a) = a.val := by
      rw [← ginibreSpineSlotEquiv_val K d]
      exact congrArg ZMod.val (e.apply_symm_apply a)
    have hc : spineSlotPosition (spineChildLengths d) (e.symm c) = c.val := by
      rw [← ginibreSpineSlotEquiv_val K d]
      exact congrArg ZMod.val (e.apply_symm_apply c)
    rw [ha, hc]
    simpa only [q, e, p, ginibreSpineSlotEquiv_val] using h
  intro a c
  have h := noncrossing_of_linear q hq hn (e a) (e c)
  simpa only [q, Equiv.symm_apply_apply] using h

/-- Glue the forest into its actual noncrossing contour matching. -/
noncomputable def glueSpineContour (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ)
    (T : ∀ j, GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (d j)) :
    Contour (2 * K * ((∑ j, d j) + 1)) :=
  contourAlongEquiv (ginibreSpineSlotEquiv K d)
    (spineSlotPartner _ (ginibreSpineChildren K d T))
    (spineSlotPartner_involutive _ _) (spineSlotPartner_no_fixed _ _)
    (ginibreSpineSlot_noncrossing K d T)

@[simp] theorem glueSpineContour_partner_slot (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ)
    (T : ∀ j, GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (d j))
    (a : SpineSlot K (spineChildLengths d)) :
    (glueSpineContour K d T).partner (ginibreSpineSlotEquiv K d a) =
      ginibreSpineSlotEquiv K d
        (spineSlotPartner _ (ginibreSpineChildren K d T) a) :=
  contourAlongEquiv_partner _ _ _ _ _ a

@[simp] theorem ginibreSpineSlotEquiv_periodMap (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ) (a : SpineSlot K (spineChildLengths d)) :
    periodMap K ((∑ j, d j) + 1) (ginibreSpineSlotEquiv K d a) =
      (spineSlotPosition (spineChildLengths d) a : ZMod (2 * K)) := by
  rw [periodMap_apply_val, ginibreSpineSlotEquiv_val]

theorem ginibreLetter_open_close (K : ℕ) [NeZero K] (i : Fin K) :
    ginibreLetter K (i.val : ZMod (2 * K)) = reverseLetter
      (ginibreLetter K ((K + (Fin.rev i).val : ℕ) : ZMod (2 * K))) := by
  apply (ginibreLetter_eq_reverse_iff K _ _).2
  have hi := i.isLt
  have hr := (Fin.rev i).isLt
  rw [ZMod.val_natCast_of_lt (by omega : i.val < 2 * K),
    ZMod.val_natCast_of_lt (by omega : K + (Fin.rev i).val < 2 * K)]
  simp only [Fin.val_rev]
  omega

/-- The glued matching reads the literal triangular word.  Each child starts
at phase `K+j`; no rotation or choice of an equal-colored corner is used. -/
theorem glueSpineContour_compatible (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ)
    (T : ∀ j, GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (d j)) :
    Compatible (periodMap K ((∑ j, d j) + 1)) (ginibreLetter K) reverseLetter 0
      (glueSpineContour K d T) := by
  intro a
  obtain ⟨s, rfl⟩ := (ginibreSpineSlotEquiv K d).surjective a
  rw [glueSpineContour_partner_slot]
  simp only [zero_add, ginibreSpineSlotEquiv_periodMap]
  rcases s with i | (i | ⟨j, x⟩)
  · simpa only [spineSlotPosition, spineSlotPartner, spineChildEnd_cast,
      Fin.val_castSucc] using ginibreLetter_open_close K i
  · have h := congrArg reverseLetter (ginibreLetter_open_close K i)
    simpa only [reverseLetter_involutive, spineSlotPosition, spineSlotPartner,
      spineChildEnd_cast, Fin.val_castSucc] using h.symm
  · simpa only [spineSlotPosition, spineSlotPartner, Nat.cast_add,
      spineChildStart_cast, ginibreSpineChildren] using
        ginibreChildLinear_compatible K ((K + j.val : ℕ) : ZMod (2 * K))
          (d j) (T j) x

/-- Glue an arbitrary ordered forest of raw-phase children.  Its size is one
plus the sum of the child sizes. -/
noncomputable def glueGinibreContour (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ)
    (T : ∀ j, GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (d j)) :
    NonemptyGinibreContour K ((∑ j, d j) + 1) 0 :=
  ⟨glueSpineContour K d T, glueSpineContour_compatible K d T⟩

@[simp] theorem glueGinibreContour_partner_opening (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ)
    (T : ∀ j, GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (d j))
    (i : Fin K) :
    (glueGinibreContour K d T).1.partner (ascendingSlot K ((∑ j, d j) + 1) i) =
      ((spineChildEnd (spineChildLengths d) (Fin.rev i).castSucc : ℕ) :
        ZMod (2 * K * ((∑ j, d j) + 1))) := by
  rw [← ginibreSpineSlotEquiv_opening K d i]
  change (glueSpineContour K d T).partner _ = _
  rw [glueSpineContour_partner_slot]
  apply ZMod.val_injective _
  rw [ginibreSpineSlotEquiv_val, ZMod.val_natCast_of_lt]
  · rfl
  · simpa only [← spineChildLengths_total d] using
      spineChildEnd_lt_length (spineChildLengths d) (Fin.rev i)

@[simp] theorem glueGinibreContour_partner_child (K : ℕ) [NeZero K]
    (d : Fin (K + 1) → ℕ)
    (T : ∀ j, GinibreContour K ((K + j.val : ℕ) : ZMod (2 * K)) (d j))
    (j : Fin (K + 1)) (x : Fin (spineChildLengths d j)) :
    (glueGinibreContour K d T).1.partner
      (((spineChildStart (spineChildLengths d) j + x.val : ℕ) :
        ZMod (2 * K * ((∑ i, d i) + 1)))) =
      (((spineChildStart (spineChildLengths d) j +
        ((ginibreSpineChildren K d T j).partner x).val : ℕ) :
          ZMod (2 * K * ((∑ i, d i) + 1)))) := by
  rw [← ginibreSpineSlotEquiv_child]
  change (glueSpineContour K d T).partner _ = _
  rw [glueSpineContour_partner_slot]
  exact ginibreSpineSlotEquiv_child K d j _

end GinibreProducts.Series.TreeContour
