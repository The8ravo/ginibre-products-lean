import GinibreProducts.Ribbon.BoundaryExpansionIntervals

/-!
# Uniqueness of the original positions in an expanded boundary

Two full charts conjugate the literal expanded successors to the same
original successor. If every labelled last position has the same original
image, their retained subsets agree. Positive first return then determines
each full block width, and iteration from the preceding retained position
determines every finite coordinate. No interior length is required to be
positive, and the argument also applies to a singleton core circuit.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing
noncomputable section

open FirstReturn

variable {α β : Type}

private theorem boundaryChart_iterate (p : Equiv.Perm α) (ℓ : α → ℕ)
    (q : Equiv.Perm β) (e : BoundarySlots ℓ ≃ β)
    (he : ∀ x, e (boundaryExpandNext ℓ p x) = q (e x))
    (x : BoundarySlots ℓ) (n : ℕ) :
    e (((boundaryExpandNext ℓ p)^[n]) x) = (q^[n]) (e x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', he, ih, Function.iterate_succ_apply']

private theorem boundaryChart_mem_retained (ℓ : α → ℕ)
    (e : BoundarySlots ℓ ≃ β) (x : BoundarySlots ℓ) :
    x ∈ boundaryRetainedSet ℓ ↔ e x ∈ e '' boundaryRetainedSet ℓ := by
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    exact e.injective hxy ▸ hy

private theorem boundaryChart_firstReturn (p : Equiv.Perm α) (ℓ : α → ℕ)
    (q : Equiv.Perm β) (e : BoundarySlots ℓ ≃ β)
    (he : ∀ x, e (boundaryExpandNext ℓ p x) = q (e x)) (a : α) :
    IsFirst q (e '' boundaryRetainedSet ℓ)
      (e (boundaryLastEmbedding ℓ (p.symm a))) (ℓ a + 1) := by
  have hraw := boundaryExpand_firstReturn_previous ℓ p a
  refine ⟨hraw.pos, ?_, ?_⟩
  · rw [← boundaryChart_iterate p ℓ q e he]
    exact (boundaryChart_mem_retained ℓ e _).mp hraw.hit
  · intro k hk hkn hmem
    apply hraw.avoid k hk hkn
    apply (boundaryChart_mem_retained ℓ e _).mpr
    rw [boundaryChart_iterate p ℓ q e he]
    exact hmem

private theorem boundaryChart_retained_eq (ℓ m : α → ℕ)
    (e : BoundarySlots ℓ ≃ β) (f : BoundarySlots m ≃ β)
    (hlast : ∀ a, e ⟨a, Fin.last (ℓ a)⟩ = f ⟨a, Fin.last (m a)⟩) :
    e '' boundaryRetainedSet ℓ = f '' boundaryRetainedSet m := by
  ext y
  constructor
  · rintro ⟨x, ⟨a, rfl⟩, rfl⟩
    exact ⟨boundaryLastEmbedding m a, boundaryLastEmbedding_mem m a, (hlast a).symm⟩
  · rintro ⟨x, ⟨a, rfl⟩, rfl⟩
    exact ⟨boundaryLastEmbedding ℓ a, boundaryLastEmbedding_mem ℓ a, hlast a⟩

/-- The full block lengths are forced by the actual original successor
and the labelled retained-last occurrences. -/
theorem boundaryChart_lengths_eq [Fintype α] [Fintype β]
    (p : Equiv.Perm α) (ℓ m : α → ℕ) (q : Equiv.Perm β)
    (e : BoundarySlots ℓ ≃ β) (f : BoundarySlots m ≃ β)
    (he : ∀ x, e (boundaryExpandNext ℓ p x) = q (e x))
    (hf : ∀ x, f (boundaryExpandNext m p x) = q (f x))
    (hlast : ∀ a, e ⟨a, Fin.last (ℓ a)⟩ = f ⟨a, Fin.last (m a)⟩) :
    ∀ a, ℓ a = m a := by
  intro a
  have hset := boundaryChart_retained_eq ℓ m e f hlast
  have hfirst := boundaryChart_firstReturn p ℓ q e he a
  have hother := boundaryChart_firstReturn p m q f hf a
  have hprevious := hlast (p.symm a)
  change e (boundaryLastEmbedding ℓ (p.symm a)) =
    f (boundaryLastEmbedding m (p.symm a)) at hprevious
  rw [hset, hprevious] at hfirst
  exact Nat.add_right_cancel (hfirst.unique hother)

/-- Equality holds at every literal position; the finite cast changes
only its bound. -/
theorem boundaryChart_apply_eq [Fintype α] [Fintype β]
    (p : Equiv.Perm α) (ℓ m : α → ℕ) (q : Equiv.Perm β)
    (e : BoundarySlots ℓ ≃ β) (f : BoundarySlots m ≃ β)
    (he : ∀ x, e (boundaryExpandNext ℓ p x) = q (e x))
    (hf : ∀ x, f (boundaryExpandNext m p x) = q (f x))
    (hlast : ∀ a, e ⟨a, Fin.last (ℓ a)⟩ = f ⟨a, Fin.last (m a)⟩)
    (a : α) (i : Fin (ℓ a + 1)) :
    e ⟨a, i⟩ = f ⟨a, Fin.cast
      (congrArg (fun L => L + 1) (boundaryChart_lengths_eq p ℓ m q e f he hf hlast a)) i⟩ := by
  let j : Fin (m a + 1) := Fin.cast
    (congrArg (fun L => L + 1) (boundaryChart_lengths_eq p ℓ m q e f he hf hlast a)) i
  change e ⟨a, i⟩ = f ⟨a, j⟩
  have hprevious := hlast (p.symm a)
  change e (boundaryLastEmbedding ℓ (p.symm a)) =
    f (boundaryLastEmbedding m (p.symm a)) at hprevious
  calc
    e ⟨a, i⟩ = (q^[i.val + 1]) (e (boundaryLastEmbedding ℓ (p.symm a))) := by
      rw [← boundaryChart_iterate p ℓ q e he, boundaryExpand_iterate_from_previous]
    _ = (q^[i.val + 1]) (f (boundaryLastEmbedding m (p.symm a))) :=
      congrArg (q^[i.val + 1]) hprevious
    _ = f ⟨a, j⟩ := by
      change (q^[j.val + 1]) (f (boundaryLastEmbedding m (p.symm a))) = _
      rw [← boundaryChart_iterate p m q f hf, boundaryExpand_iterate_from_previous]

private theorem boundaryChart_arrival_map (p : Equiv.Perm α) (ℓ : α → ℕ)
    (q : Equiv.Perm β) (e : BoundarySlots ℓ ≃ β)
    (he : ∀ x, e (boundaryExpandNext ℓ p x) = q (e x))
    {x y : BoundarySlots ℓ}
    (h : Arrival (boundaryExpandNext ℓ p) (boundaryRetainedSet ℓ) x y) :
    Arrival q (e '' boundaryRetainedSet ℓ) (e x) (e y) := by
  induction h with
  | here x hx => exact .here (e x) ((boundaryChart_mem_retained ℓ e x).mp hx)
  | advance x hx tail ih =>
      apply Arrival.advance (e x) (fun hin => hx ((boundaryChart_mem_retained ℓ e x).mpr hin))
      rw [← he x]
      exact ih

/-- In the original chart, first arrival identifies exactly the same
labelled block, including its retained last position. -/
theorem boundaryChart_arrival_iff (p : Equiv.Perm α) (ℓ : α → ℕ)
    (q : Equiv.Perm β) (e : BoundarySlots ℓ ≃ β)
    (he : ∀ x, e (boundaryExpandNext ℓ p x) = q (e x))
    (x : BoundarySlots ℓ) (a : α) :
    Arrival q (e '' boundaryRetainedSet ℓ) (e x)
      (e (boundaryLastEmbedding ℓ a)) ↔ x.1 = a := by
  have hcanonical := boundaryChart_arrival_map p ℓ q e he
    (boundaryExpand_arrival ℓ p x.1 x.2)
  constructor
  · intro h
    exact (congrArg Sigma.fst (e.injective (h.unique hcanonical))).symm
  · intro ha
    subst a
    exact hcanonical

/-- The chart transports the complete literal arrival fibre to its
actual original-occurrence fibre. -/
def boundaryChartArrivalFibreEquiv (p : Equiv.Perm α) (ℓ : α → ℕ)
    (q : Equiv.Perm β) (e : BoundarySlots ℓ ≃ β)
    (he : ∀ x, e (boundaryExpandNext ℓ p x) = q (e x)) (a : α) :
    {x : BoundarySlots ℓ // Arrival (boundaryExpandNext ℓ p) (boundaryRetainedSet ℓ)
      x (boundaryLastEmbedding ℓ a)} ≃
    {y : β // Arrival q (e '' boundaryRetainedSet ℓ) y (e (boundaryLastEmbedding ℓ a))} where
  toFun x := ⟨e x.val, boundaryChart_arrival_map p ℓ q e he x.property⟩
  invFun y := ⟨e.symm y.val, by
    apply (boundaryExpand_arrival_iff ℓ p (e.symm y.val) a).mpr
    apply (boundaryChart_arrival_iff p ℓ q e he (e.symm y.val) a).mp
    simpa only [e.apply_symm_apply] using y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

theorem boundaryChart_arrivalFibre_card (p : Equiv.Perm α) (ℓ : α → ℕ)
    (q : Equiv.Perm β) (e : BoundarySlots ℓ ≃ β)
    (he : ∀ x, e (boundaryExpandNext ℓ p x) = q (e x)) (a : α) :
    Nat.card {y : β // Arrival q (e '' boundaryRetainedSet ℓ)
      y (e (boundaryLastEmbedding ℓ a))} = ℓ a + 1 := by
  rw [← Nat.card_congr (boundaryChartArrivalFibreEquiv p ℓ q e he a)]
  exact boundaryExpandArrivalFibre_card ℓ p a

end
end GinibreProducts.Ribbon.SignedPairing
