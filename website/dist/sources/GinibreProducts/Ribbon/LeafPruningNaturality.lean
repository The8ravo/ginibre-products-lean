import GinibreProducts.Ribbon.PruningHistory
import GinibreProducts.Ribbon.FlagIso

/-! # Actual leaf histories transported through oriented flag isomorphisms -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon

noncomputable section

namespace FlagIso

variable {α β : Type*} {M : FlagMap α} {N : FlagMap β} (e : FlagIso M N)

/-- Pull back the literal flag of a nonisolated leaf. -/
def pullLeafData (D : N.LocalLeafData) : M.LocalLeafData where
  c := e.equiv.symm D.c
  leaf := by
    apply e.equiv.injective
    rw [e.map1, e.map2, e.equiv.apply_symm_apply]
    exact D.leaf
  nonisolated h := by
    apply D.nonisolated
    have hh := congrArg e.equiv h
    simpa only [e.map1, e.map0, e.map2, e.equiv.apply_symm_apply] using hh

@[simp] theorem pullLeafData_c (D : N.LocalLeafData) :
    e.equiv (e.pullLeafData D).c = D.c := e.equiv.apply_symm_apply D.c

@[simp] theorem pullLeafData_tip (D : N.LocalLeafData) :
    e.equiv (e.pullLeafData D).tip = D.tip := by
  change e.equiv (M.r2 (e.equiv.symm D.c)) = N.r2 D.c
  rw [e.map2, e.equiv.apply_symm_apply]

@[simp] theorem pullLeafData_a (D : N.LocalLeafData) :
    e.equiv (e.pullLeafData D).a = D.a := by
  change e.equiv (M.r0 (e.equiv.symm D.c)) = N.r0 D.c
  rw [e.map0, e.equiv.apply_symm_apply]

@[simp] theorem pullLeafData_b (D : N.LocalLeafData) :
    e.equiv (e.pullLeafData D).b = D.b := by
  change e.equiv (M.r2 (M.r0 (e.equiv.symm D.c))) = N.r2 (N.r0 D.c)
  rw [e.map2, e.map0, e.equiv.apply_symm_apply]

@[simp] theorem pullLeafData_x (D : N.LocalLeafData) :
    e.equiv (e.pullLeafData D).x = D.x := by
  change e.equiv (M.r1 (M.r0 (e.equiv.symm D.c))) = N.r1 (N.r0 D.c)
  rw [e.map1, e.map0, e.equiv.apply_symm_apply]

private theorem eq_image_iff (x y : α) (z : β) (hy : e.equiv y = z) :
    x = y ↔ e.equiv x = z :=
  ⟨fun h => (congrArg e.equiv h).trans hy,
    fun h => e.equiv.injective (h.trans hy.symm)⟩

theorem pullLeafData_removed_iff (D : N.LocalLeafData) (f : α) :
    (e.pullLeafData D).removed f ↔ D.removed (e.equiv f) := by
  have hc := e.eq_image_iff f (e.pullLeafData D).c D.c (e.pullLeafData_c D)
  have ht := e.eq_image_iff f (e.pullLeafData D).tip D.tip (e.pullLeafData_tip D)
  have ha := e.eq_image_iff f (e.pullLeafData D).a D.a (e.pullLeafData_a D)
  have hb := e.eq_image_iff f (e.pullLeafData D).b D.b (e.pullLeafData_b D)
  simp only [FlagMap.LocalLeafData.removed, hc, ht, ha, hb]

/-- The surviving original flags are carried to exactly the surviving image
flags, retaining the original inclusion in the ambient carriers. -/
def pullLeafAliveEquiv (D : N.LocalLeafData) : (e.pullLeafData D).Alive ≃ D.Alive where
  toFun f := ⟨e.equiv f.val, fun h => f.property ((e.pullLeafData_removed_iff D f.val).mpr h)⟩
  invFun f := ⟨e.equiv.symm f.val, by
    intro h
    apply f.property
    have hh := (e.pullLeafData_removed_iff D (e.equiv.symm f.val)).mp h
    simpa only [e.equiv.apply_symm_apply] using hh⟩
  left_inv f := Subtype.ext (e.equiv.symm_apply_apply f.val)
  right_inv f := Subtype.ext (e.equiv.apply_symm_apply f.val)

theorem pullLeafData_spliceSwap (D : N.LocalLeafData) (f : α) :
    e.equiv ((e.pullLeafData D).spliceSwap f) = D.spliceSwap (e.equiv f) := by
  classical
  change e.equiv (Equiv.swap (e.pullLeafData D).b (e.pullLeafData D).x f) =
    Equiv.swap D.b D.x (e.equiv f)
  rw [e.equiv.injective.map_swap, e.pullLeafData_b, e.pullLeafData_x]

theorem pullLeafData_raw1 (D : N.LocalLeafData) (f : α) :
    e.equiv ((e.pullLeafData D).raw1 f) = D.raw1 (e.equiv f) := by
  rw [(e.pullLeafData D).raw1_apply, D.raw1_apply,
    e.pullLeafData_spliceSwap, e.map1, e.pullLeafData_spliceSwap]

/-- Deletion commutes with the isomorphism at all three actual flag moves. -/
def pullLeafFlagIso (D : N.LocalLeafData) : FlagIso (e.pullLeafData D).map D.map where
  equiv := e.pullLeafAliveEquiv D
  map0 f := Subtype.ext (e.map0 f.val)
  map1 f := Subtype.ext (e.pullLeafData_raw1 D f.val)
  map2 f := Subtype.ext (e.map2 f.val)

@[simp] theorem pullLeafFlagIso_val (D : N.LocalLeafData) (f : (e.pullLeafData D).Alive) :
    ((e.pullLeafFlagIso D).equiv f).val = e.equiv f.val := rfl

end FlagIso

namespace RibbonPruningTransport

/-- An endpoint-preserving chart transfers an entire strict leaf history.
The new history begins with actual pulled-back local leaf deletions; its
final chart commutes with every original surviving flag inclusion. -/
theorem IsLeafPruning.transfer
    {B C : FiniteOrientedRibbon} {t : RibbonPruningTransport B C}
    (history : t.IsLeafPruning) :
    ∀ (A : FiniteOrientedRibbon) (e : FlagIso A.map B.map),
      (∀ f, B.orientation.endpoint (e.equiv f) = A.orientation.endpoint f) →
      ∃ D : FiniteOrientedRibbon, ∃ u : RibbonPruningTransport A D,
        u.IsLeafPruning ∧ ∃ d : FlagIso D.map C.map,
          (∀ f, C.orientation.endpoint (d.equiv f) = D.orientation.endpoint f) ∧
          ∀ f, e.equiv (u.inclusion f) = t.inclusion (d.equiv f) := by
  induction history with
  | refl B =>
      intro A e hO
      exact ⟨A, RibbonPruningTransport.refl A,
        IsLeafPruning.refl A, e, hO, fun _ => rfl⟩
  | leaf B L tail history ih =>
      intro A e hO
      let L' := e.pullLeafData L
      let e' : FlagIso (A.removeLeaf L').map (B.removeLeaf L).map := e.pullLeafFlagIso L
      have hO' : ∀ f,
          (B.removeLeaf L).orientation.endpoint (e'.equiv f) =
            (A.removeLeaf L').orientation.endpoint f := by
        intro f
        exact hO f.val
      obtain ⟨D, u, hu, d, hd, hinc⟩ := ih (A.removeLeaf L') e' hO'
      refine ⟨D, (A.leafTransport L').trans u,
        IsLeafPruning.leaf A L' u hu, d, hd, ?_⟩
      intro f
      exact congrArg Subtype.val (hinc f)

end RibbonPruningTransport

end

end GinibreProducts.Ribbon
