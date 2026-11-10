import GinibreProducts.Decorations.CriticalCornerMatrix
import GinibreProducts.Decorations.VertexCorners
import GinibreProducts.Ribbon.BoundaryEnumeration
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Critical endpoint color summation on the actual half-edge orbits. -/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations
noncomputable section

open Ribbon.CornerFactors
attribute [local instance] Classical.decEq

/-- Local critical factors with the color fixed. A mark multiplies the
specified corner by its slot count. -/
def localEndpointCriticalWeight {Slot : Type*} [Fintype Slot] (K c : ℕ)
    (next : Equiv.Perm Slot) (mark : Option Slot) (sign : Slot → Fin 2) : ℝ :=
  (∏ a, endpointCriticalMass K c (sign a)) *
    (∏ a, sideFactor K (rho K) (tau K) (signedCorner c (sign a) (sign (next a)))) *
    match mark with
    | none => 1
    | some a => (exposed K (signedCorner c (sign a) (sign (next a))) : ℝ)

private theorem local_sum_coordinates {Slot : Type*} [Fintype Slot] [DecidableEq Slot] {r : ℕ}
    (K c : ℕ) (next : Equiv.Perm Slot) (e : Fin r ≃ Slot)
    (he : ∀ i, e (finRotate r i) = next (e i)) (mark : Option (Fin r)) :
    (∑ sign : Slot → Fin 2, localEndpointCriticalWeight K c next (mark.map e) sign) =
      ∑ sign : Fin r → Fin 2, localEndpointCriticalWeight K c (finRotate r) mark sign := by
  classical
  symm
  let E := Equiv.arrowCongr e (Equiv.refl (Fin 2))
  apply Fintype.sum_equiv E
  intro sign
  have hs (i : Fin r) : E sign (e i) = sign i := by
    simp [E, Equiv.arrowCongr]
  have hm : (∏ i, endpointCriticalMass K c (sign i)) =
      ∏ a, endpointCriticalMass K c (E sign a) := by
    apply Fintype.prod_equiv e
    intro i
    rw [hs]
  have hC : (∏ i, sideFactor K (rho K) (tau K)
      (signedCorner c (sign i) (sign (finRotate r i)))) =
      ∏ a, sideFactor K (rho K) (tau K)
        (signedCorner c (E sign a) (E sign (next a))) := by
    apply Fintype.prod_equiv e
    intro i
    rw [← he, hs, hs]
  unfold localEndpointCriticalWeight
  rw [hm, hC]
  cases mark with
  | none => rfl
  | some i => simp only [Option.map_some, ← he, hs]

private def endpointPairEquiv : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private def endpointTripleEquiv : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun f := (f 0, f 1, f 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private theorem local_sum_fin3 {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) :
    (∑ sign : Fin 3 → Fin 2, localEndpointCriticalWeight K c (finRotate 3) none sign) =
      criticalVertexSignSum K c false := by
  classical
  calc
    _ = ∑ p : Fin 2 × Fin 2 × Fin 2,
        localEndpointCriticalWeight K c (finRotate 3) none ![p.1, p.2.1, p.2.2] := by
      exact Fintype.sum_equiv endpointTripleEquiv _ _ (fun f =>
        congrArg (localEndpointCriticalWeight K c (finRotate 3) none)
          (endpointTripleEquiv.left_inv f).symm)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [← trivalent_endpointColorSum hK hc]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      simp only [localEndpointCriticalWeight, Fin.prod_univ_three, finRotate_apply,
        show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_one]

private theorem local_sum_fin2 {K c : ℕ} (hK : 0 < K) (hc : c ≤ K) :
    (∑ sign : Fin 2 → Fin 2, localEndpointCriticalWeight K c (finRotate 2) (some 0) sign) =
      criticalVertexSignSum K c true := by
  classical
  calc
    _ = ∑ p : Fin 2 × Fin 2,
        localEndpointCriticalWeight K c (finRotate 2) (some 0) ![p.1, p.2] := by
      exact Fintype.sum_equiv endpointPairEquiv _ _ (fun f =>
        congrArg (localEndpointCriticalWeight K c (finRotate 2) (some 0))
          (endpointPairEquiv.left_inv f).symm)
    _ = _ := by
      rw [Fintype.sum_prod_type, ← markedBivalent_endpointColorSum hK hc]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [localEndpointCriticalWeight, Fin.prod_univ_two, finRotate_apply,
        show (0 : Fin 2) + 1 = 1 from rfl, show (1 : Fin 2) + 1 = 0 from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

variable {Dart : Type*} [Fintype Dart] (P : Ribbon.VertexPresentation.Data Dart)
  [Fintype P.RotationOrbit]

local instance endpointDartsFintype (v : P.RotationOrbit) : Fintype (P.DartsAt v) := by
  classical exact Subtype.fintype _

omit [Fintype Dart] [Fintype P.RotationOrbit] in
private theorem vertex_sameCycle (v : P.RotationOrbit) (x y : P.DartsAt v) :
    (P.vertexRotation v).SameCycle x y := by
  change (P.rotation.subtypePerm (fun d => by rw [P.dartVertex_rotation])).SameCycle x y
  apply Equiv.Perm.SameCycle.subtypePerm
  have same {a b : Dart} (h : Relation.EqvGen (fun a b => P.rotation a = b) a b) :
      P.rotation.SameCycle a b := by
    induction h with
    | rel a b h => subst b; exact (Equiv.Perm.SameCycle.refl P.rotation a).apply_right
    | refl a => exact Equiv.Perm.SameCycle.refl P.rotation a
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact same (Quotient.exact (x.property.trans y.property.symm))

omit [Fintype P.RotationOrbit] in
private theorem vertex_coordinates (v : P.RotationOrbit) {r : ℕ} [NeZero r]
    (hcard : Fintype.card (P.DartsAt v) = r) (a : P.DartsAt v) :
    ∃ e : Fin r ≃ P.DartsAt v, e 0 = a ∧
      ∀ i, e (finRotate r i) = P.vertexRotation v (e i) := by
  subst r
  let p := P.vertexRotation v
  let e := Ribbon.BoundaryEnumeration.equiv p a (vertex_sameCycle P v)
  let z := ZMod.finEquiv (Fintype.card (P.DartsAt v))
  refine ⟨z.toEquiv.trans e, ?_, ?_⟩
  · change e (z 0) = a
    rw [map_zero]
    exact Ribbon.BoundaryEnumeration.equiv_zero _ _ _
  · intro i
    change e (z (finRotate _ i)) = p (e (z i))
    rw [finRotate_apply, map_add, map_one]
    exact Ribbon.BoundaryEnumeration.equiv_add_one _ _ _ _

private def signCoordinates : (Dart → Fin 2) ≃
    ((v : P.RotationOrbit) → P.DartsAt v → Fin 2) where
  toFun sign _ a := sign a.val
  invFun sign a := sign (P.dartVertex a) ⟨a, rfl⟩
  left_inv _ := rfl
  right_inv sign := by
    funext v a
    rcases a with ⟨a, ha⟩
    cases ha
    rfl

/-- The retained vertex product, indexed by the actual half-edge signs.
Forbidden outward signs have zero endpoint mass. -/
def retainedEndpointCriticalWeight (K : ℕ)
    (mark : (v : P.RotationOrbit) → Option (P.DartsAt v))
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Fin 2) : ℝ :=
  ∏ v, localEndpointCriticalWeight K (colors v).val (P.vertexRotation v)
    (mark v) (fun a => sign a.val)

/-- Reindex the vertex factors as products over the original darts. -/
theorem retainedEndpointCriticalWeight_eq_darts (K : ℕ)
    (mark : (v : P.RotationOrbit) → Option (P.DartsAt v))
    (colors : P.RotationOrbit → Fin (K + 1)) (sign : Dart → Fin 2) :
    retainedEndpointCriticalWeight P K mark colors sign =
      (∏ a, endpointCriticalMass K (colors (P.dartVertex a)).val (sign a)) *
      (∏ a, sideFactor K (rho K) (tau K)
        (signedCorner (colors (P.dartVertex a)).val (sign a) (sign (P.rotation a)))) *
      ∏ v, match mark v with
        | none => 1
        | some a => (exposed K (signedCorner (colors v).val
            (sign a.val) (sign (P.rotation a.val))) : ℝ) := by
  classical
  simp only [retainedEndpointCriticalWeight, localEndpointCriticalWeight, Finset.prod_mul_distrib]
  apply congrArg₂ (· * ·)
  · apply congrArg₂ (· * ·)
    · rw [← Fintype.prod_fiberwise P.dartVertex]
      apply Finset.prod_congr rfl
      intro v _
      apply Finset.prod_congr rfl
      intro a _
      rw [a.property]
    · rw [← Fintype.prod_fiberwise P.dartVertex]
      apply Finset.prod_congr rfl
      intro v _
      apply Finset.prod_congr rfl
      intro a _
      simp only [a.property, Ribbon.VertexPresentation.Data.vertexRotation_val]
  · apply Finset.prod_congr rfl
    intro v _
    cases mark v with
    | none => rfl
    | some a => simp only [Ribbon.VertexPresentation.Data.vertexRotation_val]

/-- The leading color sum for an actual presentation with distinct marked
bivalent vertices and unmarked trivalent vertices. -/
theorem retained_endpoint_color_sum {K : ℕ} (hK : 0 < K)
    (mark : (v : P.RotationOrbit) → Option (P.DartsAt v))
    (hcard : ∀ v, Fintype.card (P.DartsAt v) = if (mark v).isSome then 2 else 3) :
    (∑ colors : P.RotationOrbit → Fin (K + 1), ∑ sign : Dart → Fin 2,
      retainedEndpointCriticalWeight P K mark colors sign) =
      (((K : ℝ) + 1) ^ 2 / 2) ^ Fintype.card P.RotationOrbit := by
  classical
  rw [← criticalGraphColorSum hK (fun v => (mark v).isSome)]
  apply Finset.sum_congr
  · ext colors
    simp only [Finset.mem_univ]
  intro colors _
  let W (v : P.RotationOrbit) (sign : P.DartsAt v → Fin 2) :=
    localEndpointCriticalWeight K (colors v).val (P.vertexRotation v) (mark v) sign
  calc
    _ = ∑ sign : (v : P.RotationOrbit) → P.DartsAt v → Fin 2, ∏ v, W v (sign v) := by
      exact Fintype.sum_equiv (signCoordinates P) _ _ (fun _ => rfl)
    _ = ∏ v, ∑ sign : P.DartsAt v → Fin 2, W v sign := (Fintype.prod_sum W).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      have hc : (colors v).val ≤ K := Nat.le_of_lt_succ (colors v).isLt
      cases hm : mark v with
      | none =>
        have hd : Fintype.card (P.DartsAt v) = 3 := by simpa [hm] using hcard v
        let a := Classical.choice (Fintype.card_pos_iff.mp (by omega :
          0 < Fintype.card (P.DartsAt v)))
        obtain ⟨e, _, he⟩ := vertex_coordinates P v hd a
        simpa only [W, hm, Option.map_none, Option.isSome_none] using
          (local_sum_coordinates K (colors v).val (P.vertexRotation v) e he none).trans
            (local_sum_fin3 hK hc)
      | some a =>
        have hd : Fintype.card (P.DartsAt v) = 2 := by simpa [hm] using hcard v
        obtain ⟨e, ha, he⟩ := vertex_coordinates P v hd a
        simpa only [W, hm, Option.map_some, ha, Option.isSome_some] using
          (local_sum_coordinates K (colors v).val (P.vertexRotation v) e he (some 0)).trans
            (local_sum_fin2 hK hc)

end
end GinibreProducts.Decorations
