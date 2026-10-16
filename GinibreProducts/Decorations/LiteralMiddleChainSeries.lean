import GinibreProducts.Decorations.LiteralOpenChainCoding
import GinibreProducts.Decorations.TerminalColorIndex
import GinibreProducts.Series.MatrixGeometric
import GinibreProducts.Series.BivariateChain

/-!
# Finite literal middle-chain sums and their coefficient cutoff

Every intermediate lower color and every upper color remains an actual
finite choice. Summing those choices gives the reversed entry of B(DB)^n.
The formal chain contributes only finitely many of these sums to each
requested coefficient, even after an arbitrary left prefix.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GinibreProducts.Decorations.LiteralMiddleChainSeries
noncomputable section
attribute [local instance] Classical.propDecidable

open Ribbon.CornerFactors Ribbon.OpenChainCornerLists PowerSeries

abbrev MiddleChoices (K : ℕ) (i j : Fin K) (n : ℕ) :=
  Sigma fun inside : Fin n → Fin K =>
    (t : Fin (n + 1)) → LiteralBlockUpper K
      (literalMiddleLower i j inside t.castSucc) (literalMiddleLower i j inside t.succ)

instance middleChoicesFintype (K : ℕ) (i j : Fin K) (n : ℕ) :
    Fintype (MiddleChoices K i j n) := by
  unfold MiddleChoices
  infer_instance

def middleOfChoice {K n : ℕ} {i j : Fin K} (q : MiddleChoices K i j n) :
    LiteralMiddleChain K i j where
  turns := n
  inside := q.1
  upper := q.2

section FiniteProducts

variable {R : Type*} [CommSemiring R]

private theorem pieceFactor_append (K : ℕ) (u v f g : R) (cs ds : List Corner) :
    pieceFactor K u v f g (cs ++ ds) =
      pieceFactor K u v f g cs * pieceFactor K u v f g ds := by
  simp only [pieceFactor, List.map_append, List.prod_append]

private theorem pieceFactor_assemble (K : ℕ) (u v f g : R) (n : ℕ) :
    ∀ (pieces : Fin (n + 1) → List Corner) (cuts : Fin n → Corner),
      pieceFactor K u v f g (assemble n pieces cuts) =
        (∏ t, pieceFactor K u v f g (pieces t)) *
          ∏ t, pairFactor K u v f g (cuts t) := by
  induction n with
  | zero => intro pieces cuts; simp [assemble]
  | succ n ih =>
      intro pieces cuts
      simp only [assemble, pieceFactor_append, ih, Fin.prod_univ_castSucc]
      simp only [pieceFactor, List.map_singleton, List.prod_singleton]
      ring

theorem pieceFactor_middleOfChoice {K n : ℕ} (i j : Fin K)
    (q : MiddleChoices K i j n) (u v f g : R) :
    pieceFactor K u v f g (middleOfChoice q).corners =
      (∏ t : Fin (n + 1), pieceFactor K u v f g
        (blockCorners (literalMiddleLower i j q.1 t.castSucc).val
          (q.2 t).val.val (literalMiddleLower i j q.1 t.succ).val)) *
        ∏ t : Fin n, pairFactor K u v f g ⟨(q.1 t).val, .lower⟩ := by
  exact pieceFactor_assemble K u v f g n _ _

private def pathLower {ι : Type*} {n : ℕ} (i j : ι) (w : Fin n → ι) :
    Fin (n + 2) → ι := Fin.cons i (Fin.snoc w j)

private theorem pathLower_cons {ι : Type*} {n : ℕ} (i a j : ι) (w : Fin n → ι) :
    pathLower i j (Fin.cons a w) = Fin.cons i (pathLower a j w) := by
  simp only [pathLower, ← Fin.cons_snoc_eq_snoc_cons]

private theorem pathLower_map {ι κ : Type*} {n : ℕ} (f : ι → κ)
    (i j : ι) (w : Fin n → ι) :
    pathLower (f i) (f j) (fun t => f (w t)) = fun t => f (pathLower i j w t) := by
  change Fin.cons (f i) (Fin.snoc (f ∘ w) (f j)) = f ∘ Fin.cons i (Fin.snoc w j)
  rw [Fin.comp_cons, Fin.comp_snoc]

private def openPathWeight {ι : Type*} (B : Matrix ι ι R) (d : ι → R) :
    (n : ℕ) → (Fin n → ι) → ι → ι → R
  | 0, _, i, j => B i j
  | n + 1, w, i, j => B i (w 0) * d (w 0) *
      openPathWeight B d n (fun t => w t.succ) (w 0) j

private theorem prod_path_eq_openPathWeight {ι : Type*}
    (B : Matrix ι ι R) (d : ι → R) (n : ℕ) (w : Fin n → ι) (i j : ι) :
    (∏ t : Fin (n + 1), B (pathLower i j w t.castSucc) (pathLower i j w t.succ)) *
        (∏ t : Fin n, d (w t)) = openPathWeight B d n w i j := by
  induction n generalizing i with
  | zero => simp [pathLower, openPathWeight, Fin.snoc]
  | succ n ih =>
      obtain ⟨⟨a, w⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => ι)).surjective w
      change (∏ t : Fin (n + 2), B (pathLower i j (Fin.cons a w) t.castSucc)
          (pathLower i j (Fin.cons a w) t.succ)) *
        (∏ t : Fin (n + 1), d ((Fin.cons a w : Fin (n + 1) → ι) t)) = _
      have hb : (∏ t : Fin (n + 2), B (pathLower i j (Fin.cons a w) t.castSucc)
          (pathLower i j (Fin.cons a w) t.succ)) =
          B i a * ∏ t : Fin (n + 1),
            B (pathLower a j w t.castSucc) (pathLower a j w t.succ) := by
        simp_rw [pathLower_cons]
        rw [Fin.prod_univ_succ]
        simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
        change B i a * _ = B i a * _
        apply congrArg (B i a * ·)
        apply Finset.prod_congr rfl
        intro t _
        have hc : t.succ.castSucc = t.castSucc.succ := Fin.ext rfl
        simp only [hc, Fin.cons_succ]
      have hd : (∏ t : Fin (n + 1), d ((Fin.cons a w : Fin (n + 1) → ι) t)) =
          d a * ∏ t : Fin n, d (w t) := by
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hb, hd]
      change (B i a * _) * (d a * _) = B i a * d a * openPathWeight B d n w a j
      rw [← ih w a]
      ring

private theorem sum_openPathWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (d : ι → R) (n : ℕ) (i j : ι) :
    (∑ w : Fin n → ι, openPathWeight B d n w i j) =
      (B * (Matrix.diagonal d * B) ^ n) i j := by
  induction n generalizing i with
  | zero => simp [openPathWeight]
  | succ n ih =>
      have hm : B * (Matrix.diagonal d * B) ^ (n + 1) =
          (B * Matrix.diagonal d) * (B * (Matrix.diagonal d * B) ^ n) := by
        rw [pow_succ']
        simp only [Matrix.mul_assoc]
      rw [hm]
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ι)).sum_comp]
      simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, openPathWeight,
        Fin.cons_zero, Fin.cons_succ]
      simp_rw [← Finset.mul_sum, ih]
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal]

end FiniteProducts

section Polynomial

variable {R : Type*} [CommRing R]

private theorem sum_middleChoices_factor {K : ℕ} (i j : Fin K) (n : ℕ)
    (u v f g : R) :
    (∑ q : MiddleChoices K i j n, pieceFactor K u v f g (middleOfChoice q).corners) =
      ∑ inside : Fin n → Fin K,
        (∏ t : Fin (n + 1), literalBlockKernel
          (literalMiddleLower i j inside t.castSucc)
          (literalMiddleLower i j inside t.succ) u v f g) *
            ∏ t : Fin n, pairFactor K u v f g ⟨(inside t).val, .lower⟩ := by
  let t : Finset (MiddleChoices K i j n) :=
    (Finset.univ : Finset (Fin n → Fin K)).sigma (fun inside =>
      (Finset.univ : Finset ((r : Fin (n + 1)) → LiteralBlockUpper K
        (literalMiddleLower i j inside r.castSucc) (literalMiddleLower i j inside r.succ))))
  have hs : (∑ q : MiddleChoices K i j n,
      pieceFactor K u v f g (middleOfChoice q).corners) =
      ∑ inside : Fin n → Fin K,
        ∑ upper : (r : Fin (n + 1)) → LiteralBlockUpper K
            (literalMiddleLower i j inside r.castSucc) (literalMiddleLower i j inside r.succ),
          pieceFactor K u v f g (middleOfChoice ⟨inside, upper⟩).corners := by
    calc
      (∑ q : MiddleChoices K i j n, pieceFactor K u v f g (middleOfChoice q).corners) =
          ∑ q ∈ t, pieceFactor K u v f g (middleOfChoice q).corners := by
        apply Finset.sum_congr
        · ext q
          rcases q with ⟨inside, upper⟩
          simp [t]
        · intro _ _
          rfl
      _ = _ := Finset.sum_sigma _ _ _
  rw [hs]
  apply Finset.sum_congr rfl
  intro inside _
  simp_rw [pieceFactor_middleOfChoice]
  rw [← Finset.sum_mul]
  apply congrArg (fun x : R => x * ∏ t : Fin n,
    pairFactor K u v f g ⟨(inside t).val, .lower⟩)
  exact (Fintype.prod_sum (fun (t : Fin (n + 1))
      (q : LiteralBlockUpper K (literalMiddleLower i j inside t.castSucc)
        (literalMiddleLower i j inside t.succ)) =>
    pieceFactor K u v f g (blockCorners (literalMiddleLower i j inside t.castSucc).val
      q.val.val (literalMiddleLower i j inside t.succ).val))).symm

/-- Every strict upper and intermediate lower choice is summed exactly once. -/
theorem sum_middleChoices_pieceFactor {K : ℕ} (u v f g : R) (n : ℕ) (i j : Fin K) :
    (∑ q : MiddleChoices K i j n, pieceFactor K u v f g (middleOfChoice q).corners) =
      (chainBlockMatrix K (u * v) (f * g) *
        (chainTurningMatrix K (f * g) * chainBlockMatrix K (u * v) (f * g)) ^ n)
          (lowerColorChainEquiv K i) (lowerColorChainEquiv K j) := by
  let B := chainBlockMatrix K (u * v) (f * g)
  let d : Fin K → R := fun a => (f * g) ^ (K - a.val)
  rw [sum_middleChoices_factor]
  simp_rw [literalBlockKernel_eq_chainBlockMatrix,
    literalLowerTurn_eq_chainTurningMatrix, chainTurningMatrix, Matrix.diagonal_apply_eq]
  rw [← sum_openPathWeight B d n (lowerColorChainEquiv K i) (lowerColorChainEquiv K j)]
  apply Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin n => lowerColorChainEquiv K)
  intro inside
  change (∏ t : Fin (n + 1),
      B (lowerColorChainEquiv K (literalMiddleLower i j inside t.castSucc))
        (lowerColorChainEquiv K (literalMiddleLower i j inside t.succ))) *
      (∏ t : Fin n, d (lowerColorChainEquiv K (inside t))) =
        openPathWeight B d n (fun t => lowerColorChainEquiv K (inside t))
          (lowerColorChainEquiv K i) (lowerColorChainEquiv K j)
  rw [← prod_path_eq_openPathWeight, pathLower_map]
  rfl

end Polynomial

section MatrixCoefficients

variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]

private theorem coeff_mul_of_coeff_eq_upto (f g h : PowerSeries R) (n : ℕ)
    (heq : ∀ q ≤ n, coeff q g = coeff q h) :
    coeff n (f * g) = coeff n (f * h) := by
  simp only [PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hq : p.2 ≤ n := by
    have h := Finset.mem_antidiagonal.mp hp
    omega
  rw [heq p.2 hq]

private theorem coeff_mul_matrixGeometricSeries
    (A C : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, constantCoeff (A i j) = 0) (n : ℕ) (i j : ι) :
    coeff n ((C * matrixGeometricSeries A) i j) =
      ∑ k ∈ Finset.range (n + 1), coeff n ((C * A ^ k) i j) := by
  let S := ∑ k ∈ Finset.range (n + 1), A ^ k
  have hmat : coeff n ((C * matrixGeometricSeries A) i j) =
      coeff n ((C * S) i j) := by
    simp only [Matrix.mul_apply, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply coeff_mul_of_coeff_eq_upto
    intro q hq
    simpa only [S, Matrix.sum_apply, map_sum] using
      coeff_matrixGeometricSeries_eq_sum_range_of_le A hA q n hq k j
  rw [hmat]
  simp only [S, Finset.mul_sum, Matrix.sum_apply, map_sum]

private theorem matrixFormalBlockChain_eq_mul_geometric
    (B D : Matrix ι ι (PowerSeries R)) :
    matrixFormalBlockChain B D = B * matrixGeometricSeries (D * B) := by
  simp only [matrixFormalBlockChain, formalBlockChain, matrixGeometricSeries,
    map_mul, RingEquiv.apply_symm_apply]

private def scalarRow (P : PowerSeries R) (B : Matrix ι ι (PowerSeries R)) :
    Matrix ι ι (PowerSeries R) := fun i j => P * B i j

omit [DecidableEq ι] in
private theorem scalarRow_mul_apply (P : PowerSeries R)
    (B M : Matrix ι ι (PowerSeries R)) (i j : ι) :
    (scalarRow P B * M) i j = P * (B * M) i j := by
  change (∑ k, (P * B i k) * M k j) = P * ∑ k, B i k * M k j
  simp only [Finset.mul_sum, mul_assoc]

private theorem coeff_prefix_formalBlockChain
    (P : PowerSeries R) (B D : Matrix ι ι (PowerSeries R))
    (hA : ∀ i j, constantCoeff ((D * B) i j) = 0)
    (n : ℕ) (i j : ι) :
    coeff n (P * matrixFormalBlockChain B D i j) =
      ∑ k ∈ Finset.range (n + 1), coeff n (P * (B * (D * B) ^ k) i j) := by
  let C : Matrix ι ι (PowerSeries R) := scalarRow P B
  have h := coeff_mul_matrixGeometricSeries (D * B) C hA n i j
  have hC (M : Matrix ι ι (PowerSeries R)) (i j : ι) :
      (C * M) i j = P * (B * M) i j := scalarRow_mul_apply P B M i j
  simp only [hC] at h
  rw [matrixFormalBlockChain_eq_mul_geometric]
  exact h

end MatrixCoefficients

/-- Arbitrary prefixes still require only the literal lengths n ≤ N. -/
theorem bivariateCoeff_prefix_fussChain {R : Type*} [CommRing R]
    (K N M : ℕ) (i j : Fin K) (P : BivariateSeries R) :
    bivariateCoeff N M (P * bivariateFussChain K
      (lowerColorChainEquiv K i) (lowerColorChainEquiv K j)) =
      ∑ n : Fin (N + 1), bivariateCoeff N M
        (P * ∑ q : MiddleChoices K i j n.val,
          pieceFactor K bivariateU bivariateV (bivariateFussLeft K) (bivariateFussRight K)
            (middleOfChoice q).corners) := by
  let B := chainBlockMatrix K (bivariateU (R := R) * bivariateV)
    (bivariateFussLeft K * bivariateFussRight K)
  let D := chainTurningMatrix K
    (bivariateFussLeft (R := R) K * bivariateFussRight K)
  have hB : ∀ a b : Fin K, constantCoeff (B a b) = 0 := by
    intro a b
    simp [B, chainBlockMatrix, chainBlockEntry, map_mul]
  have hA : ∀ a b : Fin K, constantCoeff ((D * B) a b) = 0 := by
    intro a b
    simp only [Matrix.mul_apply, map_sum, map_mul, hB, mul_zero, Finset.sum_const_zero]
  have h := congrArg (coeff M)
    (coeff_prefix_formalBlockChain P B D hA N
      (lowerColorChainEquiv K i) (lowerColorChainEquiv K j))
  calc
    bivariateCoeff N M (P * bivariateFussChain K
        (lowerColorChainEquiv K i) (lowerColorChainEquiv K j)) =
        ∑ n ∈ Finset.range (N + 1),
          bivariateCoeff N M (P * (B * (D * B) ^ n)
            (lowerColorChainEquiv K i) (lowerColorChainEquiv K j)) := by
      simpa only [bivariateCoeff, bivariateFussChain, chainFormalMatrix, B, D, map_sum] using h
    _ = ∑ n : Fin (N + 1),
        bivariateCoeff N M (P * (B * (D * B) ^ n.val)
          (lowerColorChainEquiv K i) (lowerColorChainEquiv K j)) :=
      (Fin.sum_univ_eq_sum_range _ (N + 1)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      rw [sum_middleChoices_pieceFactor]

end
end GinibreProducts.Decorations.LiteralMiddleChainSeries
