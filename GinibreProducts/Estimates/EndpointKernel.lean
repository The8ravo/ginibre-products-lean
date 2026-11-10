import GinibreProducts.Series.EdgeKernel

/-!
# Singular and regular parts of the endpoint kernel

The singular part has one factor per outward endpoint. The regular part is a
nonnegative polynomial in the two variables and the two Fuss--Catalan series.
-/

namespace GinibreProducts

noncomputable section

variable {R : Type*} [CommRing R]

private def endpointTheta (K : ℕ) (i : Fin K) : BivariateSeries R :=
  thetaLower (i.val + 1) (bivariateFussLeft K) (bivariateFussRight K)

private def endpointUpperFactor (K : ℕ) (i : Fin K) : BivariateSeries R :=
  (bivariateU * bivariateV) * (bivariateFussLeft K * bivariateFussRight K) ^ (K - i.val)

/-- The factor supplied by one outward endpoint in the singular kernel. -/
def edgeEndpointFactor (K : ℕ) (s : EdgeState K) : BivariateSeries R :=
  if s.2 then endpointUpperFactor K s.1 * ∑ k ∈ Finset.Ici s.1, endpointTheta K k
  else endpointTheta K s.1

private def endpointRegularDD (K : ℕ) (i j : Fin K) : BivariateSeries R :=
  bivariateFussLeft K ^ (max i.val j.val + 1) *
    thetaLower (min i.val j.val + 1) (bivariateFussLeft K) (bivariateFussRight K)

private def endpointRegularUD (K : ℕ) (i j : Fin K) : BivariateSeries R :=
  (if i ≤ j then (bivariateFussLeft K * bivariateFussRight K) ^ (j.val - i.val) else 0) +
    endpointUpperFactor K i * ∑ k ∈ Finset.Ici i, endpointRegularDD K k j

/-- The regular term for each pair of outward endpoint states. -/
def edgeRegular (K : ℕ) (s t : EdgeState K) : BivariateSeries R :=
  match s.2, t.2 with
  | false, false => endpointRegularDD K s.1 t.1
  | true, false => endpointRegularUD K s.1 t.1
  | false, true => endpointRegularUD K t.1 s.1
  | true, true =>
    endpointUpperFactor K s.1 * ∑ k ∈ Finset.Ici s.1, endpointRegularUD K t.1 k

/-- The common singular series is the two-sided Raney coefficient array
restricted to positive degree in the second variable. -/
def edgeSingularBase (K : ℕ) : BivariateSeries R :=
  bivariateV * bivariateDividedDifference (fussCatalanSeriesOver R K)

/-- The singular term for an edge with the prescribed outward endpoints. -/
def edgeSingular (K : ℕ) (s t : EdgeState K) : BivariateSeries R :=
  edgeEndpointFactor K s * edgeEndpointFactor K t * edgeSingularBase K

private theorem edgeSingular_symm (K : ℕ) (s t : EdgeState K) :
    edgeSingular (R := R) K s t = edgeSingular K t s := by
  rw [edgeSingular, edgeSingular, mul_comm (edgeEndpointFactor K s)]

variable [IsDomain R]

private theorem edgeKernel_split_dd (K : ℕ) (i j : Fin K) :
    edgeKernel (R := R) K (i, false) (j, false) =
      edgeRegular K (i, false) (j, false) + edgeSingular K (i, false) (j, false) := by
  rw [edgeKernel_decreasing_eq]
  exact decreasingEdgeKernel_split K i j

private theorem edgeKernel_split_ud (K : ℕ) (i j : Fin K) :
    edgeKernel (R := R) K (i, true) (j, false) =
      edgeRegular K (i, true) (j, false) + edgeSingular K (i, true) (j, false) := by
  rw [edgeKernel_increasing_decreasing]
  simp only [edgeKernel_split_dd, Finset.sum_add_distrib, edgeRegular, mul_add,
    edgeSingular, edgeEndpointFactor, Bool.false_eq_true, if_false, if_true]
  simp only [endpointRegularUD, endpointUpperFactor, ← Finset.sum_mul]
  ac_rfl

/-- The exact regular-plus-rank-one decomposition of the transfer kernel. -/
theorem edgeKernel_split (K : ℕ) (s t : EdgeState K) :
    edgeKernel (R := R) K s t = edgeRegular K s t + edgeSingular K s t := by
  rcases s with ⟨i, a⟩
  rcases t with ⟨j, b⟩
  cases a <;> cases b
  · exact edgeKernel_split_dd K i j
  · rw [edgeKernel_symm, edgeKernel_split_ud, edgeSingular_symm]
    rfl
  · exact edgeKernel_split_ud K i j
  · rw [edgeKernel_increasing_increasing]
    simp only [edgeKernel_split_ud, Finset.sum_add_distrib, edgeRegular,
      edgeSingular, edgeEndpointFactor, Bool.false_eq_true, if_false, if_true]
    rw [mul_add]
    unfold endpointUpperFactor
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ac_rfl

/-- The common singular series is the old scalar kernel with its two tree factors. -/
theorem edgeSingularBase_eq_fussPsi (K : ℕ) :
    edgeSingularBase (R := R) K =
      (bivariateFussLeft K * bivariateFussRight K) * bivariateFussPsi K :=
  (bivariateFussPsi_factor K).symm

end

end GinibreProducts
