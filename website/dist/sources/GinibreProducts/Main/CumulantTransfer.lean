import GinibreProducts.Cumulants.Finite
import GinibreProducts.Main.UniformAssembly

/-!
# Uniform transfer from connected cumulants to mixed moments

For a fixed number of traces, the moment--cumulant formula has only finitely
many partitions.  Uniform comparison and boundedness of every nonempty block
cumulant therefore imply uniform comparison of the corresponding moments.
This module is an algebraic transfer theorem; the analytic graph estimates
needed to establish its hypotheses for Ginibre products are separate.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter

namespace GinibreProducts.CumulantTransfer

variable {I X : Type*} {L : Filter I} {W : I → Set X}

/-- The partition formula applied pointwise to a family of block cumulants. -/
def partitionMoment (s : ℕ) (κ : Finset (Fin s) → I → X → ℝ) :
    I → X → ℝ :=
  fun i x => Cumulants.partitionSum (fun B => κ B i x) Finset.univ

theorem uniformlyCloseOn_partitionMoment (s : ℕ)
    (κ κOther : Finset (Fin s) → I → X → ℝ)
    (hclose : ∀ B : Finset (Fin s), B.Nonempty →
      UniformAssembly.UniformlyCloseOn L W (κ B) (κOther B))
    (hboundκ : ∀ B : Finset (Fin s), B.Nonempty →
      UniformAssembly.EventuallyBoundedOn L W (κ B))
    (hboundκOther : ∀ B : Finset (Fin s), B.Nonempty →
      UniformAssembly.EventuallyBoundedOn L W (κOther B)) :
    UniformAssembly.UniformlyCloseOn L W
      (partitionMoment s κ) (partitionMoment s κOther) := by
  classical
  apply UniformAssembly.uniformlyCloseOn_finset_sum
    (s := (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin s)))))
    (a := fun P i x => ∏ B ∈ P.parts, κ B i x)
    (b := fun P i x => ∏ B ∈ P.parts, κOther B i x)
  intro P _
  apply UniformAssembly.uniformlyCloseOn_finset_prod P.parts
    (fun B i x => κ B i x) (fun B i x => κOther B i x)
  · intro B hB
    exact hclose B (P.nonempty_of_mem_parts hB)
  · intro B hB
    exact hboundκ B (P.nonempty_of_mem_parts hB)
  · intro B hB
    exact hboundκOther B (P.nonempty_of_mem_parts hB)

/-- Once the exact finite moment--cumulant identities are known, blockwise
uniform comparison and bounds imply the comparison of the actual moments. -/
theorem uniformlyCloseOn_moments_of_cumulants (s : ℕ)
    (momentF momentG : I → X → ℝ)
    (κ κOther : Finset (Fin s) → I → X → ℝ)
    (hF : ∀ i x, momentF i x = partitionMoment s κ i x)
    (hG : ∀ i x, momentG i x = partitionMoment s κOther i x)
    (hclose : ∀ B : Finset (Fin s), B.Nonempty →
      UniformAssembly.UniformlyCloseOn L W (κ B) (κOther B))
    (hboundκ : ∀ B : Finset (Fin s), B.Nonempty →
      UniformAssembly.EventuallyBoundedOn L W (κ B))
    (hboundκOther : ∀ B : Finset (Fin s), B.Nonempty →
      UniformAssembly.EventuallyBoundedOn L W (κOther B)) :
    UniformAssembly.UniformlyCloseOn L W momentF momentG := by
  have hFeq : momentF = partitionMoment s κ := funext (fun i => funext (hF i))
  have hGeq : momentG = partitionMoment s κOther := funext (fun i => funext (hG i))
  rw [hFeq, hGeq]
  exact uniformlyCloseOn_partitionMoment s κ κOther hclose hboundκ hboundκOther

end GinibreProducts.CumulantTransfer

