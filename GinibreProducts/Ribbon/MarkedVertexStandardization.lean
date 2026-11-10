import GinibreProducts.Ribbon.ActualMarkedVertexMap
import GinibreProducts.Ribbon.VertexPresentationEquiv
import GinibreProducts.Ribbon.FlagIsoDegree

/-!
Standardizing an actual retained-vertex map without changing its marks.

The input flag type may be the survivor subtype of a pruning and a partial
suppression.  A chart on its actual halfedges gives standard flags.  The
resulting isomorphism preserves every indexed marked corner flag.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.ActualMapClass

open VertexPresentation

/-- Every finite actual retained-vertex map has a representative on standard
flags.  All topological and marking conditions are supplied on the actual
input flag map; a chosen presentation supplies only the labels. -/
theorem exists_standardRetainedMarkedMap {α : Type} [Fintype α] {E s V : ℕ}
    (M : FlagMap α) (marks : Fin s → α)
    (hconnected : M.system.IsConnected) (hvertices : Nat.card M.Vertex = V)
    (hhalfedges : Nat.card M.Halfedge = 2 * E)
    (hdegree : ∀ v, 2 ≤ M.toMultigraph.degree v)
    (hdistinct : ∀ i j : Fin s, i ≠ j → ¬ M.faceSetoid (marks i) (marks j))
    (hexhaustive : ∀ f : α, ∃ j : Fin s, M.faceSetoid f (marks j))
    (htwoMarked : ∀ v, M.toMultigraph.degree v = 2 →
      ∃ j : Fin s, (Quotient.mk M.vertexSetoid (marks j) : M.Vertex) = v) :
    ∃ A : RetainedMarkedMap E s V, ∃ e : FlagIso M A.map,
      ∀ j : Fin s, e.equiv (marks j) = A.marks j := by
  classical
  let c : M.Halfedge ≃ Fin (2 * E) := Finite.equivFinOfCardEq hhalfedges
  let P : Data (Fin (2 * E)) := transportPresentation c M.vertexPresentation
  let e : FlagIso M P.flagMap :=
    M.vertexPresentationIso.trans (transportIso c M.vertexPresentation)
  let A : RetainedMarkedMap E s V :=
    { map := P.flagMap
      marks := fun j => e.equiv (marks j)
      connected := e.isConnected_map hconnected
      vertexCount := by
        calc
          Nat.card P.flagMap.Vertex = Nat.card M.Vertex :=
            (Nat.card_congr e.vertexEquiv).symm
          _ = V := hvertices
      halfedgeCount := by
        calc
          Nat.card P.flagMap.Halfedge = Nat.card M.Halfedge :=
            (Nat.card_congr e.halfedgeEquiv).symm
          _ = 2 * E := hhalfedges
      minDegree := by
        intro w
        have hd := hdegree (e.vertexEquiv.symm w)
        rw [e.degree_eq] at hd
        simpa only [Equiv.apply_symm_apply] using hd
      distinctMarks := by
        intro i j hij hface
        apply hdistinct i j hij
        apply Quotient.exact
        apply e.faceEquiv.injective
        simpa only [FlagIso.faceEquiv_mk] using Quotient.sound hface
      everyFaceMarked := by
        intro f
        obtain ⟨j, hj⟩ := hexhaustive (e.equiv.symm f)
        refine ⟨j, ?_⟩
        apply Quotient.exact
        have hq := congrArg e.faceEquiv (Quotient.sound hj)
        simpa only [FlagIso.faceEquiv_mk, Equiv.apply_symm_apply] using hq
      degreeTwoMarked := by
        intro w hw
        have hd : M.toMultigraph.degree (e.vertexEquiv.symm w) = 2 := by
          rw [e.degree_eq]
          simpa only [Equiv.apply_symm_apply] using hw
        obtain ⟨j, hj⟩ := htwoMarked (e.vertexEquiv.symm w) hd
        refine ⟨j, ?_⟩
        change Quotient.mk P.flagMap.vertexSetoid (e.equiv (marks j)) = w
        rw [← e.vertexEquiv_mk, hj, Equiv.apply_symm_apply] }
  exact ⟨A, e, fun _ => rfl⟩

end GinibreProducts.Ribbon.ActualMapClass
