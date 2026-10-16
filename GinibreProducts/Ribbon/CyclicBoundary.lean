import GinibreProducts.Ribbon.CyclicLeafCoordinates
import GinibreProducts.Ribbon.FlagMultigraph

/-! The single literal cyclic boundary is connected before imposing any
condition on its matching or matrix transpose signs. -/

set_option autoImplicit false

namespace GinibreProducts.Ribbon.SignedPairing

variable {N : ℕ}

theorem cyclicNext_iterate (a : ZMod N) (n : ℕ) :
    (cyclicNext N)^[n] a = a + n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', cyclicNext_apply, ih]
      simp only [Nat.cast_add, Nat.cast_one, add_assoc]

theorem cyclicNext_reaches [NeZero N] (a b : ZMod N) :
    ∃ n : ℕ, (cyclicNext N)^[n] a = b := by
  refine ⟨(b - a).val, ?_⟩
  rw [cyclicNext_iterate, ZMod.natCast_zmod_val]
  abel

variable {α : Type*} (P : SignedPairing α) (next : Equiv.Perm α)

theorem system_connected_boundary_next (a : α) :
    (P.flagMap next).system.Connected (a, false) (next a, false) :=
  (P.flagMap next).system.connected_trans
    ((P.flagMap next).system.connected_generator 0 (a, false))
    ((P.flagMap next).system.connected_generator 1 (a, true))

theorem system_connected_boundary_iterate (a : α) (n : ℕ) :
    (P.flagMap next).system.Connected (a, false) (next^[n] a, false) := by
  induction n with
  | zero => exact (P.flagMap next).system.connected_refl _
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (P.flagMap next).system.connected_trans ih
        (P.system_connected_boundary_next next (next^[n] a))

/-- A transitive prescribed boundary already connects every actual flag;
the strip pairing may be any fixed-point-free involution. -/
theorem system_connected_of_boundary_reaches
    (hreaches : ∀ a b : α, ∃ n : ℕ, next^[n] a = b) :
    (P.flagMap next).system.IsConnected := by
  rintro ⟨a, u⟩ ⟨b, v⟩
  obtain ⟨n, hn⟩ := hreaches a b
  have hmiddle := P.system_connected_boundary_iterate next a n
  rw [hn] at hmiddle
  have hfirst : (P.flagMap next).system.Connected (a, u) (a, false) := by
    cases u with
    | false => exact (P.flagMap next).system.connected_refl _
    | true => exact (P.flagMap next).system.connected_generator 0 (a, true)
  have hlast : (P.flagMap next).system.Connected (b, false) (b, v) := by
    cases v with
    | false => exact (P.flagMap next).system.connected_refl _
    | true => exact (P.flagMap next).system.connected_generator 0 (b, false)
  exact (P.flagMap next).system.connected_trans
    ((P.flagMap next).system.connected_trans hfirst hmiddle) hlast

theorem graph_connected_of_cyclic_boundary [NeZero N]
    (Q : SignedPairing (ZMod N)) :
    (Q.flagMap (cyclicNext N)).toMultigraph.Connected :=
  (Q.flagMap (cyclicNext N)).toMultigraph_connected
    (Q.system_connected_of_boundary_reaches (cyclicNext N) cyclicNext_reaches)

end GinibreProducts.Ribbon.SignedPairing
