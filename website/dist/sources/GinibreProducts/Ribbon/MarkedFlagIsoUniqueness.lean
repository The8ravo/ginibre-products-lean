import GinibreProducts.Ribbon.ActualMapClass

/-!
# Uniqueness of charts preserving actual flag marks

A connected map and the image of one flag determine every flag isomorphism.
In particular, indexed raw flag marks remove all chart multiplicity when
there is at least one mark. No finite-carrier assumption is needed for this
rigidity statement.
-/

set_option autoImplicit false

namespace GinibreProducts.Ribbon
noncomputable section

namespace FlagIso

variable {α β : Type*} {M : FlagMap α} {N : FlagMap β}

theorem eq_of_equiv_eq {e f : FlagIso M N} (h : e.equiv = f.equiv) : e = f := by
  cases e
  cases f
  cases h
  rfl

/-- The value at one actual flag determines an isomorphism of a connected map. -/
theorem eq_of_apply_eq_of_connected (hM : M.system.IsConnected)
    (e f : FlagIso M N) (a : α) (h : e.equiv a = f.equiv a) : e = f := by
  apply eq_of_equiv_eq
  apply Equiv.ext
  intro x
  exact congrFun (M.system.hom_ext hM N.system e.equiv f.equiv
    e.map_generator f.map_generator a h) x

/-- Marks are literal oriented flags, with their original index retained. -/
abbrev MarkedIso {s : ℕ} (M : FlagMap α) (N : FlagMap β)
    (marks : Fin s → α) (targetMarks : Fin s → β) :=
  {e : FlagIso M N // ∀ j, e.equiv (marks j) = targetMarks j}

theorem markedIso_subsingleton {s : ℕ} (hM : M.system.IsConnected) (hs : 0 < s)
    (marks : Fin s → α) (targetMarks : Fin s → β) :
    Subsingleton (MarkedIso M N marks targetMarks) := by
  refine ⟨fun e f => Subtype.ext ?_⟩
  exact eq_of_apply_eq_of_connected hM e.val f.val (marks ⟨0, hs⟩)
    ((e.property ⟨0, hs⟩).trans (f.property ⟨0, hs⟩).symm)

/-- Choose a mark-preserving chart from its proved existence. -/
def chosenMarkedIso {s : ℕ} {marks : Fin s → α} {targetMarks : Fin s → β}
    (h : Nonempty (MarkedIso M N marks targetMarks)) :
    MarkedIso M N marks targetMarks := Classical.choice h

theorem chosenMarkedIso_unique {s : ℕ} (hM : M.system.IsConnected) (hs : 0 < s)
    {marks : Fin s → α} {targetMarks : Fin s → β}
    (h : Nonempty (MarkedIso M N marks targetMarks))
    (e : MarkedIso M N marks targetMarks) : chosenMarkedIso h = e := by
  letI := markedIso_subsingleton (N := N) hM hs marks targetMarks
  exact Subsingleton.elim _ _

theorem chosenMarkedIso_apply {s : ℕ} {marks : Fin s → α} {targetMarks : Fin s → β}
    (h : Nonempty (MarkedIso M N marks targetMarks)) (j : Fin s) :
    (chosenMarkedIso h).val.equiv (marks j) = targetMarks j :=
  (chosenMarkedIso h).property j

end FlagIso

namespace ActualMapClass

variable {E s V : ℕ}

abbrev MarkedIso (A B : MarkedMap E s V) :=
  FlagIso.MarkedIso A.map B.map A.marks B.marks

theorem markedIso_subsingleton (hs : 0 < s) (A B : MarkedMap E s V) :
    Subsingleton (MarkedIso A B) :=
  FlagIso.markedIso_subsingleton A.connected hs A.marks B.marks

/-- The existential relation defining the actual quotient supplies a chart. -/
def chartFromIsomorphic {A B : MarkedMap E s V} (h : Isomorphic A B) :
    MarkedIso A B := ⟨Classical.choose h, Classical.choose_spec h⟩

theorem chartFromIsomorphic_unique (hs : 0 < s) {A B : MarkedMap E s V}
    (h : Isomorphic A B) (e : MarkedIso A B) : chartFromIsomorphic h = e := by
  letI := markedIso_subsingleton hs A B
  exact Subsingleton.elim _ _

/-- Equal actual marked-map classes have a unique chart preserving the marks. -/
def chartFromClassEq {A B : MarkedMap E s V}
    (h : (Quotient.mk (isomorphismSetoid E s V) A : Classes E s V) =
      Quotient.mk (isomorphismSetoid E s V) B) : MarkedIso A B :=
  chartFromIsomorphic (Quotient.exact h)

theorem chartFromClassEq_unique (hs : 0 < s) {A B : MarkedMap E s V}
    (h : (Quotient.mk (isomorphismSetoid E s V) A : Classes E s V) =
      Quotient.mk (isomorphismSetoid E s V) B) (e : MarkedIso A B) :
    chartFromClassEq h = e := by
  letI := markedIso_subsingleton hs A B
  exact Subsingleton.elim _ _

end ActualMapClass

end
end GinibreProducts.Ribbon
