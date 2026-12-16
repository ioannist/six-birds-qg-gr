import Mathlib.Algebra.Group.Subgroup.Finite

/-! The binary Pauli label argument uses only the subgroup budget. If the
terminal population labels must recover all diagonal labels except one,
they already generate the entire diagonal subgroup. -/

namespace SixBirdsQGGR.Mediation.PauliPopulationBudget

/-- A terminal population decomposition has room for no extra Pauli label
when its image contains the diagonal subgroup with at most one omission. -/
theorem no_extra_label {G : Type*} [AddGroup G] [Finite G]
    (diagonal terminal : AddSubgroup G) (order : G) (horder : order ∈ diagonal)
    (other : ∃ a ∈ diagonal, a ≠ 0 ∧ a ≠ order)
    (hseen : ∀ a ∈ diagonal, a ≠ order → a ∈ terminal)
    (hbudget : Nat.card terminal ≤ Nat.card diagonal) : terminal = diagonal := by
  obtain ⟨a, ha, ha₀, haorder⟩ := other
  have hsum : order + a ≠ order := by
    intro equality
    exact ha₀ (add_left_cancel (equality.trans (add_zero order).symm))
  have horder_terminal : order ∈ terminal := by
    simpa only [add_sub_cancel_right] using
      terminal.sub_mem (hseen (order + a) (diagonal.add_mem horder ha) hsum)
        (hseen a ha haorder)
  have inclusion : diagonal ≤ terminal := by
    intro b hb
    by_cases he : b = order
    · exact he.symm ▸ horder_terminal
    · exact hseen b hb he
  exact (AddSubgroup.eq_of_le_of_card_ge inclusion hbudget).symm

end SixBirdsQGGR.Mediation.PauliPopulationBudget
