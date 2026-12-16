import Mathlib

/-! A literal positive sparse dyadic row. Positivity is structural (successor
numerators and a nonempty head), not a record assuming a desired kernel law.
Acquisition correspondence is checked independently against every source bit. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.InputCode

structure Term where
  column : Fin 32
  predecessor : ℕ
  exponent : ℕ

def Term.value (t : Term) : ℝ := ((t.predecessor+1 : ℕ) : ℝ)/(2 : ℝ)^t.exponent

structure Row where
  head : Term
  tail : List Term

def tailCoefficient (ts : List Term) (j : Fin 32) : ℝ :=
  (ts.map (fun t => if t.column=j then t.value else 0)).sum

def coefficient (r : Row) (j : Fin 32) : ℝ :=
  (if r.head.column=j then r.head.value else 0)+tailCoefficient r.tail j

theorem term_positive (t : Term) : 0 < t.value := by unfold Term.value;positivity

theorem tail_nonnegative (ts : List Term) (j : Fin 32) : 0 ≤ tailCoefficient ts j := by
  induction ts with
  | nil => simp [tailCoefficient]
  | cons t ts ih =>
    simp only [tailCoefficient,List.map_cons,List.sum_cons] at *
    apply add_nonneg _ ih
    split_ifs
    · exact (term_positive t).le
    · exact le_rfl

theorem coefficient_nonnegative (r : Row) (j : Fin 32) : 0 ≤ coefficient r j := by
  apply add_nonneg _ (tail_nonnegative r.tail j)
  split_ifs
  · exact (term_positive r.head).le
  · exact le_rfl

theorem coefficient_head_positive (r : Row) : 0 < coefficient r r.head.column := by
  simp only [coefficient,if_pos rfl]
  exact add_pos_of_pos_of_nonneg (term_positive r.head) (tail_nonnegative r.tail _)

theorem row_positive (r : Row) : 0 < ∑ j : Fin 32,coefficient r j :=
  Finset.sum_pos' (fun j _ => coefficient_nonnegative r j)
    ⟨r.head.column,Finset.mem_univ _,coefficient_head_positive r⟩

end SixBirdsQGGR.Substrate.InputCode
