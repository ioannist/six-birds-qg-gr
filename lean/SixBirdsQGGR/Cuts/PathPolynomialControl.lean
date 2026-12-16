import SixBirdsQGGR.Cuts.NormalizedRatio
import Mathlib.Data.Bool.Basic

/-! Owning T8 source staged from an accepted private proof epoch.
Only imports and this historical-preparation comment changed. This qualified
module still requires its own compilation, exported-axiom and production checks.
Exact source ancestry is recorded in archived-development-record
-/
noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.CutPartition.PathControl

/-- Vertex order B0,I0,I1,B1; every edge occurrence is retained. -/
def graph : CutGraph.Graph (Fin 4) (Fin 3) where
  source := ![0, 1, 2]
  target := ![1, 2, 3]

def terminals : Finset (Fin 4) := {0, 3}
def weights123 : Fin 3 → ℕ := ![1, 2, 3]
def weights132 : Fin 3 → ℕ := ![1, 3, 2]

/-- Swap the middle and final crossing indicators while keeping both
terminals and I0 fixed. This is not an edge/vertex graph automorphism claim. -/
def swapSpins (s : Fin 4 → Bool) : Fin 4 → Bool :=
  ![s 0, s 1, Bool.xor (Bool.xor (s 1) (s 2)) (s 3), s 3]

def swapCut (A : Finset (Fin 4)) (s : CutGraph.Cut terminals A) :
    CutGraph.Cut terminals A :=
  ⟨swapSpins s.val, by
    intro v hv
    have hv' : v = 0 ∨ v = 3 := by
      simpa only [terminals, Finset.mem_insert, Finset.mem_singleton] using hv
    rcases hv' with rfl | rfl
    · simpa [swapSpins] using s.property 0 (by simp [terminals])
    · simpa [swapSpins] using s.property 3 (by simp [terminals])⟩

theorem swapCut_involution (A : Finset (Fin 4)) (s : CutGraph.Cut terminals A) :
    swapCut A (swapCut A s) = s := by
  apply Subtype.ext
  funext i
  fin_cases i
  · rfl
  · rfl
  · cases h1 : s.val 1 <;> cases h2 : s.val 2 <;> cases h3 : s.val 3 <;>
      simp [swapCut, swapSpins, h1, h2, h3]
  · rfl

def swapEquiv (A : Finset (Fin 4)) : CutGraph.Cut terminals A ≃ CutGraph.Cut terminals A where
  toFun := swapCut A
  invFun := swapCut A
  left_inv := swapCut_involution A
  right_inv := swapCut_involution A

/-- A finite Boolean identity on actual labelled edge energies. -/
theorem exponent_return (A : Finset (Fin 4)) (s : CutGraph.Cut terminals A) :
    exponent graph terminals A weights123 s =
      exponent graph terminals A weights132 (swapEquiv A s) := by
  change exponent graph terminals A weights123 s =
    exponent graph terminals A weights132 (swapCut A s)
  cases h0 : s.val 0 <;> cases h1 : s.val 1 <;>
    cases h2 : s.val 2 <;> cases h3 : s.val 3 <;>
    simp [exponent, graph, weights123, weights132, swapCut, swapSpins,
      Fin.sum_univ_succ, h0, h1, h2, h3]

/-- Every terminal boundary mask, on the actual complete assignment carrier. -/
theorem polynomial_coincide (A : Finset (Fin 4)) :
    polynomial graph terminals A weights123 = polynomial graph terminals A weights132 := by
  classical
  unfold polynomial
  calc
    (∑ s : CutGraph.Cut terminals A, Polynomial.monomial
        (exponent graph terminals A weights123 s) 1) =
      ∑ s : CutGraph.Cut terminals A, Polynomial.monomial
        (exponent graph terminals A weights132 (swapEquiv A s)) 1 := by
          apply Finset.sum_congr rfl
          intro s _
          rw [exponent_return]
    _ = ∑ s : CutGraph.Cut terminals A, Polynomial.monomial
        (exponent graph terminals A weights132 s) 1 :=
      (swapEquiv A).sum_comp (fun s : CutGraph.Cut terminals A =>
        Polynomial.monomial (exponent graph terminals A weights132 s) (1 : ℕ))

theorem normalized_coincide (A : Finset (Fin 4)) :
    Ratio.normalized graph terminals A weights123 =
      Ratio.normalized graph terminals A weights132 := by
  unfold Ratio.normalized
  rw [polynomial_coincide A, polynomial_coincide ∅]

theorem capacities_distinct : weights123 ≠ weights132 := by
  intro h
  have he := congrFun h (1 : Fin 3)
  norm_num [weights123, weights132] at he

theorem capacities_positive :
    (∀ e, 0 < weights123 e) ∧ (∀ e, 0 < weights132 e) := by
  constructor <;> intro e <;> fin_cases e <;> norm_num [weights123, weights132]

end SixBirdsQGGR.CutPartition.PathControl
