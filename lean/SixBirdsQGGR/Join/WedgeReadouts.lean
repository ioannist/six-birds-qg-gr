import SixBirdsQGGR.Join.Strictness

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.WedgeReadouts

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

abbrev Carrier := Σ a, A a × B a

/-- Weighted sector marginals: their traces retain the sector probabilities. -/
def leftMarginal (M : CMatrix (Carrier A B) (Carrier A B)) (a : α) : CMatrix (A a) (A a) :=
  fun i j => ∑ b, M ⟨a,(i,b)⟩ ⟨a,(j,b)⟩

def rightMarginal (M : CMatrix (Carrier A B) (Carrier A B)) (a : α) : CMatrix (B a) (B a) :=
  fun i j => ∑ b, M ⟨a,(b,i)⟩ ⟨a,(b,j)⟩

def pairMarginal (M : CMatrix (Carrier A B) (Carrier A B)) :=
  (leftMarginal A B M, rightMarginal A B M)

theorem left_pinching (M : CMatrix (Carrier A B) (Carrier A B)) :
    leftMarginal A B (pinching Sigma.fst M)=leftMarginal A B M := by
  funext a
  ext i j
  simp [leftMarginal, pinching, Sbtq.recordPinch]

theorem right_pinching (M : CMatrix (Carrier A B) (Carrier A B)) :
    rightMarginal A B (pinching Sigma.fst M)=rightMarginal A B M := by
  funext a
  ext i j
  simp [rightMarginal, pinching, Sbtq.recordPinch]

theorem pair_pinching (M : CMatrix (Carrier A B) (Carrier A B)) :
    pairMarginal A B (pinching Sigma.fst M)=pairMarginal A B M := by
  simp only [pairMarginal, left_pinching, right_pinching]

variable {ι X β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]

def FactorsReadout (H : CMatrix ι ι) (R : Density ι → β) : Prop :=
  ∃ f : β → ℝ, ∀ ρ, Strictness.expectation H ρ=f (R ρ)

theorem strict_of_readout_factors (labels : ι → X) (R : CMatrix ι ι → β)
    (hR : ∀ M, R (pinching labels M)=R M) (H : CMatrix ι ι)
    (hs : ¬ Strictness.Factors labels H) :
    ¬ FactorsReadout H (fun ρ => R ρ.matrix) := by
  rintro ⟨f,hf⟩
  apply hs
  refine ⟨fun M => f (R M), fun ρ => ?_⟩
  change Strictness.expectation H ρ=f (R (pinching labels ρ.matrix))
  rw [hR]
  exact hf ρ

/-- Losing a strict q-observable also loses it from either weighted wedge or their bare pair. -/
theorem strict_wedge_comparisons (H : CMatrix (Carrier A B) (Carrier A B))
    (hs : ¬ Strictness.Factors Sigma.fst H) :
    (¬ FactorsReadout H (fun ρ => leftMarginal A B ρ.matrix)) ∧
      (¬ FactorsReadout H (fun ρ => rightMarginal A B ρ.matrix)) ∧
        (¬ FactorsReadout H (fun ρ => pairMarginal A B ρ.matrix)) := by
  exact ⟨strict_of_readout_factors _ _ (left_pinching A B) H hs,
    strict_of_readout_factors _ _ (right_pinching A B) H hs,
    strict_of_readout_factors _ _ (pair_pinching A B) H hs⟩

namespace OneSector

abbrev Qubit (_ : Fin 1) := Fin 2
abbrev Space := Carrier Qubit Qubit
def zeroZero : Space := ⟨0,(0,0)⟩
def oneOne : Space := ⟨0,(1,1)⟩
theorem indices_ne : zeroZero ≠ oneOne := by decide

def bell (u : ℂ) (hu : star u*u=1) : Density Space :=
  PhaseStates.state zeroZero oneOne indices_ne u hu

theorem left_bell (u : ℂ) (hu : star u*u=1) :
    leftMarginal Qubit Qubit (bell u hu).matrix = fun _ => (1/2 : ℂ) • (1 : CMatrix (Fin 2) (Fin 2)) := by
  funext a
  ext i j
  fin_cases a
  fin_cases i <;> fin_cases j <;>
    simp [leftMarginal, bell, PhaseStates.state_matrix, PhaseStates.embedding_entry,
      PhaseStates.phaseMatrix, zeroZero, oneOne, Fin.sum_univ_succ]

theorem right_bell (u : ℂ) (hu : star u*u=1) :
    rightMarginal Qubit Qubit (bell u hu).matrix = fun _ => (1/2 : ℂ) • (1 : CMatrix (Fin 2) (Fin 2)) := by
  funext a
  ext i j
  fin_cases a
  fin_cases i <;> fin_cases j <;>
    simp [rightMarginal, bell, PhaseStates.state_matrix, PhaseStates.embedding_entry,
      PhaseStates.phaseMatrix, zeroZero, oneOne, Fin.sum_univ_succ]

theorem pair_bell (u v : ℂ) (hu : star u*u=1) (hv : star v*v=1) :
    pairMarginal Qubit Qubit (bell u hu).matrix=pairMarginal Qubit Qubit (bell v hv).matrix := by
  simp only [pairMarginal, left_bell, right_bell]

def correlation : CMatrix Space Space := Strictness.exchange zeroZero oneOne

theorem correlation_hermitian : correlation.IsHermitian :=
  Strictness.exchange_hermitian _ _

theorem correlation_bell (u : ℂ) (hu : star u*u=1) :
    Strictness.expectation correlation (bell u hu)=u.re := by
  dsimp only [Strictness.expectation, bell]
  rw [PhaseStates.trace_expectation]
  norm_num [correlation, Strictness.exchange, Matrix.single_apply, indices_ne, Ne.symm indices_ne,
    Complex.div_re, Complex.add_re, Complex.star_def]

theorem every_observable_factors_q (H : CMatrix Space Space) :
    Strictness.Factors Sigma.fst H := by
  apply Strictness.factors_of_blockDiagonal
  intro i j h
  exact (h (Subsingleton.elim _ _)).elim

/-- In one sector q is the full state, while bare marginal pairs can lose correlations. -/
theorem correlation_not_factors_pair :
    ¬ FactorsReadout correlation (fun ρ => pairMarginal Qubit Qubit ρ.matrix) := by
  have hp : star (1 : ℂ)*1=1 := by norm_num
  have hm : star (-1 : ℂ)*(-1)=1 := by norm_num
  rintro ⟨f,hf⟩
  have he := pair_bell 1 (-1) hp hm
  have ha := hf (bell 1 hp)
  have hb := hf (bell (-1) hm)
  rw [correlation_bell] at ha hb
  dsimp only at ha hb
  rw [he] at ha
  norm_num at ha hb
  linarith

end OneSector
end SixBirdsQGGR.WedgeReadouts
