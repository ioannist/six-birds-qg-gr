import SixBirdsQGGR.Process.SequentialComb
import SixBirdsQGGR.Foundation.PositiveGramFactor

/-! Every finite mixed quantum source has the finite ensemble required by the
memory circuit. This is finite spectral factorization, not a source postulate. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb
variable {E : Type*} [Fintype E] [DecidableEq E]

abbrev SourceLabels (ρ : Density (Qubit × E)) :=
  PositiveGramFactor.Support ρ.matrix ρ.positive

def densitySource (ρ : Density (Qubit × E)) (r : SourceLabels ρ) (i : Qubit × E) : ℂ :=
  star (PositiveGramFactor.factor ρ.matrix ρ.positive r i)

theorem density_source_return (ρ : Density (Qubit × E)) (i j : Qubit × E) :
    (∑ r, densitySource ρ r i * star (densitySource ρ r j)) = ρ.matrix i j := by
  have h := congrArg (fun M : CMatrix (Qubit×E) (Qubit×E) => M i j)
    (PositiveGramFactor.factor_gram ρ.matrix ρ.positive)
  simpa [densitySource,Matrix.mul_apply,Matrix.conjTranspose_apply] using h

theorem density_source_normalized (ρ : Density (Qubit × E)) :
    (∑ r, ∑ a, ∑ e, densitySource ρ r (a,e) * star (densitySource ρ r (a,e))) = 1 := by
  have h : (∑ i : Qubit × E, ∑ r, densitySource ρ r i * star (densitySource ρ r i)) = 1 := by
    simp_rw [density_source_return]
    exact ρ.trace_one
  rw [Finset.sum_comm] at h
  simpa only [Fintype.sum_prod_type] using h

end SixBirdsQGGR.Process.Comb
