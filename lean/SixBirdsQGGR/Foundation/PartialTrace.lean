import SixBirdsQGGR.Foundation.Quantum

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR

/-- Retain the left tensor factor, tracing the right one. -/
def partialTraceRight {ι κ : Type*} [Fintype κ]
    (A : CMatrix (ι × κ) (ι × κ)) : CMatrix ι ι :=
  fun i j => ∑ b, A (i, b) (j, b)

theorem partialTraceRight_positive {ι κ : Type*} [Fintype κ]
    (A : CMatrix (ι × κ) (ι × κ)) (hA : A.PosSemidef) :
    (partialTraceRight A).PosSemidef := by
  have he : partialTraceRight A = ∑ b : κ, A.submatrix (fun i => (i, b)) (fun i => (i, b)) := by
    ext i j
    simp [partialTraceRight, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun b _ => hA.submatrix (fun i => (i, b)))

theorem trace_partialTraceRight {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : CMatrix (ι × κ) (ι × κ)) :
    Matrix.trace (partialTraceRight A) = Matrix.trace A := by
  simp [Matrix.trace, partialTraceRight, Fintype.sum_prod_type]

def Density.marginalRight {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : Density (ι × κ)) : Density ι where
  matrix := partialTraceRight ρ.matrix
  positive := partialTraceRight_positive ρ.matrix ρ.positive
  trace_one := (trace_partialTraceRight ρ.matrix).trans ρ.trace_one

end SixBirdsQGGR
