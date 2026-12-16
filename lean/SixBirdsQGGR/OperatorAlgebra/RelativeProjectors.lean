import SixBirdsQGGR.OperatorAlgebra.RelativePackages

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.RelativePackages

variable (L M : Type*) [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]

def labelProjector (g : L) : CMatrix (L × M) (L × M) :=
  Sbtq.recordProjector Prod.fst g

theorem labelProjector_trace (N : CMatrix (L × M) (L × M)) (g : L) :
    Matrix.trace (labelProjector L M g*N)=labelWeights L M N g := by
  simp [labelProjector,Sbtq.recordProjector,Matrix.diagonal_mul,Matrix.trace,
    Matrix.diag_apply,Fintype.sum_prod_type,labelWeights,ite_mul]
  rw [Finset.sum_comm]
  simp

theorem labelMap_eq_sum (N : CMatrix (L × M) (L × M)) :
    labelMap L M N=∑ g, (labelWeights L M N g/(Fintype.card M : ℂ)) • labelProjector L M g := by
  ext ⟨g,i⟩ ⟨h,j⟩
  by_cases gh : g=h <;> by_cases ij : i=j <;>
    simp [labelMap,labelLift,labelProjector,Sbtq.recordProjector,Matrix.sum_apply,
      Matrix.diagonal_apply,gh,ij,div_eq_mul_inv] <;> ring

end SixBirdsQGGR.RelativePackages
