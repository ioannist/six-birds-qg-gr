import SixBirdsQGGR.Codes.OAQECReduction
import SixBirdsQGGR.Entropy.BlockDiagonal
import SixBirdsQGGR.OperatorAlgebra.SectorKraus

/-! Ordinary physical entropy and the faithful canonical left-algebra state.
The encoded state is constructed from sector edge kets, and its reduction is
computed before deriving the Harlow identity. Zero-weight sectors are included. -/
noncomputable section
open scoped BigOperators Kronecker Matrix ComplexOrder
namespace SixBirdsQGGR.OAQEC
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B E F : S → Type*}
  [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (E a)] [∀ a, Fintype (F a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, DecidableEq (E a)] [∀ a, DecidableEq (F a)]

/-- The actual state on the faithful canonical representation of the left
logical algebra, with one copy of each full left block. -/
def algebraDensity (ρ : Density (Logical A B)) : Density (Σ a, A a) where
  matrix := Matrix.blockDiagonal' (logicalMarginal ρ.matrix)
  positive := by
    change (SectorExpectations.lift A (logicalMarginal ρ.matrix)).PosSemidef
    rw [← SectorExpectations.sum_embed]
    apply Matrix.posSemidef_sum
    intro a _
    exact (marginal_positive ρ a).mul_mul_conjTranspose_same (SectorExpectations.inclusion A a)
  trace_one := by
    simpa [Matrix.trace,Fintype.sum_sigma,Fintype.sum_prod_type,
      logicalMarginal,partialTraceRight,Matrix.submatrix_apply] using ρ.trace_one

def algebraEntropy (ρ : Density (Logical A B)) : ℝ := vonNeumannEntropy (algebraDensity ρ).matrix

theorem algebraEntropy_eq_sum (ρ : Density (Logical A B)) :
    algebraEntropy ρ=∑ a, vonNeumannEntropy (logicalMarginal ρ.matrix a) :=
  vonNeumannEntropy_blockDiagonal _ (fun a => (marginal_positive ρ a).isHermitian)

/-- The central area matrix is constructed from the actual edge reductions. -/
def area (χ : ∀ a, E a × F a → ℂ) (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1) :
    CMatrix (Logical A B) (Logical A B) :=
  Matrix.diagonal (fun q => (vonNeumannEntropy (edgeDensity χ hχ q.1).matrix : ℂ))

theorem area_hermitian (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1) :
    (area χ hχ (A := A) (B := B)).IsHermitian := by
  simp [area,Matrix.IsHermitian]

theorem area_expectation (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1)
    (N : CMatrix (Logical A B) (Logical A B)) :
    (Matrix.trace (N*area χ hχ)).re=
      ∑ a, (Matrix.trace (logicalMarginal N a)).re*vonNeumannEntropy (edgeDensity χ hχ a).matrix := by
  simp [area,Matrix.trace,Fintype.sum_sigma,Fintype.sum_prod_type,logicalMarginal,
    partialTraceRight,Matrix.submatrix_apply,Complex.re_sum,Complex.mul_re,Finset.sum_mul]

/-- Full pointwise Harlow entropy identity for the actual constructed code,
including arbitrary coherent logical states and zero-weight sectors. -/
theorem harlow (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1) (ρ : Density (Logical A B)) :
    vonNeumannEntropy (encode χ hχ ρ).marginalRight.matrix=
      (Matrix.trace (ρ.matrix*area χ hχ)).re+algebraEntropy ρ := by
  change vonNeumannEntropy (partialTraceRight
    (encoding χ (A := A) (B := B)*ρ.matrix*(encoding χ (A := A) (B := B))ᴴ))=_
  rw [reduction χ hχ ρ.matrix,
    vonNeumannEntropy_blockDiagonal _ (fun a =>
      ((marginal_positive ρ a).kronecker (edgeDensity χ hχ a).positive).isHermitian)]
  simp_rw [entropy_tensor_density _ (marginal_positive ρ _).isHermitian]
  rw [Finset.sum_add_distrib,area_expectation,algebraEntropy_eq_sum,add_comm]

end SixBirdsQGGR.OAQEC
