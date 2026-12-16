import SixBirdsQGGR.Foundation.Negativity

noncomputable section
open scoped BigOperators MatrixOrder ComplexOrder
namespace SixBirdsQGGR

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Intrinsic finite von Neumann entropy in nats, with ordinary matrix trace.
Real.log 0 = 0 gives the support convention 0 log 0 = 0. -/
def vonNeumannEntropy (A : CMatrix ι ι) : ℝ :=
  -(Matrix.trace (cfc (fun x : ℝ => x*Real.log x) A)).re

theorem vonNeumannEntropy_hermitian (A : CMatrix ι ι) (hA : A.IsHermitian) :
    vonNeumannEntropy A = -∑ i, hA.eigenvalues i*Real.log (hA.eigenvalues i) := by
  rw [vonNeumannEntropy, hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp [Complex.re_sum]

/-- A complete characteristic polynomial, including multiplicities and zero roots,
evaluates the actual matrix entropy, rather than defining it from supplied eigenvalues. -/
theorem vonNeumannEntropy_of_charpoly (A : CMatrix ι ι) (hA : A.IsHermitian) (d : ι → ℝ)
    (hc : A.charpoly = ∏ i, (Polynomial.X-Polynomial.C (d i : ℂ))) :
    vonNeumannEntropy A = -∑ i, d i*Real.log (d i) := by
  rw [vonNeumannEntropy_hermitian A hA,
    sum_eigenvalues_of_charpoly A hA d hc (fun x => x*Real.log x)]

theorem vonNeumannEntropy_diagonal (d : ι → ℝ) :
    vonNeumannEntropy (Matrix.diagonal (fun i => (d i : ℂ))) = -∑ i, d i*Real.log (d i) := by
  apply vonNeumannEntropy_of_charpoly
  · simp [Matrix.IsHermitian, Complex.star_def]
  · exact Matrix.charpoly_diagonal _

theorem density_eigenvalues_sum_one (ρ : Density ι) :
    ∑ i, ρ.positive.isHermitian.eigenvalues i=1 := by
  have h := congrArg Complex.re ρ.positive.isHermitian.trace_eq_sum_eigenvalues
  simpa [ρ.trace_one, Complex.re_sum] using h.symm

theorem density_eigenvalues_mem_unit (ρ : Density ι) (i : ι) :
    0 ≤ ρ.positive.isHermitian.eigenvalues i ∧ ρ.positive.isHermitian.eigenvalues i ≤ 1 := by
  have hn := ρ.positive.eigenvalues_nonneg
  refine ⟨hn i, ?_⟩
  rw [← density_eigenvalues_sum_one ρ]
  exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)

theorem density_entropy_nonneg (ρ : Density ι) : 0 ≤ vonNeumannEntropy ρ.matrix := by
  rw [vonNeumannEntropy_hermitian ρ.matrix ρ.positive.isHermitian]
  apply neg_nonneg.mpr
  apply Finset.sum_nonpos
  intro i _
  have h := density_eigenvalues_mem_unit ρ i
  exact mul_nonpos_of_nonneg_of_nonpos h.1 (Real.log_nonpos h.1 h.2)

/-- Square isometries preserve the intrinsic entropy, by the actual complete spectrum. -/
theorem vonNeumannEntropy_unitary (U : CMatrix ι ι) (hU : IsEncoding U)
    (A : CMatrix ι ι) (hA : A.IsHermitian) :
    vonNeumannEntropy (U*A*U.conjTranspose)=vonNeumannEntropy A := by
  rw [vonNeumannEntropy_hermitian A hA]
  apply vonNeumannEntropy_of_charpoly _ (Matrix.isHermitian_mul_mul_conjTranspose U hA)
    hA.eigenvalues
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, hA.charpoly_eq]
  rfl

end SixBirdsQGGR
