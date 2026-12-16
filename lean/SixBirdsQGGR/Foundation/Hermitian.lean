import Mathlib

noncomputable section
namespace SixBirdsQGGR

/-- Real and imaginary self-adjoint parts give two independent real copies.
This uses the star on the ambient space (conjugate transpose for matrices). -/
def selfAdjointPairEquiv (A : Type*) [AddCommGroup A] [Module ℂ A]
    [StarAddMonoid A] [StarModule ℂ A] :
    A ≃ₗ[ℝ] selfAdjoint A × selfAdjoint A where
  toFun a := (realPart a, imaginaryPart a)
  invFun p := (p.1 : A) + Complex.I • (p.2 : A)
  left_inv a := realPart_add_I_smul_imaginaryPart a
  right_inv p := by
    ext <;> simp
  map_add' a b := by simp
  map_smul' c a := by simp

abbrev Hermitian (ι : Type*) := selfAdjoint (Matrix ι ι ℂ)

instance hermitian_finiteDimensional (ι : Type*) [Fintype ι] :
    FiniteDimensional ℝ (Hermitian ι) :=
  FiniteDimensional.of_surjective realPart realPart_surjective

/-- The real dimension of all Hermitian observables is d², including d=0.
It is half the real dimension 2d² of all complex matrices. -/
theorem finrank_hermitian (ι : Type*) [Fintype ι] :
    Module.finrank ℝ (Hermitian ι) = Fintype.card ι ^ 2 := by
  have h := (selfAdjointPairEquiv (Matrix ι ι ℂ)).finrank_eq
  rw [Module.finrank_prod] at h
  have hm : Module.finrank ℝ (Matrix ι ι ℂ) = 2 * Fintype.card ι ^ 2 := by
    simp only [Module.finrank_matrix, Complex.finrank_real_complex]
    ring
  rw [hm] at h
  change 2 * Fintype.card ι ^ 2 = Module.finrank ℝ (Hermitian ι) + Module.finrank ℝ (Hermitian ι) at h
  omega

end SixBirdsQGGR
