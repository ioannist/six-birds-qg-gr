import SixBirdsQGGR.Entropy.VonNeumann
import SixBirdsQGGR.Foundation.States

noncomputable section
open scoped BigOperators Kronecker Matrix ComplexOrder
namespace SixBirdsQGGR

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem tensor_spectral_diagonalization (A : CMatrix ι ι) (B : CMatrix κ κ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ W : CMatrix (ι × κ) (ι × κ), IsEncoding W ∧
      A ⊗ₖ B=W*Matrix.diagonal
        (fun p : ι × κ => ((hA.eigenvalues p.1*hB.eigenvalues p.2 : ℝ) : ℂ))*Wᴴ := by
  let U : CMatrix ι ι := hA.eigenvectorUnitary
  let V : CMatrix κ κ := hB.eigenvectorUnitary
  have hU : IsEncoding U := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hV : IsEncoding V := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hUV : IsEncoding (U ⊗ₖ V) := by
    change (U ⊗ₖ V)ᴴ*(U ⊗ₖ V)=1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV,
      Matrix.one_kronecker_one]
  let d : ι × κ → ℝ := fun p => hA.eigenvalues p.1*hB.eigenvalues p.2
  have hs : A ⊗ₖ B=(U ⊗ₖ V)*Matrix.diagonal (fun p => (d p : ℂ))*(U ⊗ₖ V)ᴴ := by
    conv_lhs => rw [hA.spectral_theorem, hB.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_kronecker_mul,
      Matrix.diagonal_kronecker_diagonal, Matrix.conjTranspose_kronecker]
    simp [U,V,d,Matrix.star_eq_conjTranspose]
  exact ⟨U ⊗ₖ V,hUV,hs⟩

/-- Every product eigenvalue appears with its full multiplicity, including zeros. -/
theorem charpoly_tensor (A : CMatrix ι ι) (B : CMatrix κ κ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpoly=∏ p : ι × κ,
      (Polynomial.X-Polynomial.C ((hA.eigenvalues p.1*hB.eigenvalues p.2 : ℝ) : ℂ)) := by
  obtain ⟨W,hW,hs⟩ := tensor_spectral_diagonalization A B hA hB
  rw [hs, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul,
    Matrix.charpoly_diagonal]

theorem vonNeumannEntropy_tensor_spectral (A : CMatrix ι ι) (B : CMatrix κ κ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    vonNeumannEntropy (A ⊗ₖ B)=
      -∑ p : ι × κ, (hA.eigenvalues p.1*hB.eigenvalues p.2)*
        Real.log (hA.eigenvalues p.1*hB.eigenvalues p.2) := by
  obtain ⟨W,hW,hs⟩ := tensor_spectral_diagonalization A B hA hB
  have hd : (Matrix.diagonal
      (fun p : ι × κ => ((hA.eigenvalues p.1*hB.eigenvalues p.2 : ℝ) : ℂ))).IsHermitian := by
    simp [Matrix.IsHermitian, Complex.star_def]
  rw [hs, vonNeumannEntropy_unitary _ hW _ hd, vonNeumannEntropy_diagonal]

/-- Normalized tensor additivity for the intrinsic entropy; zero eigenvalues
are included and require no support/invertibility assumption. -/
theorem density_entropy_tensor (ρ : Density ι) (σ : Density κ) :
    vonNeumannEntropy (ρ.tensor σ).matrix=
      vonNeumannEntropy ρ.matrix+vonNeumannEntropy σ.matrix := by
  let l := ρ.positive.isHermitian.eigenvalues
  let m := σ.positive.isHermitian.eigenvalues
  have hl : ∑ i, l i=1 := density_eigenvalues_sum_one ρ
  have hm : ∑ j, m j=1 := density_eigenvalues_sum_one σ
  calc
    vonNeumannEntropy (ρ.tensor σ).matrix=
        ∑ i, ∑ j, Real.negMulLog (l i*m j) := by
      change vonNeumannEntropy (ρ.matrix ⊗ₖ σ.matrix)=_
      rw [vonNeumannEntropy_tensor_spectral _ _ ρ.positive.isHermitian σ.positive.isHermitian]
      simp [l,m,Real.negMulLog, Finset.sum_neg_distrib, Fintype.sum_prod_type]
    _ = ∑ i, ((∑ j, m j)*Real.negMulLog (l i)+l i*(∑ j, Real.negMulLog (m j))) := by
      simp only [Real.negMulLog_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    _ = (∑ i, Real.negMulLog (l i))+(∑ j, Real.negMulLog (m j)) := by
      rw [hm]
      simp only [one_mul, Finset.sum_add_distrib, ← Finset.sum_mul, hl]
    _ = vonNeumannEntropy ρ.matrix+vonNeumannEntropy σ.matrix := by
      rw [vonNeumannEntropy_hermitian _ ρ.positive.isHermitian,
        vonNeumannEntropy_hermitian _ σ.positive.isHermitian]
      simp [l,m,Real.negMulLog, Finset.sum_neg_distrib]

end SixBirdsQGGR
