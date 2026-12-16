import SixBirdsQGGR.Entropy.Tensor
import Mathlib.Data.Matrix.Block

/-! Intrinsic entropy of dependent direct sums and subnormalized tensor factors.
No division by sector probabilities is used, so zero blocks are included. -/
noncomputable section
open scoped BigOperators Kronecker Matrix ComplexOrder
namespace SixBirdsQGGR
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {δ : S → Type*} [∀ s, Fintype (δ s)] [∀ s, DecidableEq (δ s)]

theorem block_spectral_diagonalization (A : ∀ s, CMatrix (δ s) (δ s))
    (hA : ∀ s, (A s).IsHermitian) :
    ∃ W : CMatrix (Σ s, δ s) (Σ s, δ s), IsEncoding W ∧
      Matrix.blockDiagonal' A=W*Matrix.diagonal
        (fun p : Σ s, δ s => ((hA p.1).eigenvalues p.2 : ℂ))*Wᴴ := by
  let U : ∀ s, CMatrix (δ s) (δ s) := fun s => (hA s).eigenvectorUnitary
  have hU : ∀ s, IsEncoding (U s) := fun s => Unitary.coe_star_mul_self (hA s).eigenvectorUnitary
  refine ⟨Matrix.blockDiagonal' U,?_,?_⟩
  · change (Matrix.blockDiagonal' U)ᴴ*Matrix.blockDiagonal' U=1
    rw [Matrix.blockDiagonal'_conjTranspose,← Matrix.blockDiagonal'_mul]
    simp_rw [show ∀ s, (U s)ᴴ*U s=1 from hU]
    exact Matrix.blockDiagonal'_one
  · rw [Matrix.blockDiagonal'_conjTranspose,
      ← Matrix.blockDiagonal'_diagonal (fun s i => ((hA s).eigenvalues i : ℂ)),
      ← Matrix.blockDiagonal'_mul,← Matrix.blockDiagonal'_mul]
    apply congrArg Matrix.blockDiagonal'
    funext s
    simpa only [U,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using
      (hA s).spectral_theorem

theorem charpoly_blockDiagonal (A : ∀ s, CMatrix (δ s) (δ s))
    (hA : ∀ s, (A s).IsHermitian) :
    (Matrix.blockDiagonal' A).charpoly=∏ p : Σ s, δ s,
      (Polynomial.X-Polynomial.C ((hA p.1).eigenvalues p.2 : ℂ)) := by
  obtain ⟨W,hW,hs⟩ := block_spectral_diagonalization A hA
  rw [hs,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,hW,Matrix.one_mul,
    Matrix.charpoly_diagonal]

theorem vonNeumannEntropy_blockDiagonal (A : ∀ s, CMatrix (δ s) (δ s))
    (hA : ∀ s, (A s).IsHermitian) :
    vonNeumannEntropy (Matrix.blockDiagonal' A)=∑ s, vonNeumannEntropy (A s) := by
  obtain ⟨W,hW,hs⟩ := block_spectral_diagonalization A hA
  have hd : (Matrix.diagonal
      (fun p : Σ s, δ s => ((hA p.1).eigenvalues p.2 : ℂ))).IsHermitian := by
    simp [Matrix.IsHermitian,Complex.star_def]
  rw [hs,vonNeumannEntropy_unitary W hW _ hd,vonNeumannEntropy_diagonal]
  simp_rw [vonNeumannEntropy_hermitian _ (hA _)]
  rw [Fintype.sum_sigma,Finset.sum_neg_distrib]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The unnormalized tensor law needed for a sector marginal X tensor an edge
density. In particular X=0 contributes exactly zero, without normalizing X. -/
theorem entropy_tensor_density (X : CMatrix ι ι) (hX : X.IsHermitian) (τ : Density κ) :
    vonNeumannEntropy (X ⊗ₖ τ.matrix)=
      vonNeumannEntropy X+(Matrix.trace X).re*vonNeumannEntropy τ.matrix := by
  let l := hX.eigenvalues
  let m := τ.positive.isHermitian.eigenvalues
  have hl : ∑ i, l i=(Matrix.trace X).re := by
    have h := congrArg Complex.re hX.trace_eq_sum_eigenvalues
    simpa only [Complex.re_sum,Complex.ofReal_re] using h.symm
  have hm : ∑ j, m j=1 := density_eigenvalues_sum_one τ
  calc
    vonNeumannEntropy (X ⊗ₖ τ.matrix)=∑ i, ∑ j, Real.negMulLog (l i*m j) := by
      rw [vonNeumannEntropy_tensor_spectral X τ.matrix hX τ.positive.isHermitian]
      simp [l,m,Real.negMulLog,Finset.sum_neg_distrib,Fintype.sum_prod_type]
    _ = ∑ i, ((∑ j, m j)*Real.negMulLog (l i)+l i*(∑ j, Real.negMulLog (m j))) := by
      simp only [Real.negMulLog_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
    _ = (∑ i, Real.negMulLog (l i))+(Matrix.trace X).re*(∑ j, Real.negMulLog (m j)) := by
      rw [hm]
      simp only [one_mul,Finset.sum_add_distrib,← Finset.sum_mul,hl]
    _ = vonNeumannEntropy X+(Matrix.trace X).re*vonNeumannEntropy τ.matrix := by
      rw [vonNeumannEntropy_hermitian X hX,
        vonNeumannEntropy_hermitian _ τ.positive.isHermitian]
      simp [l,m,Real.negMulLog,Finset.sum_neg_distrib]

end SixBirdsQGGR
