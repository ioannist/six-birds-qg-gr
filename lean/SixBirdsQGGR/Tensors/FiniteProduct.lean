import SixBirdsQGGR.Entropy.SupportedLog
import SixBirdsQGGR.Foundation.States

/-! Finite dependent tensor products in the actual product basis. Empty bond
families give the one-dimensional scalar matrix; no binary-only restriction. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix

namespace SixBirdsQGGR.FiniteTensor

variable {E : Type*} [Fintype E] [DecidableEq E]
variable {ι κ η : E → Type*} [∀ e, Fintype (ι e)] [∀ e, Fintype (κ e)]
  [∀ e, Fintype (η e)]

/-- Actual entrywise product-basis tensor matrix, allowing rectangular factors. -/
def matrix (A : ∀ e, CMatrix (ι e) (κ e)) : CMatrix (∀ e, ι e) (∀ e, κ e) :=
  fun p q => ∏ e, A e (p e) (q e)

@[simp] theorem matrix_apply (A : ∀ e, CMatrix (ι e) (κ e)) (p q) :
    matrix A p q=∏ e, A e (p e) (q e) := rfl

theorem matrix_mul (A : ∀ e, CMatrix (ι e) (κ e))
    (B : ∀ e, CMatrix (κ e) (η e)) :
    matrix (fun e => A e*B e)=matrix A*matrix B := by
  ext p q
  simp only [matrix,Matrix.mul_apply,← Finset.prod_mul_distrib]
  exact Fintype.prod_sum _

theorem matrix_transpose (A : ∀ e, CMatrix (ι e) (κ e)) :
    matrix (fun e => (A e).transpose)=(matrix A).transpose := by
  ext p q
  rfl

theorem matrix_conjTranspose (A : ∀ e, CMatrix (ι e) (κ e)) :
    matrix (fun e => (A e)ᴴ)=(matrix A)ᴴ := by
  ext p q
  simp [matrix,Matrix.conjTranspose_apply,map_prod]

variable [∀ e, DecidableEq (ι e)]

theorem matrix_one : matrix (fun e => (1 : CMatrix (ι e) (ι e)))=1 := by
  classical
  ext p q
  by_cases h : p=q
  · subst q; simp [matrix]
  · obtain ⟨e,he⟩ : ∃ e, p e≠q e := by
      by_contra! hn
      exact h (funext hn)
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he])

theorem matrix_diagonal (d : ∀ e, ι e → ℂ) :
    matrix (fun e => Matrix.diagonal (d e))=
      Matrix.diagonal (fun p => ∏ e, d e (p e)) := by
  classical
  ext p q
  by_cases h : p=q
  · subst q; simp [matrix]
  · obtain ⟨e,he⟩ : ∃ e, p e≠q e := by
      by_contra! hn
      exact h (funext hn)
    rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he])

theorem matrix_isometry [∀ e, DecidableEq (κ e)]
    (A : ∀ e, CMatrix (ι e) (κ e)) (hA : ∀ e, IsEncoding (A e)) :
    IsEncoding (matrix A) := by
  change (matrix A)ᴴ*matrix A=1
  rw [← matrix_conjTranspose,← matrix_mul]
  have he : ∀ e, (A e)ᴴ*A e=1 := hA
  simp_rw [he]
  exact matrix_one

theorem trace_matrix (A : ∀ e, CMatrix (ι e) (ι e)) :
    Matrix.trace (matrix A)=∏ e, Matrix.trace (A e) := by
  change (∑ p : ∀ e, ι e, ∏ e, A e (p e) (p e))=∏ e, ∑ i, A e i i
  exact (Fintype.prod_sum (fun e i => A e i i)).symm

/-- Complete finite product diagonalization, including all product multiplicities. -/
theorem spectral_diagonalization (A : ∀ e, CMatrix (ι e) (ι e))
    (hA : ∀ e, (A e).IsHermitian) :
    ∃ W : CMatrix (∀ e, ι e) (∀ e, ι e), IsEncoding W ∧
      matrix A=W*Matrix.diagonal
        (fun p => ((∏ e, (hA e).eigenvalues (p e) : ℝ) : ℂ))*Wᴴ := by
  let U : ∀ e, CMatrix (ι e) (ι e) := fun e => (hA e).eigenvectorUnitary
  have hU : ∀ e, IsEncoding (U e) := fun e => Unitary.coe_star_mul_self (hA e).eigenvectorUnitary
  refine ⟨matrix U,matrix_isometry U hU,?_⟩
  have he : A=fun e => U e*Matrix.diagonal
      (fun i => ((hA e).eigenvalues i : ℂ))*(U e)ᴴ := by
    funext e
    simpa [U,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using (hA e).spectral_theorem
  conv_lhs => rw [he]
  rw [matrix_mul,matrix_mul,matrix_conjTranspose,matrix_diagonal]
  simp only [Complex.ofReal_prod]

theorem matrix_posSemidef (A : ∀ e, CMatrix (ι e) (ι e))
    (hA : ∀ e, (A e).PosSemidef) : (matrix A).PosSemidef := by
  obtain ⟨W,hW,he⟩ := spectral_diagonalization A (fun e => (hA e).isHermitian)
  rw [he]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro p
  exact Complex.zero_le_real.mpr (Finset.prod_nonneg (fun e _ => (hA e).eigenvalues_nonneg (p e)))

/-- The actual normalized product density, not a supplied product spectrum. -/
def density (ρ : ∀ e, Density (ι e)) : Density (∀ e, ι e) where
  matrix := matrix (fun e => (ρ e).matrix)
  positive := matrix_posSemidef _ (fun e => (ρ e).positive)
  trace_one := by rw [trace_matrix]; simp_rw [Density.trace_one]; simp

theorem charpoly (A : ∀ e, CMatrix (ι e) (ι e)) (hA : ∀ e, (A e).IsHermitian) :
    (matrix A).charpoly=∏ p : ∀ e, ι e,
      (Polynomial.X-Polynomial.C ((∏ e, (hA e).eigenvalues (p e) : ℝ) : ℂ)) := by
  obtain ⟨W,hW,he⟩ := spectral_diagonalization A hA
  rw [he,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,hW,Matrix.one_mul,Matrix.charpoly_diagonal]

end SixBirdsQGGR.FiniteTensor
