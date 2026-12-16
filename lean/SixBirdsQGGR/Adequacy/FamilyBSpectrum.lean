import SixBirdsQGGR.Adequacy.FamilyB
import SixBirdsQGGR.Foundation.PartialTrace
import SixBirdsQGGR.Foundation.TwoQubit
import SixBirdsQGGR.Foundation.Negativity

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.FamilyB

/-- The two mass bits are the four-label factor, rather than the spectator matter. -/
def cz : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal ![1, 1, 1, -1]

theorem cz_adjoint : cz.conjTranspose = cz := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cz, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Fin.ext_iff]

theorem cz_isometry : IsEncoding cz := by
  rw [IsEncoding, cz_adjoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cz, Matrix.diagonal_mul, Matrix.diagonal_apply, Fin.ext_iff]

def outputState (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : Density (Fin 4) :=
  (labelState c hc0 hc1).encode cz cz_isometry

def fullOutput (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (matter : Density (Fin 4)) :
    Density (Fin 16) := (outputState c hc0 hc1).tensorFlat matter

def fullMediator : CMatrix (Fin 16) (Fin 16) :=
  (cz ⊗ₖ (1 : CMatrix (Fin 4) (Fin 4))).submatrix
    (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm
    (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm

theorem fullMediator_isometry : IsEncoding fullMediator := by
  have hc : cz.conjTranspose * cz = 1 := cz_isometry
  unfold IsEncoding fullMediator
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hc]
  simp

theorem ordered_cross_terms_twelve :
    (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)).card = 12 := by decide

/-- The full 16D evolution really acts on the mass-label factor and retains all matter. -/
theorem fullOutput_physical (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (matter : Density (Fin 4)) :
    (fullOutput c hc0 hc1 matter).matrix =
      fullMediator * (state c hc0 hc1 matter).matrix * fullMediator.conjTranspose := by
  change (((cz * (labelState c hc0 hc1).matrix * cz.conjTranspose) ⊗ₖ matter.matrix).submatrix
    (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm
    (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm) = _
  simp only [fullMediator, state, Density.tensorFlat, Density.reindex, Density.tensor,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem trace_matter (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (matter : Density (Fin 4)) :
    partialTraceRight ((outputState c hc0 hc1).matrix ⊗ₖ matter.matrix) =
      (outputState c hc0 hc1).matrix := by
  ext i j
  change (∑ b, (outputState c hc0 hc1).matrix i j * matter.matrix b b) = _
  rw [← Finset.mul_sum]
  change (outputState c hc0 hc1).matrix i j * Matrix.trace matter.matrix = _
  rw [matter.trace_one, mul_one]

def reducedFullOutput (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (matter : Density (Fin 4)) :
    Density (Fin 4) :=
  ((fullOutput c hc0 hc1 matter).reindex
    (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm).marginalRight

theorem reducedFullOutput_matrix (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (matter : Density (Fin 4)) :
    (reducedFullOutput c hc0 hc1 matter).matrix = (outputState c hc0 hc1).matrix := by
  ext i j
  change (∑ b : Fin 4, (fullOutput c hc0 hc1 matter).matrix (finProdFinEquiv (i, b))
    (finProdFinEquiv (j, b))) = _
  simp only [fullOutput, Density.tensorFlat, Density.reindex, Density.tensor,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply]
  rw [← Finset.mul_sum]
  change (outputState c hc0 hc1).matrix i j * Matrix.trace matter.matrix = _
  rw [matter.trace_one, mul_one]

def outputMatrix (c : ℝ) : CMatrix (Fin 4) (Fin 4) :=
  !![1/4, (c:ℂ)/4, (c:ℂ)/4, -(c:ℂ)/4;
     (c:ℂ)/4, 1/4, (c:ℂ)/4, -(c:ℂ)/4;
     (c:ℂ)/4, (c:ℂ)/4, 1/4, -(c:ℂ)/4;
     -(c:ℂ)/4, -(c:ℂ)/4, -(c:ℂ)/4, 1/4]

theorem outputState_matrix (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (outputState c hc0 hc1).matrix = outputMatrix c := by
  change cz * (labelState c hc0 hc1).matrix * cz.conjTranspose = _
  rw [labelState_matrix, cz_adjoint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cz, Matrix.diagonal_mul, Matrix.mul_diagonal, labelMatrix,
      outputMatrix, Fin.ext_iff] <;> ring

theorem outputMatrix_hermitian (c : ℝ) : (outputMatrix c).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [outputMatrix, Matrix.conjTranspose_apply, map_ofNat]

theorem outputMatrix_trace (c : ℝ) : Matrix.trace (outputMatrix c) = 1 := by
  norm_num [Matrix.trace, outputMatrix, Fin.sum_univ_succ]

def transposed (c : ℝ) := TwoQubit.partialTranspose (outputMatrix c)
def eigenvalueList (c : ℝ) : Fin 4 → ℝ := ![(1-3*c)/4, (1+c)/4, (1+c)/4, (1+c)/4]

theorem transposed_hermitian (c : ℝ) : (transposed c).IsHermitian :=
  TwoQubit.partialTranspose_hermitian _ (outputMatrix_hermitian c)

theorem transposed_trace (c : ℝ) : Matrix.trace (transposed c) = 1 :=
  (TwoQubit.trace_partialTranspose _).trans (outputMatrix_trace c)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem transposed_charpoly (c : ℝ) :
    (transposed c).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (eigenvalueList c i : ℂ)) := by
  apply Polynomial.funext
  intro z
  rw [Matrix.eval_charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.prod_univ_succ]
  norm_num [Matrix.det_fin_three, Matrix.submatrix_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, transposed, TwoQubit.partialTranspose,
    TwoQubit.first, TwoQubit.second, TwoQubit.index, finProdFinEquiv,
    outputMatrix, eigenvalueList, Fin.succAbove, Fin.lt_def, Fin.ext_iff]
  push_cast
  ring

theorem spectral_sum (c : ℝ) (f : ℝ → ℝ) :
    (∑ i, f ((transposed_hermitian c).eigenvalues i)) =
      f ((1-3*c)/4) + 3 * f ((1+c)/4) := by
  rw [sum_eigenvalues_of_charpoly _ (transposed_hermitian c) _ (transposed_charpoly c)]
  simp [eigenvalueList, Fin.sum_univ_succ]
  ring

theorem eigenvalueList_negative_sum (c : ℝ) (hc0 : 0 ≤ c) :
    (∑ i, max 0 (-eigenvalueList c i)) = max 0 ((3*c-1)/4) := by
  norm_num [eigenvalueList, Fin.sum_univ_succ]
  have h : -((1+c)/4) ≤ 0 := by linarith
  simp only [max_eq_left h, add_zero, zero_add]
  congr 1
  ring

theorem negativity_formula (c : ℝ) (hc0 : 0 ≤ c) :
    negativity (transposed c) = max 0 ((3*c-1)/4) := by
  rw [negativity_of_charpoly _ (transposed_hermitian c) (transposed_trace c)
    (eigenvalueList c) (transposed_charpoly c), eigenvalueList_negative_sum c hc0]

theorem state_negativity (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    negativity (TwoQubit.partialTranspose (outputState c hc0 hc1).matrix) =
      max 0 ((3*c-1)/4) := by
  rw [outputState_matrix]
  exact negativity_formula c hc0

theorem full_state_negativity (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (matter : Density (Fin 4)) :
    negativity (TwoQubit.partialTranspose (reducedFullOutput c hc0 hc1 matter).matrix) =
      max 0 ((3*c-1)/4) := by
  rw [reducedFullOutput_matrix]
  exact state_negativity c hc0 hc1

end SixBirdsQGGR.FamilyB
