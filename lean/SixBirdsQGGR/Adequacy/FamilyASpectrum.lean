import SixBirdsQGGR.Adequacy.FamilyA
import SixBirdsQGGR.Foundation.PartialTrace
import SixBirdsQGGR.Foundation.TwoQubit
import SixBirdsQGGR.Foundation.Negativity

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.FamilyA

/-- The physical CZ channel followed by tracing the declared b spectator. -/
def outputState (t : ℝ) (ht0 : -1 ≤ t) (ht1 : t ≤ 1) : Density (Fin 4) :=
  ((QubitGates.czChannel.apply (state t ht0 ht1)).reindex
    (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm).marginalRight

def outputMatrix (t : ℝ) : CMatrix (Fin 4) (Fin 4) :=
  !![1/4, 1/4, (t:ℂ)/4, -(t:ℂ)/4;
     1/4, 1/4, (t:ℂ)/4, -(t:ℂ)/4;
     (t:ℂ)/4, (t:ℂ)/4, 1/4, -(1/4);
     -(t:ℂ)/4, -(t:ℂ)/4, -(1/4), 1/4]

theorem outputState_matrix (t : ℝ) (ht0 : -1 ≤ t) (ht1 : t ≤ 1) :
    (outputState t ht0 ht1).matrix = outputMatrix t := by
  have hc : (QubitGates.czChannel.apply (state t ht0 ht1)).matrix =
      QubitGates.cz * matrix t * QubitGates.cz.conjTranspose := by
    simp [QubitGates.czChannel, KrausChannel.apply, KrausChannel.ofIsometry, krausMap,
      state_matrix]
  ext i j
  change (∑ b : Fin 2, (QubitGates.czChannel.apply (state t ht0 ht1)).matrix
    (finProdFinEquiv (i, b)) (finProdFinEquiv (j, b))) = outputMatrix t i j
  rw [hc, QubitGates.cz_adjoint]
  fin_cases i <;> fin_cases j <;>
    norm_num [QubitGates.cz, QubitGates.czPhase, Matrix.mul_diagonal, Matrix.diagonal_mul,
      matrix, outputMatrix, Fin.sum_univ_succ, finProdFinEquiv] <;> ring

theorem outputMatrix_hermitian (t : ℝ) : (outputMatrix t).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [outputMatrix, Matrix.conjTranspose_apply, map_ofNat]

theorem outputMatrix_trace (t : ℝ) : Matrix.trace (outputMatrix t) = 1 := by
  norm_num [Matrix.trace, outputMatrix, Fin.sum_univ_succ]

def transposed (t : ℝ) := TwoQubit.partialTranspose (outputMatrix t)
def eigenvalueList (t : ℝ) : Fin 4 → ℝ := ![1/2, 1/2, -t/2, t/2]

theorem transposed_hermitian (t : ℝ) : (transposed t).IsHermitian :=
  TwoQubit.partialTranspose_hermitian _ (outputMatrix_hermitian t)

theorem transposed_trace (t : ℝ) : Matrix.trace (transposed t) = 1 :=
  (TwoQubit.trace_partialTranspose _).trans (outputMatrix_trace t)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem transposed_charpoly (t : ℝ) :
    (transposed t).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (eigenvalueList t i : ℂ)) := by
  apply Polynomial.funext
  intro z
  rw [Matrix.eval_charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.prod_univ_succ]
  norm_num [Matrix.det_fin_three, Matrix.submatrix_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, transposed, TwoQubit.partialTranspose,
    TwoQubit.first, TwoQubit.second, TwoQubit.index, finProdFinEquiv,
    outputMatrix, eigenvalueList, Fin.succAbove, Fin.lt_def, Fin.ext_iff]
  norm_num [Matrix.cons_val_two, Matrix.cons_val_three]
  push_cast
  ring

/-- The complete characteristic polynomial determines all spectral multiplicities. -/
theorem spectral_sum (t : ℝ) (f : ℝ → ℝ) :
    (∑ i, f ((transposed_hermitian t).eigenvalues i)) =
      f (1/2) + f (1/2) + f (-t/2) + f (t/2) := by
  rw [sum_eigenvalues_of_charpoly _ (transposed_hermitian t) _ (transposed_charpoly t)]
  simp [eigenvalueList, Fin.sum_univ_succ, add_assoc]

theorem eigenvalueList_negative_sum (t : ℝ) :
    (∑ i, max 0 (-eigenvalueList t i)) = |t| / 2 := by
  norm_num [eigenvalueList, Fin.sum_univ_succ]
  rcases le_total 0 t with ht | ht
  · have hp : 0 ≤ -(-t / 2) := by linarith
    have hn : -(t / 2) ≤ 0 := by linarith
    rw [abs_of_nonneg ht, max_eq_right hp, max_eq_left hn]
    ring
  · have hn : -(-t / 2) ≤ 0 := by linarith
    have hp : 0 ≤ -(t / 2) := by linarith
    rw [abs_of_nonpos ht, max_eq_left hn, max_eq_right hp]
    ring

theorem negativity_formula (t : ℝ) : negativity (transposed t) = |t| / 2 := by
  rw [negativity_of_charpoly _ (transposed_hermitian t) (transposed_trace t)
    (eigenvalueList t) (transposed_charpoly t), eigenvalueList_negative_sum]

/-- Full target return for every admissible Family A density, including t<0. -/
theorem state_negativity (t : ℝ) (ht0 : -1 ≤ t) (ht1 : t ≤ 1) :
    negativity (TwoQubit.partialTranspose (outputState t ht0 ht1).matrix) = |t| / 2 := by
  rw [outputState_matrix]
  exact negativity_formula t

end SixBirdsQGGR.FamilyA
