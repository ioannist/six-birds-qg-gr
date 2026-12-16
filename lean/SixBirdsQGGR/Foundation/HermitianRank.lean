import SixBirdsQGGR.Foundation.MatrixRank
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

/-! Actual full-carrier eigenvalue multiplicities. For Hermitian matrices,
kernel dimension counts zero eigenvalues; for densities, rank counts positive
eigenvalues. Eigenvalues retain their original finite index multiplicities. -/
noncomputable section
open scoped ComplexOrder
namespace SixBirdsQGGR
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem matrix_nullity_zero_eigenvalues (M : CMatrix A A) (hM : M.IsHermitian) :
    matrixNullity M=Fintype.card {a // hM.eigenvalues a=0} := by
  classical
  rw [matrix_nullity_eq_sub_rank,hM.rank_eq_card_non_zero_eigs]
  simpa only [not_not] using (Fintype.card_subtype_compl (fun a => hM.eigenvalues a≠0)).symm

theorem density_rank_positive_eigenvalues (ρ : Density A) :
    ρ.matrix.rank=Fintype.card {a // 0<ρ.positive.isHermitian.eigenvalues a} := by
  classical
  rw [ρ.positive.isHermitian.rank_eq_card_non_zero_eigs]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro a
  constructor
  · intro hn
    exact lt_of_le_of_ne (ρ.positive.eigenvalues_nonneg a) (Ne.symm hn)
  · exact ne_of_gt

end SixBirdsQGGR
