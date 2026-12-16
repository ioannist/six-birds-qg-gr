import SixBirdsQGGR.Tensors.Q5OpenBoundary
import SixBirdsQGGR.Tensors.FlatCutDefect
import SixBirdsQGGR.Tensors.Q5MaskSpectra

/-! Every original terminal-cut factorization, its complete wedge Gram and
full squared Frobenius defect. The opposite wedge is the actual remaining
local tensor contraction after the selected boundary legs are removed. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Q5

theorem terminal_cut_factorization (T : Finset (Fin 8)) (lam : Fin 3 → Fin 3 → ℂ) (t : ℝ) :
    (1 : CMatrix (MaskCoordinates T) (MaskCoordinates T))*boundaryCutBond T t*(openTerminalWedge T lam)ᵀ=
      regionalKet (maskRegion T) lam := by
  rw [boundaryCutBond_eq,openTerminalWedge_return,Matrix.transpose_smul,Matrix.transpose_transpose]
  simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul,ne_of_gt (cutScale_pos T)]

theorem original_terminal_pure_factorization (T : Finset (Fin 8)) (lam : Fin 3 → Fin 3 → ℂ) (t : ℝ) :
    (IsometricCut.pureMatrix (ket (diagonalBonds lam))).submatrix (maskRegion T).symm (maskRegion T).symm=
      IsometricCut.pureMatrix ((1 : CMatrix (MaskCoordinates T) (MaskCoordinates T))*boundaryCutBond T t*
        (openTerminalWedge T lam)ᵀ) := by
  rw [regional_pure_return,terminal_cut_factorization]

theorem terminal_wedge_gram (T : Finset (Fin 8)) (lam : Fin 3 → Fin 3 → ℂ) :
    (openTerminalWedge T lam)ᴴ*openTerminalWedge T lam=
      (3 : ℝ)^T.card • (regionalReduction (maskRegion T) lam)ᵀ := by
  rw [openTerminalWedge_return,scaled_transpose_gram,cutScale_sq,regional_reduction_return]

theorem terminal_wedge_curve_gram (T : Finset (Fin 8)) (t : ℝ) :
    (openTerminalWedge T (complexAmplitude t))ᴴ*openTerminalWedge T (complexAmplitude t)=
      (3 : ℝ)^T.card • ((regionalState (maskRegion T) t).marginalRight.matrix)ᵀ := by
  rw [terminal_wedge_gram,regionalState_reduction]

theorem terminal_wedge_frobenius_defect (T : Finset (Fin 8)) (t : ℝ) :
    frobeniusSq ((openTerminalWedge T (complexAmplitude t))ᴴ*openTerminalWedge T (complexAmplitude t)-1)=
      ((3 : ℝ)^T.card)^2*matrixPurity (regionalState (maskRegion T) t).marginalRight.matrix-(3 : ℝ)^T.card := by
  have hc : cutScale T^2=(Fintype.card (MaskCoordinates T) : ℝ) := by
    rw [maskCoordinates_card,cutScale_sq]
    norm_cast
  have he : (regionalState (maskRegion T) t).marginalRight.matrix=
      regionalKet (maskRegion T) (complexAmplitude t)*(regionalKet (maskRegion T) (complexAmplitude t))ᴴ := by
    rw [regionalState_reduction,regional_reduction_return]
  rw [openTerminalWedge_return]
  simpa [maskCoordinates_card] using flat_wedge_frobenius_defect
    (regionalState (maskRegion T) t).marginalRight _ he (cutScale T) hc

theorem terminal_identity_isometry (T : Finset (Fin 8)) :
    IsEncoding (1 : CMatrix (MaskCoordinates T) (MaskCoordinates T)) := by simp [IsEncoding]

theorem terminal_identity_defect (T : Finset (Fin 8)) :
    frobeniusSq (((1 : CMatrix (MaskCoordinates T) (MaskCoordinates T))ᴴ*1)-1)=0 := by
  simp [frobeniusSq]

end SixBirdsQGGR.Q5
