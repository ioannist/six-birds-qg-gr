import SixBirdsQGGR.Tensors.Q5MaskProbabilities
import SixBirdsQGGR.Foundation.Frobenius

/-! Actual full-matrix purity return between a physical mask and its
complement, with the double-complement carrier cast explicitly retained. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR

theorem matrixPurity_submatrix_equiv {I J : Type*} [Fintype I] [Fintype J]
    (M : CMatrix I I) (e : J ≃ I) : matrixPurity (M.submatrix e e)=matrixPurity M := by
  unfold matrixPurity
  rw [Matrix.submatrix_mul_equiv]
  congr 1
  exact e.sum_comp (fun i => (M*M) i i)

namespace Q5

def maskCoordinateCast {S T : Finset (Fin 8)} (h : S=T) : MaskCoordinates S ≃ MaskCoordinates T :=
  Equiv.cast (congrArg MaskCoordinates h)

theorem maskCoordinateCast_restriction {S T : Finset (Fin 8)} (h : S=T) (x : Fin 8 → Fin 3) :
    maskCoordinateCast h (fun i => x i.val)=(fun i => x i.val) := by
  subst T
  rfl

-- This file uses only the existing eight-coordinate carrier, independently of
-- the open-boundary contraction module.

def complementRegion (A : Finset (Fin 8)) :
    (HalfBoundary × HalfBoundary) ≃ MaskCoordinates A × MaskCoordinates Aᶜ :=
  ((maskRegion Aᶜ).trans (Equiv.prodCongr (Equiv.refl _)
    (maskCoordinateCast (compl_compl A)))).trans (Equiv.prodComm _ _)

theorem complementRegion_eq (A : Finset (Fin 8)) : complementRegion A=maskRegion A := by
  apply Equiv.ext
  intro b
  apply Prod.ext
  · change maskCoordinateCast (compl_compl A) (fun i => physicalCoordinates b i.val)=_
    exact maskCoordinateCast_restriction _ _
  · rfl

theorem complement_regionalKet (A : Finset (Fin 8)) (lam : Fin 3 → Fin 3 → ℂ) :
    regionalKet (maskRegion A) lam=
      ((regionalKet (maskRegion Aᶜ) lam).submatrix id (maskCoordinateCast (compl_compl A)).symm)ᵀ := by
  rw [← complementRegion_eq A]
  rfl

theorem actual_complement_purity (A : Finset (Fin 8)) (t : ℝ) :
    matrixPurity (regionalState (maskRegion A) t).marginalRight.matrix=
      matrixPurity (regionalState (maskRegion Aᶜ) t).marginalRight.matrix := by
  simp only [regionalState_reduction,regional_reduction_return,complement_regionalKet A (complexAmplitude t)]
  rw [← pure_complement_purity]
  have hg :
      (regionalKet (maskRegion Aᶜ) (complexAmplitude t)).submatrix id (maskCoordinateCast (compl_compl A)).symm*
        ((regionalKet (maskRegion Aᶜ) (complexAmplitude t)).submatrix id
          (maskCoordinateCast (compl_compl A)).symm)ᴴ=
      regionalKet (maskRegion Aᶜ) (complexAmplitude t)*(regionalKet (maskRegion Aᶜ) (complexAmplitude t))ᴴ := by
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    rfl
  rw [hg]

end Q5
end SixBirdsQGGR
