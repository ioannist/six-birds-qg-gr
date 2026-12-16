import SixBirdsQGGR.Entropy.SupportedLog
import SixBirdsQGGR.Entropy.DiagonalCalculus
import SixBirdsQGGR.Entropy.DiagonalCurve
import SixBirdsQGGR.Foundation.States

/-! Literal P14 partial-isometry and ambient-kernel controls. The actual
supported logarithm of the tensor density requires the support sandwich. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.TensorControl

def kernelProbability : Fin 2 → ℝ := ![1,0]
def partnerProbability : Fin 2 → ℝ := ![9/25,16/25]
def kernelState : Density (Fin 2) := Density.diagonal kernelProbability
  (by intro i; fin_cases i <;> norm_num [kernelProbability])
  (by norm_num [kernelProbability,Fin.sum_univ_succ])
def partnerState : Density (Fin 2) := Density.diagonal partnerProbability
  (by intro i; fin_cases i <;> norm_num [partnerProbability])
  (by norm_num [partnerProbability,Fin.sum_univ_succ])
def partialIsometry : CMatrix (Fin 2) (Fin 2) := kernelState.matrix
def kernelProduct : Density (Fin 2 × Fin 2) := kernelState.tensor partnerState
def tensorSupport : CMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) := kernelState.matrix ⊗ₖ 1
def partnerModular : CMatrix (Fin 2) (Fin 2) :=
  Matrix.diagonal (fun i => (-Real.log (partnerProbability i):ℂ))
def actualModular : CMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) := kernelState.matrix ⊗ₖ partnerModular
def unsandwichedModular : CMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) := (1 : CMatrix (Fin 2) (Fin 2)) ⊗ₖ partnerModular

theorem partialIsometry_gram : partialIsometryᴴ*partialIsometry=partialIsometry := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [partialIsometry,kernelState,Density.diagonal,kernelProbability,
      Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply]

theorem partialIsometry_idempotent : partialIsometry*partialIsometry=partialIsometry := by
  simpa [partialIsometry,kernelState,Density.diagonal,Matrix.diagonal_conjTranspose,
    kernelProbability] using partialIsometry_gram

theorem partialIsometry_not_encoding : ¬ IsEncoding partialIsometry := by
  intro h
  rw [IsEncoding,partialIsometry_gram] at h
  have he := congrArg (fun M : CMatrix (Fin 2) (Fin 2) => M 1 1) h
  norm_num [partialIsometry,kernelState,Density.diagonal,kernelProbability] at he

theorem partialIsometry_trace_loss :
    Matrix.trace (partialIsometry*partnerState.matrix*partialIsometryᴴ)=(9/25:ℂ) := by
  norm_num [partialIsometry,kernelState,partnerState,Density.diagonal,kernelProbability,
    partnerProbability,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply]

theorem partialIsometry_not_trace_preserving :
    Matrix.trace (partialIsometry*partnerState.matrix*partialIsometryᴴ)≠1 := by
  rw [partialIsometry_trace_loss]
  norm_num

theorem kernelProduct_diagonal : kernelProduct.matrix=
    Matrix.diagonal (fun i : Fin 2 × Fin 2 =>
      ((kernelProbability i.1*partnerProbability i.2:ℝ):ℂ)) := by
  change Matrix.diagonal _ ⊗ₖ Matrix.diagonal _ = _
  rw [Matrix.diagonal_kronecker_diagonal]
  simp only [Complex.ofReal_mul]

theorem kernelProduct_supported_modular : -supportedLog kernelProduct.matrix=actualModular := by
  rw [kernelProduct_diagonal,supportedLog,cfc_real_diagonal]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [actualModular,kernelState,Density.diagonal,kernelProbability,partnerProbability,
      partnerModular,Matrix.kronecker_apply,Matrix.diagonal_apply]

theorem tensorSupport_idempotent : tensorSupport*tensorSupport=tensorSupport := by
  change (partialIsometry ⊗ₖ 1)*(partialIsometry ⊗ₖ 1)=partialIsometry ⊗ₖ 1
  rw [← Matrix.mul_kronecker_mul,partialIsometry_idempotent,Matrix.one_mul]

theorem support_sandwich_restores_actual :
    tensorSupport*unsandwichedModular*tensorSupport= -supportedLog kernelProduct.matrix := by
  rw [kernelProduct_supported_modular]
  change (partialIsometry ⊗ₖ 1)*(1 ⊗ₖ partnerModular)*(partialIsometry ⊗ₖ 1)=
    partialIsometry ⊗ₖ partnerModular
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one,Matrix.one_mul,partialIsometry_idempotent]

theorem unsandwiched_modular_wrong : unsandwichedModular≠ -supportedLog kernelProduct.matrix := by
  rw [kernelProduct_supported_modular]
  intro h
  have he := congrArg (fun M : CMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) => (M (1,0) (1,0)).re) h
  norm_num [unsandwichedModular,actualModular,partnerModular,kernelState,Density.diagonal,
    kernelProbability,partnerProbability,Matrix.kronecker_apply] at he

end SixBirdsQGGR.TensorControl
