import SixBirdsQGGR.Entropy.SupportedVariation

noncomputable section
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace SixBirdsQGGR.MatrixCalculus
variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq η]

/-- Actual rectangular matrix multiplication as a real continuous bilinear map.
Finite dimensionality supplies continuity in the explicitly selected matrix norm. -/
def mul : CMatrix ι κ →L[ℝ] CMatrix κ η →L[ℝ] CMatrix ι η :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => (mulLinearMap ℝ A).toContinuousLinearMap
    map_add' := by intro A B; ext1 C; exact Matrix.add_mul A B C
    map_smul' := by intro r A; ext1 C; exact Matrix.smul_mul r A C }

@[simp] theorem mul_apply (A : CMatrix ι κ) (B : CMatrix κ η) : mul A B=A*B := rfl

def adjoint : CMatrix ι κ →L[ℝ] CMatrix κ ι :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.conjTranspose
    map_add' := Matrix.conjTranspose_add
    map_smul' := by intro r A; simp [Matrix.conjTranspose_smul] }

@[simp] theorem adjoint_apply (A : CMatrix ι κ) : adjoint A=Aᴴ := rfl

theorem hasDerivAt_mul (A : ℝ → CMatrix ι κ) (B : ℝ → CMatrix κ η)
    (dA : CMatrix ι κ) (dB : CMatrix κ η) (t : ℝ)
    (hA : HasDerivAt A dA t) (hB : HasDerivAt B dB t) :
    HasDerivAt (fun s => A s*B s) (dA*B t+A t*dB) t := by
  simpa only [mul_apply,add_comm] using
    (mul (ι := ι) (κ := κ) (η := η)).hasDerivAt_of_bilinear hA hB

theorem hasDerivAt_adjoint (A : ℝ → CMatrix ι κ) (dA : CMatrix ι κ) (t : ℝ)
    (hA : HasDerivAt A dA t) : HasDerivAt (fun s => (A s)ᴴ) dAᴴ t :=
  (adjoint (ι := ι) (κ := κ)).hasFDerivAt.comp_hasDerivAt t hA

end SixBirdsQGGR.MatrixCalculus
