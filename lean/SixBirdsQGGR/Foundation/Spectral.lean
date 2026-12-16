import SixBirdsQGGR.Foundation.Matrix
import SixBirdsQGGR.Foundation.HermitianRank
import SixBirdsQGGR.Foundation.Negativity
import SixBirdsQGGR.Foundation.PositiveGramFactor

/-! Original I.CORE endpoint on actual complex matrices and real HS spaces.
This is an infrastructure theorem, with no selected protocol alphabet or
region/tangent family. Ordinary trace and product-basis tensor indices. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.RectangularAmplification

/-- The missing general ancillary bridge joined to existing genuine trace,
adjoint and real-dimension APIs. Completeness is the natural trace hypothesis;
complete positivity is derived from the actual Kraus matrices. -/
theorem original_I_CORE {ι κ α γ : Type*}
    [Fintype ι] [Fintype κ] [Fintype α] [Fintype γ] [DecidableEq ι] [DecidableEq α]
    (K : γ → CMatrix κ ι) (hK : ∑ r, (K r)ᴴ*K r=1)
    (M : CMatrix (ι × α) (ι × α)) (hM : M.PosSemidef) :
    (block (krausMap K) M).PosSemidef ∧
    Matrix.trace (block (krausMap K) M)=Matrix.trace M ∧
    (HS.kraus K).adjoint=HS.kraus (fun r => (K r)ᴴ) ∧
    Module.finrank ℝ (HS.HermitianSpace ι)=Fintype.card ι^2 ∧
    partialTraceRight (block (krausMap K) M)=krausMap K (partialTraceRight M) ∧
    (HS.kraus (fun r => K r ⊗ₖ (1 : CMatrix α α))).adjoint=
      HS.kraus (fun r => (K r)ᴴ ⊗ₖ (1 : CMatrix α α)) :=
  ⟨completely_positive K M hM,trace_preserving K hK M,HS.kraus_adjoint K,
    HS.finrank_hermitianSpace ι,partial_trace K M,amplified_adjoint K⟩

/-- Intrinsic full-carrier spectral return, allowing zero modes and d=0.
The spectral theorem constructs the diagonalization; it is never a record field. -/
theorem spectral_return {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : CMatrix ι ι) (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : CMatrix ι ι)*
      Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))*
        (hM.eigenvectorUnitary : CMatrix ι ι)ᴴ ∧
    traceNorm M=∑ i,|hM.eigenvalues i| ∧
    matrixNullity M=Fintype.card {i // hM.eigenvalues i=0} := by
  refine ⟨?_,traceNorm_hermitian M hM,matrix_nullity_zero_eigenvalues M hM⟩
  simpa only [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using hM.spectral_theorem

/-- Heterogeneous arbitrary finite products retain actual entries, ordinary
trace, PSD and the complete intrinsic product spectrum. Empty edge families
are the scalar tensor unit; empty factor carriers remain allowed. -/
theorem finite_tensor_return {E : Type*} [Fintype E] [DecidableEq E]
    {δ : E → Type*} [∀ e,Fintype (δ e)] [∀ e,DecidableEq (δ e)]
    (A : ∀ e,CMatrix (δ e) (δ e)) (hA : ∀ e,(A e).PosSemidef) :
    (FiniteTensor.matrix A).PosSemidef ∧
    Matrix.trace (FiniteTensor.matrix A)=∏ e,Matrix.trace (A e) ∧
    (FiniteTensor.matrix A).charpoly=∏ p : ∀ e,δ e,
      (Polynomial.X-Polynomial.C ((∏ e,(hA e).isHermitian.eigenvalues (p e) : ℝ) : ℂ)) :=
  ⟨FiniteTensor.matrix_posSemidef A hA,FiniteTensor.trace_matrix A,
    FiniteTensor.charpoly A (fun e => (hA e).isHermitian)⟩

end SixBirdsQGGR.RectangularAmplification
