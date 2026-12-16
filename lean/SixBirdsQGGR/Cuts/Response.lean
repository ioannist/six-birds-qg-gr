import SixBirdsQGGR.Entropy.SupportedVariation
import SixBirdsQGGR.Foundation.HilbertSchmidt

noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology

namespace SixBirdsQGGR.ModularCut

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def densitySelfAdjoint (σ : Density ι) : EntropyVariation.SelfAdjointMatrix ι :=
  ⟨σ.matrix,σ.positive.isHermitian⟩

/-- The modular covector is constructed from the actual state and response. -/
def modularCovector (σ : Density ι)
    (R : X →L[ℝ] EntropyVariation.SelfAdjointMatrix ι) : X →L[ℝ] ℝ :=
  -(EntropyVariation.matrixRealTrace.comp
    (((ContinuousLinearMap.mul ℝ (CMatrix ι ι)).flip (supportedLog σ.matrix)).comp
      (EntropyVariation.selfAdjointCoe.comp R)))

theorem modularCovector_apply (σ : Density ι)
    (R : X →L[ℝ] EntropyVariation.SelfAdjointMatrix ι) (v : X) :
    modularCovector σ R v=(Matrix.trace ((R v : CMatrix ι ι)*(-supportedLog σ.matrix))).re := by
  simp [modularCovector,EntropyVariation.matrixRealTrace,EntropyVariation.selfAdjointCoe]

def entropyAlong (σ : Density ι)
    (R : X →L[ℝ] EntropyVariation.SelfAdjointMatrix ι) (v : X) (t : ℝ) : ℝ :=
  vonNeumannEntropy ((densitySelfAdjoint σ+t • R v : EntropyVariation.SelfAdjointMatrix ι) :
    CMatrix ι ι)

theorem entropyAlong_hasDerivAt (σ : Density ι) (hσ : σ.matrix.PosDef)
    (R : X →L[ℝ] EntropyVariation.SelfAdjointMatrix ι)
    (hR : ∀ v, Matrix.trace (R v : CMatrix ι ι)=0) (v : X) :
    HasDerivAt (entropyAlong σ R v) (modularCovector σ R v) 0 := by
  rw [modularCovector_apply]
  exact EntropyVariation.affine_entropy_hasDerivAt (densitySelfAdjoint σ) (R v)
    hσ σ.trace_one (hR v)

theorem entropyAlong_admissible (σ : Density ι) (hσ : σ.matrix.PosDef)
    (R : X →L[ℝ] EntropyVariation.SelfAdjointMatrix ι)
    (hR : ∀ v, Matrix.trace (R v : CMatrix ι ι)=0) (v : X) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ ρ : Density ι,
      ρ.matrix=((densitySelfAdjoint σ+t • R v : EntropyVariation.SelfAdjointMatrix ι) :
        CMatrix ι ι) ∧ ρ.matrix.PosDef :=
  EntropyVariation.affine_admissible (densitySelfAdjoint σ) (R v) hσ σ.trace_one (hR v)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def supportedEntropyAlong (V : CMatrix κ ι) (σ : Density ι)
    (R : X →L[ℝ] EntropyVariation.SelfAdjointMatrix ι) (v : X) (t : ℝ) : ℝ :=
  vonNeumannEntropy (V*((densitySelfAdjoint σ+t • R v :
    EntropyVariation.SelfAdjointMatrix ι) : CMatrix ι ι)*Vᴴ)

theorem supportedEntropyAlong_hasDerivAt (V : CMatrix κ ι) (hV : IsEncoding V)
    (σ : Density ι) (hσ : σ.matrix.PosDef)
    (R : X →L[ℝ] EntropyVariation.SelfAdjointMatrix ι)
    (hR : ∀ v, Matrix.trace (R v : CMatrix ι ι)=0) (v : X) :
    HasDerivAt (supportedEntropyAlong V σ R v) (modularCovector σ R v) 0 := by
  apply (entropyAlong_hasDerivAt σ hσ R hR v).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t => vonNeumannEntropy_isometry V hV _
    (EntropyVariation.selfAdjoint_isHermitian _)

/-- Ordinary real HS matrices and the entropy calculus use the same actual
Hermitian entries; only their norms differ. Finite dimensionality supplies continuity. -/
def hsToSelfAdjoint : HS.HermitianSpace ι →L[ℝ] EntropyVariation.SelfAdjointMatrix ι :=
  (HS.hermitianEquiv ι).symm.toLinearMap.toContinuousLinearMap

theorem hsToSelfAdjoint_matrix (v : HS.HermitianSpace ι) :
    (hsToSelfAdjoint v : CMatrix ι ι)=HS.toMatrix v := rfl

def hsModular (σ : Density ι) : HS.HermitianSpace ι :=
  HS.hermitianEquiv ι ⟨-supportedLog σ.matrix,by
    exact (supportedLog_hermitian σ.matrix σ.positive.isHermitian).neg⟩

theorem hsModular_matrix (σ : Density ι) :
    HS.toMatrix (hsModular σ)=-supportedLog σ.matrix := rfl

end SixBirdsQGGR.ModularCut
