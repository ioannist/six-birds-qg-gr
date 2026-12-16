import SixBirdsQGGR.Entropy.RelativeEntropy

/-! Return from a fixed positive support to its actual ambient density matrices.
The support inclusion is an arbitrary rectangular complex isometry. -/

noncomputable section
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology Asymptotics

namespace SixBirdsQGGR.EntropyVariation

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem encoded_trace_pair (V : CMatrix κ ι) (hV : IsEncoding V)
    (X Y : CMatrix ι ι) :
    Matrix.trace ((V*X*Vᴴ)*(V*Y*Vᴴ))=Matrix.trace (X*Y) := by
  calc
    _ = Matrix.trace (V*(X*Y)*Vᴴ) := by
      congr 1
      calc
        _ = V*X*(Vᴴ*V)*Y*Vᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV]; simp only [Matrix.mul_one,Matrix.mul_assoc]
    _ = _ := encoding_trace V hV (X*Y)

theorem relativeEntropy_isometry (V : CMatrix κ ι) (hV : IsEncoding V)
    (A B : CMatrix ι ι) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    relativeEntropy (V*A*Vᴴ) (V*B*Vᴴ)=relativeEntropy A B := by
  rw [relativeEntropy,relativeEntropy,
    supportedLog_isometry V hV A hA,supportedLog_isometry V hV B hB]
  rw [← Matrix.sub_mul,← Matrix.mul_sub, encoded_trace_pair V hV]

/-- The supported modular observable returns the same actual ambient trace pairing. -/
theorem encoded_modular_pair (V : CMatrix κ ι) (hV : IsEncoding V)
    (A H : CMatrix ι ι) (hA : A.IsHermitian) :
    Matrix.trace ((V*H*Vᴴ)*(-supportedLog (V*A*Vᴴ)))=
      Matrix.trace (H*(-supportedLog A)) := by
  rw [supportedLog_isometry V hV A hA,Matrix.mul_neg,Matrix.trace_neg,
    encoded_trace_pair V hV,Matrix.mul_neg,Matrix.trace_neg]

/-- Fixed-support first variation, with the ambient state allowed to have a kernel. -/
theorem supported_entropy_hasDerivAt (V : CMatrix κ ι) (hV : IsEncoding V)
    (ρ : ℝ → SelfAdjointMatrix ι) (H : SelfAdjointMatrix ι) (t : ℝ)
    (hρ : HasDerivAt ρ H t) (hpos : (ρ t : CMatrix ι ι).PosDef)
    (hnorm : ∀ᶠ s in 𝓝 t, Matrix.trace (ρ s : CMatrix ι ι)=1) :
    HasDerivAt (fun s => vonNeumannEntropy (V*(ρ s : CMatrix ι ι)*Vᴴ))
      (Matrix.trace ((V*(H : CMatrix ι ι)*Vᴴ)*
        (-supportedLog (V*(ρ t : CMatrix ι ι)*Vᴴ)))).re t := by
  rw [encoded_modular_pair V hV _ _ (selfAdjoint_isHermitian (ρ t))]
  have hd := normalized_entropy_hasDerivAt ρ H t hρ hpos hnorm
  apply hd.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun s =>
    vonNeumannEntropy_isometry V hV _ (selfAdjoint_isHermitian (ρ s)))

theorem supported_relativeEntropy_hasDerivAt_zero (V : CMatrix κ ι) (hV : IsEncoding V)
    (ρ : ℝ → SelfAdjointMatrix ι) (H : SelfAdjointMatrix ι) (t : ℝ)
    (hρ : HasDerivAt ρ H t) (hpos : (ρ t : CMatrix ι ι).PosDef)
    (hnorm : ∀ᶠ s in 𝓝 t, Matrix.trace (ρ s : CMatrix ι ι)=1) :
    HasDerivAt (fun s => relativeEntropy (V*(ρ s : CMatrix ι ι)*Vᴴ)
      (V*(ρ t : CMatrix ι ι)*Vᴴ)) 0 t := by
  have hd := relativeEntropy_hasDerivAt_zero ρ H t hρ hpos
    (normalized_tangent_real_trace ρ H t hρ hnorm)
  apply hd.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun s => relativeEntropy_isometry V hV _ _
    (selfAdjoint_isHermitian (ρ s)) (selfAdjoint_isHermitian (ρ t)))

theorem supported_relativeEntropy_remainder (V : CMatrix κ ι) (hV : IsEncoding V)
    (ρ : ℝ → SelfAdjointMatrix ι) (H : SelfAdjointMatrix ι) (t : ℝ)
    (hρ : HasDerivAt ρ H t) (hpos : (ρ t : CMatrix ι ι).PosDef)
    (hnorm : ∀ᶠ s in 𝓝 t, Matrix.trace (ρ s : CMatrix ι ι)=1) :
    (fun s => relativeEntropy (V*(ρ s : CMatrix ι ι)*Vᴴ)
      (V*(ρ t : CMatrix ι ι)*Vᴴ)) =o[𝓝 t] (fun s => s-t) := by
  have h := hasDerivAt_iff_isLittleO.mp
    (supported_relativeEntropy_hasDerivAt_zero V hV ρ H t hρ hpos hnorm)
  simpa [relativeEntropy_self] using h

end SixBirdsQGGR.EntropyVariation
