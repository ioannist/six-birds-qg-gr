import SixBirdsQGGR.Foundation.Quantum

/-! Pulling the two-sector native comparison through a tensor sign on the
fixed-matter input, and the resulting readout of the two output masses. -/

namespace SixBirdsQGGR.Mediation.MixedComparison

noncomputable section
open scoped Matrix Kronecker

variable {A M : Type*} [Fintype A] [Fintype M]

/-- Order-sector pinching, written as the average of the two sign actions. -/
def signPinch {V : Type*} [Fintype V] (J X : CMatrix V V) : CMatrix V V :=
  (1 / 2 : ℂ) • (X + J * X * J)

/-- The same source-side comparison applies to arbitrary, including mixed,
fixed matter commuting with its comparison sign. -/
theorem tensor_pinching (K ω : CMatrix A A) (F ρ : CMatrix M M)
    (hMatter : K * ω * K = ω) :
    signPinch (K ⊗ₖ F) (ω ⊗ₖ ρ) = ω ⊗ₖ signPinch F ρ := by
  rw [signPinch, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hMatter,
    ← Matrix.kronecker_add, ← Matrix.kronecker_smul]
  rfl

/-- Comparing the two original output populations consumes just the scalar
matter sign bias times the input mediator sign readout. -/
theorem output_order_contrast (K ω : CMatrix A A) (F ρ : CMatrix M M) :
    Matrix.trace ((K ⊗ₖ F) * (ω ⊗ₖ ρ)) =
      Matrix.trace (K * ω) * Matrix.trace (F * ρ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- Every output effect commuting with the physical comparison is insensitive
to changing the sign of the input cross-sector terms. -/
theorem sign_invariant_trace {V : Type*} [Fintype V] [DecidableEq V]
    (J O X : CMatrix V V) (hJ : J * J = 1) (hO : Commute J O) :
    Matrix.trace (O * (J * X * J)) = Matrix.trace (O * X) := by
  rw [← Matrix.mul_assoc O (J * X) J, Matrix.trace_mul_comm _ J,
    ← Matrix.mul_assoc J O (J * X), ← Matrix.mul_assoc (J * O) J X,
    hO.eq, Matrix.mul_assoc O J J, hJ, Matrix.mul_one]

end

end SixBirdsQGGR.Mediation.MixedComparison
