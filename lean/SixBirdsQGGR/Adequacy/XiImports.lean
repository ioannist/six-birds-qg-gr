import SixBirdsQGGR.Foundation.HilbertSchmidt
import SixBirdsNeedles.XiCore.Extension

noncomputable section
open scoped InnerProductSpace
namespace SixBirdsQGGR.Adequacy
open SixBirdsNeedles.XiCore

variable {ι X G H : Type*} [Fintype ι] [DecidableEq X]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The native probe is the specified pinching of traceless Hermitian perturbations. -/
abbrev native (labels : ι → X) : HS.TracelessSpace ι →L[ℝ] HS.TracelessSpace ι :=
  HS.pinchTracelessContinuous labels

/-- The Schur residual uses XiCore's constructed Moore–Penrose inverse in real HS geometry. -/
def residual (labels : ι → X) (D : HS.TracelessSpace ι →L[ℝ] G) : G →L[ℝ] G :=
  xi D (native labels)

theorem residual_projection_identity (labels : ι → X) (D : HS.TracelessSpace ι →L[ℝ] G) :
    residual labels D = gram (residualMap D (native labels)) :=
  projection_identity D (native labels)

theorem residual_nonnegative (labels : ι → X) (D : HS.TracelessSpace ι →L[ℝ] G) :
    Loewner 0 (residual labels D) := xi_nonneg D (native labels)

theorem residual_zero_iff_kernel (labels : ι → X) (D : HS.TracelessSpace ι →L[ℝ] G) :
    residual labels D = 0 ↔ (native labels).ker ≤ D.ker := by
  have h := exact_adequacy D (native labels)
  exact h.1.trans (h.2.1.trans h.2.2)

/-- Nonzero residual means a hidden target direction; it need not be positive definite. -/
theorem residual_nonzero_iff_kernel (labels : ι → X) (D : HS.TracelessSpace ι →L[ℝ] G) :
    residual labels D ≠ 0 ↔ ¬(native labels).ker ≤ D.ker :=
  not_congr (residual_zero_iff_kernel labels D)

theorem native_exact_adequacy (labels : ι → X) (D : HS.TracelessSpace ι →L[ℝ] G) :
    residual labels D = 0 ↔
      ∃ A : HS.TracelessSpace ι →L[ℝ] G, D = A ∘L native labels := by
  have h := exact_adequacy D (native labels)
  exact h.1.trans h.2.1

set_option maxRecDepth 4096 in
/-- The extension remains valid when its conditional block is singular. -/
theorem native_chain_rule (labels : ι → X) (D : HS.TracelessSpace ι →L[ℝ] G)
    (M : HS.TracelessSpace ι →L[ℝ] H) :
    xi D (joint (𝕜 := ℝ) (E := HS.TracelessSpace ι) (F := HS.TracelessSpace ι)
      (H := H) (native labels) M) = residual labels D -
      conditionalCross D M (native labels) ∘L pinv (residual labels M) ∘L
        (conditionalCross D M (native labels)).adjoint :=
  chain_rule D (native labels) M

set_option maxRecDepth 4096 in
theorem native_extension_monotone (labels : ι → X) (D : HS.TracelessSpace ι →L[ℝ] G)
    (M : HS.TracelessSpace ι →L[ℝ] H) :
    Loewner (xi D (joint (𝕜 := ℝ) (E := HS.TracelessSpace ι) (F := HS.TracelessSpace ι)
      (H := H) (native labels) M)) (residual labels D) :=
  extension_monotone D (native labels) M

end SixBirdsQGGR.Adequacy
