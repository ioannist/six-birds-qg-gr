import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Ordinary-norm return from the comparison at the original common fall. -/

set_option autoImplicit false

namespace SixBirdsQGGR.Integration.ParkedReflectionReturn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem defect_le (R : E →ₗᵢ[ℂ] E) (u v : E) :
    ‖u - R u‖ ≤ 2 * ‖u - v‖ + ‖v - R v‖ := by
  calc
    ‖u - R u‖ = ‖(u - v) + (v - R v) + (R v - R u)‖ := by
      congr 1
      abel
    _ ≤ ‖(u - v) + (v - R v)‖ + ‖R v - R u‖ := norm_add_le _ _
    _ ≤ ‖u - v‖ + ‖v - R v‖ + ‖R v - R u‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by
      rw [← map_sub, R.norm_map, norm_sub_rev v u]
      ring

/-- The smaller error bound at the common fall on the standard comparison. -/
theorem common_fall (R : E →ₗᵢ[ℂ] E) (u v : E)
    (hRadius : ‖u - v‖ < 134 / 10000)
    (hParity : ‖v - R v‖ < 845 / 100000) :
    ‖u - R u‖ < 353 / 10000 := by
  linarith [defect_le R u v]

/-- The comparison with the smaller neutral bank at the same physical cut. -/
theorem common_fall_narrow_bank (R : E →ₗᵢ[ℂ] E) (u v : E)
    (hRadius : ‖u - v‖ < 216 / 10000)
    (hParity : ‖v - R v‖ < 845 / 100000) :
    ‖u - R u‖ < 517 / 10000 := by
  linarith [defect_le R u v]

end SixBirdsQGGR.Integration.ParkedReflectionReturn

#print axioms SixBirdsQGGR.Integration.ParkedReflectionReturn.common_fall
#print axioms SixBirdsQGGR.Integration.ParkedReflectionReturn.common_fall_narrow_bank
