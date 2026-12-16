import SixBirdsQGGR.Completion.RadiationCurvature
import SixBirdsQGGR.Completion.PathIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Polynomial velocity equations for the expanding radiation chart. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal
namespace Paths

def component (μ : Fin 4) : P4 →L[ℝ] P := ContinuousLinearMap.proj μ

/-- Twice-integrated space coordinates are avoided by conserving spatial momentum. -/
def squares (V : P4) : P := V 1 * V 1 + V 2 * V 2 + V 3 * V 3

def motion (q : Data) (x : E4) (V : P4) : P4 := fun μ =>
  if μ = 0 then V 0 + speed q • integrate (squares V)
  else V μ + (x 0)⁻¹ • (integrate (V 0) * V μ)

def constant : E4 →L[ℝ] P4 :=
  ContinuousLinearMap.pi fun μ =>
    (ContinuousLinearMap.const ℝ I).comp (ContinuousLinearMap.proj μ)

theorem constant_apply (u : E4) (μ : Fin 4) (s : I) : constant u μ s = u μ := rfl

theorem motion_zero (q : Data) (x : E4) : motion q x 0 = 0 := by
  ext μ
  simp [motion, squares]

theorem motion_smooth (q : Data) (x : E4) : ContDiffAt ℝ 3 (motion q x) 0 := by
  apply contDiffAt_pi.mpr
  intro μ
  by_cases h : μ = 0
  · simp only [motion, if_pos h, squares]
    fun_prop
  · simp only [motion, if_neg h]
    fun_prop

theorem comp_deriv (i : Fin 4) :
    HasFDerivAt (fun V : P4 => V i) (component i) 0 :=
  (component i).hasFDerivAt

theorem sq_deriv (i : Fin 4) :
    HasFDerivAt (fun V : P4 => V i * V i) (0 : P4 →L[ℝ] P) 0 := by
  simpa using (comp_deriv i).mul (comp_deriv i)

theorem squares_deriv : HasFDerivAt squares (0 : P4 →L[ℝ] P) 0 := by
  simpa using ((sq_deriv 1).add (sq_deriv 2)).add (sq_deriv 3)

theorem motion_deriv (q : Data) (x : E4) :
    HasFDerivAt (motion q x) (ContinuousLinearEquiv.refl ℝ P4 : P4 →L[ℝ] P4) 0 := by
  apply hasFDerivAt_pi'.mpr
  intro μ
  change HasFDerivAt _ (component μ) 0
  by_cases h : μ = 0
  · subst μ
    have d := (integrate.hasFDerivAt.comp (0 : P4) squares_deriv).const_smul (speed q)
    simpa [motion, Function.comp_def] using (comp_deriv 0).add d
  · have d := ((integrate.hasFDerivAt.comp (0 : P4) (comp_deriv 0)).mul
      (comp_deriv μ)).const_smul (x 0)⁻¹
    simpa [motion, h, Function.comp_def] using (comp_deriv μ).add d

end Paths


end SixBirdsQGGR.Continuum.Radiation
end
