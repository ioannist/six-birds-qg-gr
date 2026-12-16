import SixBirdsQGGR.Completion.RadiationInverse

/-! Signed speed changes preserve the velocity solution in the same inverse neighborhood. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal
namespace Paths

def rescale (a : ℝ) (V : P4) : P4 := fun μ => dilate a (V μ)

theorem rescale_le {a : ℝ} (ha : |a| ≤ 1) (V : P4) : ‖rescale a V‖ ≤ ‖V‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  exact fun μ => (dilate_le ha _).trans (norm_le_pi_norm V μ)

theorem squares_rescale (a : ℝ) (V : P4) :
    squares (rescale a V) = a • dilate a (squares V) := by
  ext s
  simp [squares, rescale, dilate, val]
  ring

theorem motion_rescale (q : Data) (x : E4) {a : ℝ} (ha : |a| ≤ 1) (V : P4) :
    motion q x (rescale a V) = rescale a (motion q x V) := by
  funext μ
  change motion q x (rescale a V) μ = dilate a (motion q x V μ)
  by_cases h : μ = 0
  · simp only [motion, if_pos h, squares_rescale, map_smul]
    ext s
    change a * V 0 (cut (a * s)) + speed q * (a * integrate (dilate a (squares V)) s) =
      a * (V 0 (cut (a * s)) + speed q * integrate (squares V) (cut (a * s)))
    rw [integrate_dilate ha]
    ring
  · simp only [motion, if_neg h]
    ext s
    change a * V μ (cut (a * s)) +
      (x 0)⁻¹ * (integrate (dilate a (V 0)) s * (a * V μ (cut (a * s)))) =
      a * (V μ (cut (a * s)) +
        (x 0)⁻¹ * (integrate (V 0) (cut (a * s)) * V μ (cut (a * s))))
    rw [integrate_dilate ha]
    ring

variable {q : Data} {x u : E4}

theorem Short.rescale_eq (hu : Short q x u) {a : ℝ} (ha : |a| ≤ 1) :
    velocity q x (a • u) = rescale a (velocity q x u) := by
  apply hu.unique _ _ (rescale_le ha _)
  rw [motion_rescale q x ha, hu.solves]
  rfl

def flow (x : E4) (V : P4) (t : ℝ) : E4 := fun μ => x μ + prim (V μ) t

def endpoint (q : Data) (x u : E4) : E4 := flow x (velocity q x u) 1

theorem Short.endpoint_eq (hu : Short q x u) {a : ℝ} (ha : |a| ≤ 1) :
    endpoint q x (a • u) = flow x (velocity q x u) a := by
  rw [endpoint, hu.rescale_eq ha]
  funext μ
  have h := prim_dilate a (velocity q x u μ) one
  change prim _ 1 = prim _ (a * 1) at h
  rw [mul_one] at h
  exact congrArg (x μ + ·) h

theorem endpoint_zero (q : Data) (x : E4) : endpoint q x 0 = x := by
  funext μ
  simp [endpoint, flow, velocity_zero, prim, val]

theorem endpoint_smooth (q : Data) (x : E4) (μ : Fin 4) :
    ContDiffAt ℝ 3 (fun u => endpoint q x u μ) 0 := by
  let eval : P →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ one
  let L := eval.comp (integrate.comp (component μ))
  exact contDiffAt_const.add (L.contDiff.contDiffAt.comp 0 (velocity_smooth q x))

end Paths


end SixBirdsQGGR.Continuum.Radiation
end
