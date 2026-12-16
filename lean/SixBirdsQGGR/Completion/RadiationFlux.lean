import SixBirdsQGGR.Completion.RadiationMetric

/-! Six counterpropagating massless populations. Calculate the moments on all observers. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal

variable (q : Data)

/-- Null covectors with unit energy on the comoving observer. -/
def ray (x : E4) (i : Fin 3) (side : Bool) : E4 := fun μ =>
  if μ = 0 then 1 else if μ = i.succ then
    (if side then scale q (x 0) else -scale q (x 0)) else 0

def contraction (x v : E4) (i : Fin 3) (side : Bool) : ℝ :=
  ∑ μ, ray q x i side μ * v μ

def occupation (t : ℝ) : ℝ := q.n / (6 * scale q t ^ 3)
def redshift (t : ℝ) : ℝ := q.E / scale q t
def density (t : ℝ) : ℝ := energy q / scale q t ^ 4
def spatialStress (t : ℝ) : ℝ := energy q / (3 * scale q t ^ 2)

/-- Direct kinetic definition, without metric derivatives. -/
def stress (x : E4) : Mat4 := Matrix.of fun μ ν =>
  ∑ i : Fin 3, ∑ side : Bool,
    (occupation q (x 0) * ray q x i side μ) * (redshift q (x 0) * ray q x i side ν)

theorem ray_null (x : E4) (hx : x ∈ domain) (i : Fin 3) (s : Bool) :
    pair (inverse q x) (ray q x i s) (ray q x i s) = 0 := by
  have ha := (scale_pos q hx).ne'
  fin_cases i <;> cases s <;>
    simp [pair, Fin.sum_univ_four, inverse, flrwInv, ray,
      Matrix.diagonal_apply, Fin.succ] <;> field_simp [ha] <;> ring

theorem contraction_eq (x v : E4) (i : Fin 3) (s : Bool) :
    contraction q x v i s =
      v 0 + (if s then scale q (x 0) else -scale q (x 0)) * v i.succ := by
  fin_cases i <;> simp [contraction, ray, Fin.sum_univ_four, Fin.succ]

theorem contraction_pos (x : E4) (hx : x ∈ domain) (v : E4)
    (hv : CurvedFutureUnit (tet q x hx) v) (i : Fin 3) (s : Bool) :
    0 < contraction q x v i s := by
  have h := hv.2
  have h0 : 0 < v 0 := hv.1
  simp [tet, flrwTetrad] at h
  have hk : (scale q (x 0) * v i.succ) ^ 2 < v 0 ^ 2 := by
    have hl : i.succ = 1 ∨ i.succ = 2 ∨ i.succ = 3 := by fin_cases i <;> decide
    rcases hl with h1|h1|h1 <;> rw [h1] <;>
      nlinarith [sq_nonneg (scale q (x 0) * v 1), sq_nonneg (scale q (x 0) * v 2),
        sq_nonneg (scale q (x 0) * v 3)]
  have he := abs_lt.mp (abs_lt_of_sq_lt_sq hk h0.le)
  rw [contraction_eq]
  cases s <;> simp <;> linarith

theorem stress_eq (x : E4) :
    stress q x = Matrix.diagonal (fun μ : Fin 4 =>
      if μ = 0 then density q (x 0) else spatialStress q (x 0)) := by
  ext μ ν
  by_cases ha : scale q (x 0) = 0
  · simp [stress, occupation, redshift, density, spatialStress, ha,
      Matrix.diagonal_apply]
  fin_cases μ <;> fin_cases ν <;>
    norm_num [stress, occupation, redshift, density, spatialStress, energy, ray,
      Matrix.diagonal_apply, Fin.sum_univ_three, Fintype.sum_bool, Fin.succ] <;>
    field_simp [ha] <;> ring

theorem stress_symm (x : E4) (μ ν : Fin 4) :
    stress q x μ ν = stress q x ν μ := by
  rw [stress_eq]
  by_cases h : μ = ν
  · rw [h]
  simp [h, Ne.symm h]

theorem stress_pair (x v : E4) :
    pair (stress q x) v v =
      density q (x 0) * v 0 ^ 2 +
      spatialStress q (x 0) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
  rw [stress_eq]
  simp [pair, Matrix.diagonal_apply, Fin.sum_univ_four]
  ring

theorem energy_positive (x : E4) (hx : x ∈ domain) (v : E4)
    (hv : CurvedFutureUnit (tet q x hx) v) : 0 < pair (stress q x) v v := by
  rw [stress_pair]
  have h0 : 0 < v 0 := hv.1
  have he := energy_pos q
  have ha := scale_pos q hx
  unfold density spatialStress
  positivity

theorem beam_identity (x v : E4) :
    (∑ i : Fin 3, ∑ s : Bool,
      (redshift q (x 0) * contraction q x v i s) *
      (occupation q (x 0) * contraction q x v i s)) = pair (stress q x) v v := by
  rw [stress_pair]
  by_cases ha : scale q (x 0) = 0
  · simp [occupation, redshift, density, spatialStress, ha]
  simp [Fin.sum_univ_three, contraction_eq, Fin.succ,
    redshift, occupation, density, spatialStress, energy]
  field_simp [ha]
  ring


end SixBirdsQGGR.Continuum.Radiation
end
