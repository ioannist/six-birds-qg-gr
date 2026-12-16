import SixBirdsQGGR.Completion.RadiationAction

/-! From the action clock to the Lorentzian metric in proper time. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal

def domain : Set E4 := {x | 0 < x 0}

theorem domain_open : IsOpen domain :=
  isOpen_lt continuous_const (continuous_apply 0)

theorem domain_connected : IsPreconnected domain := by
  suffices h : Convex ℝ domain from h.isPreconnected
  intro x hx y hy a b ha hb hab
  change 0 < x 0 at hx
  change 0 < y 0 at hy
  change 0 < a * x 0 + b * y 0
  rcases ha.eq_or_lt with h|h
  · rw [← h] at hab ⊢
    simpa [show b = 1 by linarith] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)

variable (q : Data)

def scale (t : ℝ) : ℝ := Real.sqrt (2 * speed q * t)
def rate (t : ℝ) : ℝ := speed q / scale q t
def acceleration (t : ℝ) : ℝ := -(speed q ^ 2) / scale q t ^ 3

theorem scale_pos {t : ℝ} (ht : 0 < t) : 0 < scale q t := by
  have := speed_pos q
  unfold scale
  positivity

theorem scale_sq {t : ℝ} (ht : 0 < t) : scale q t ^ 2 = 2 * speed q * t :=
  Real.sq_sqrt (mul_pos (mul_pos (by norm_num) (speed_pos q)) ht).le

theorem scale_clock {t : ℝ} (ht : 0 < t) : properTime q (scale q t) = t := by
  rw [properTime, scale_sq q ht, speed]
  field_simp [(lapse_pos q).ne']

theorem scale_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (scale q) (rate q t) t := by
  have hd : HasDerivAt (fun y : ℝ => 2 * speed q * y) (2 * speed q) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * speed q)
  have hp := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (speed_pos q)) ht
  have h := hasDerivAt_comp_sqrt hd hp
  convert h using 1
  unfold rate scale
  ring

theorem rate_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (rate q) (acceleration q t) t := by
  have ha := (scale_pos q ht).ne'
  have hd := ((hasDerivAt_const t (speed q)).div (scale_deriv q ht) ha)
  convert hd using 1
  unfold acceleration rate
  field_simp
  ring

theorem scale_germ {t : ℝ} (ht : 0 < t) :
    ∀ᶠ u in 𝓝 t, scale q u ≠ 0 ∧ HasDerivAt (scale q) (rate q u) u := by
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact ⟨(scale_pos q hu).ne', scale_deriv q hu⟩

def metric : E4 → Mat4 := flrwMetric (scale q)
def inverse : E4 → Mat4 := flrwInv (scale q)

def tet (x : E4) (hx : x ∈ domain) : LorentzTetradAt (metric q) x :=
  flrwTetrad (scale q) x (scale_pos q hx).ne'

theorem metric_smooth (x : E4) (hx : x ∈ domain) (μ ν : Fin 4) :
    ContDiffAt ℝ 3 (fun y => metric q y μ ν) x := by
  by_cases h : μ = ν
  · subst ν
    by_cases hz : μ = 0
    · simp only [metric, flrwMetric, hz, Matrix.diagonal_apply_eq, ↓reduceIte]
      exact contDiffAt_const
    simp only [metric, flrwMetric, Matrix.diagonal_apply_eq, if_neg hz]
    have hc : ContDiffAt ℝ 3 (fun y : E4 => 2 * speed q * y 0) x := by fun_prop
    apply hc.congr_of_eventuallyEq
    filter_upwards [domain_open.mem_nhds hx] with y hy
    exact scale_sq q hy
  · simp only [metric, flrwMetric, Matrix.diagonal_apply, if_neg h]
    exact contDiffAt_const

theorem connection (x : E4) (hx : x ∈ domain) (μ α β : Fin 4) :
    christoffel (metric q) (inverse q) μ α β x =
      if μ = 0 ∧ α = β ∧ α ≠ 0 then speed q
      else if (α = 0 ∧ μ = β ∧ μ ≠ 0) ∨ (β = 0 ∧ μ = α ∧ μ ≠ 0)
        then 1 / (2 * x 0)
      else 0 := by
  have ha := (scale_pos q hx).ne'
  have hb : scale q (x 0) * rate q (x 0) = speed q := by
    rw [rate]
    field_simp
  have hc : rate q (x 0) / scale q (x 0) = 1 / (2 * x 0) := by
    rw [rate, div_div, ← sq, scale_sq q hx]
    field_simp [(speed_pos q).ne']
  unfold metric inverse
  rw [flrw_christoffel _ _ x ha (scale_deriv q hx), hb, hc]


end SixBirdsQGGR.Continuum.Radiation
end
