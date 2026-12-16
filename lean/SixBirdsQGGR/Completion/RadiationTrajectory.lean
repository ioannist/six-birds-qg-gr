import SixBirdsQGGR.Completion.RadiationRescaling

/-! Pointwise derivatives of the velocity path from conserved spatial momenta. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal
namespace Paths

def vAt (V : P4) (t : ℝ) : E4 := fun μ => val (V μ) t

theorem flow_deriv (x : E4) (V : P4) (t : ℝ) (μ : Fin 4) :
    HasDerivAt (fun s => flow x V s μ) (vAt V t μ) t :=
  (prim_hasDeriv _ _).const_add _

def accel (q : Data) (x : E4) (V : P4) (t : ℝ) : E4 := fun μ =>
  if μ = 0 then -(speed q * val (squares V) t)
  else -(vAt V t 0 * vAt V t μ) / flow x V t 0

variable {q : Data} {x u : E4} {t : ℝ}

theorem Short.in_domain (hu : Short q x u) (ht : t ∈ I) :
    flow x (velocity q x u) t ∈ domain := by
  have h := (integrate_le (velocity q x u 0) (cut t)).trans_lt
    ((norm_le_pi_norm _ 0).trans_lt hu.small)
  rw [integrate_eq, cut_val ht, Real.norm_eq_abs] at h
  change 0 < x 0 + prim (velocity q x u 0) t
  linarith [(abs_lt.mp h).1]

theorem Short.time (hu : Short q x u) (ht : t ∈ I) :
    vAt (velocity q x u) t 0 =
      u 0 - speed q * prim (squares (velocity q x u)) t := by
  have h := congrArg (fun V : P4 => V 0 (cut t)) hu.solves
  change vAt (velocity q x u) t 0 +
    speed q * integrate (squares (velocity q x u)) (cut t) = u 0 at h
  rw [integrate_eq, cut_val ht] at h
  exact eq_sub_of_add_eq h

theorem Short.space (hu : Short q x u) (ht : t ∈ I) {μ : Fin 4} (hμ : μ ≠ 0) :
    vAt (velocity q x u) t μ = x 0 * u μ / flow x (velocity q x u) t 0 := by
  have h := congrArg (fun V : P4 => V μ (cut t)) hu.solves
  simp only [motion, if_neg hμ, constant_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul, integrate_eq, cut_val ht] at h
  have h0 := (norm_nonneg _).trans_lt hu.small
  have ht0 : 0 < flow x (velocity q x u) t 0 := hu.in_domain ht
  apply (eq_div_iff ht0.ne').2
  change vAt (velocity q x u) t μ +
    (x 0)⁻¹ * (prim (velocity q x u 0) t * vAt (velocity q x u) t μ) = u μ at h
  field_simp [h0.ne'] at h
  unfold flow
  linear_combination h

theorem Short.initial (hu : Short q x u) : vAt (velocity q x u) 0 = u := by
  have ht : (0 : ℝ) ∈ I := zero.property
  have h0 := (norm_nonneg _).trans_lt hu.small
  funext μ
  by_cases h : μ = 0
  · rw [h, hu.time ht, prim_zero, mul_zero, sub_zero]
  · rw [hu.space ht h, flow, prim_zero, add_zero]
    field_simp [h0.ne']

theorem Short.velocity_deriv (hu : Short q x u) (ht : |t| < 1) (μ : Fin 4) :
    HasDerivAt (fun s => vAt (velocity q x u) s μ) (accel q x (velocity q x u) t μ) t := by
  have hm : t ∈ I := _root_.abs_le.mp ht.le
  have hne : ∀ᶠ s in 𝓝 t, s ∈ I := Icc_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2
  by_cases h : μ = 0
  · subst μ
    have d := ((prim_hasDeriv (squares (velocity q x u)) t).const_mul
      (speed q)).const_sub (u 0)
    apply d.congr_of_eventuallyEq
    exact hne.mono fun s hs => hu.time hs
  · let V := velocity q x u
    have hp : 0 < flow x V t 0 := hu.in_domain hm
    have d := (hasDerivAt_const t (x 0 * u μ)).div (flow_deriv x V t 0) hp.ne'
    have hder : accel q x V t μ =
        (0 * flow x V t 0 - x 0 * u μ * vAt V t 0) / (flow x V t 0) ^ 2 := by
      simp only [accel, if_neg h]
      rw [show vAt V t μ = x 0 * u μ / flow x V t 0 from hu.space hm h]
      field_simp [hp.ne']
      ring
    rw [show accel q x (velocity q x u) t μ = _ from hder]
    apply d.congr_of_eventuallyEq
    exact hne.mono fun s hs => hu.space hs h

theorem Short.ode (hu : Short q x u) (ht : t ∈ I) (μ : Fin 4) :
    accel q x (velocity q x u) t μ +
      ∑ α : Fin 4, ∑ β : Fin 4,
        christoffel (metric q) (inverse q) μ α β (flow x (velocity q x u) t) *
          vAt (velocity q x u) t α * vAt (velocity q x u) t β = 0 := by
  have hd := hu.in_domain ht
  have hp : 0 < flow x (velocity q x u) t 0 := hd
  simp_rw [connection q _ hd]
  fin_cases μ <;>
    simp [accel, Fin.sum_univ_four, val, vAt, squares] <;> field_simp [hp.ne'] <;> ring

end Paths


end SixBirdsQGGR.Continuum.Radiation
end
