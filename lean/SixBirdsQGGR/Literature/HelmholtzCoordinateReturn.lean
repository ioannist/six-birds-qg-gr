import Lean.Util.CollectAxioms
import SixBirdsQGGR.Literature.CompleteStationaryExchange
noncomputable section

set_option maxHeartbeats 200000
set_option maxRecDepth 1000
set_option autoImplicit false

open Set MeasureTheory Real
open scoped Topology

namespace SixBirdsQGGR.Literature.HelmholtzCoordinateReturn.HeatLaplace

/-! A scalar heat/Laplace identity earned from the full Gaussian integral.
No Fourier or Helmholtz identity is an input. All integrals use Lebesgue volume.
This source packet is awaiting ROOT's compiler; it carries no checked claim. -/

def shift (A B s : ℝ) : ℝ := A * s - B / s

def shiftedGaussian (A B s : ℝ) : ℝ := exp (-(shift A B s) ^ 2)

def reciprocalGaussian (A B s : ℝ) : ℝ := shiftedGaussian A B s / s ^ 2

lemma shift_hasDerivAt (A B s : ℝ) (hs : s ≠ 0) :
    HasDerivAt (shift A B) (A + B / s ^ 2) s := by
  convert ((hasDerivAt_id s).const_mul A).sub
    ((hasDerivAt_const s B).div (hasDerivAt_id s) hs) using 1 <;>
    simp [shift] <;> ring

lemma shift_strictMonoOn (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    StrictMonoOn (shift A B) (Ioi 0) := by
  intro s hs t ht hst
  have h₁ := mul_lt_mul_of_pos_left hst hA
  have h₂ := div_lt_div_of_pos_left hB hs hst
  dsimp [shift]
  linarith

lemma shift_image (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    shift A B '' Ioi 0 = univ := by
  apply eq_univ_of_forall
  intro y
  let D : ℝ := sqrt (y ^ 2 + 4 * A * B)
  have hrad : 0 ≤ y ^ 2 + 4 * A * B := by positivity
  have hDsq : D ^ 2 = y ^ 2 + 4 * A * B := sq_sqrt hrad
  have hD : |y| < D := (sq_lt_sq₀ (abs_nonneg y) (sqrt_nonneg _)).mp (by
    rw [sq_abs, sq_sqrt hrad]
    nlinarith [mul_pos hA hB])
  have hyD : 0 < y + D := by linarith [neg_abs_le y]
  refine ⟨(y + D) / (2 * A), div_pos hyD (by positivity), ?_⟩
  dsimp [shift]
  field_simp [hA.ne', ne_of_gt hyD]
  nlinarith [hDsq]

lemma shiftedGaussian_integrable (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    IntegrableOn (shiftedGaussian A B) (Ioi 0) := by
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (shift A B) (A + B / s ^ 2) (Ioi 0) s :=
    fun s hs => (shift_hasDerivAt A B s (ne_of_gt hs)).hasDerivWithinAt
  have hchange := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hderiv (shift_strictMonoOn A B hA hB).injOn
    (fun y : ℝ => exp (-y ^ 2))
  rw [shift_image A B hA hB, integrableOn_univ] at hchange
  have hweight : IntegrableOn
      (fun s : ℝ => (A + B / s ^ 2) * shiftedGaussian A B s) (Ioi 0) := by
    have hg : Integrable (fun y : ℝ => exp (-y ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    refine (hchange.mp hg).congr_fun (fun s hs => ?_) measurableSet_Ioi
    rw [abs_of_pos (by positivity : 0 < A + B / s ^ 2), smul_eq_mul]
    rfl
  apply (hweight.const_mul A⁻¹).mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro s hs
    exact (((shift_hasDerivAt A B s (ne_of_gt hs)).continuousAt.pow 2).neg.rexp).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hpos : 0 < shiftedGaussian A B s := exp_pos _
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    have hinv : A⁻¹ * A = 1 := inv_mul_cancel₀ hA.ne'
    calc
      shiftedGaussian A B s = 1 * shiftedGaussian A B s := (one_mul _).symm
      _ ≤ (A⁻¹ * (A + B / s ^ 2)) * shiftedGaussian A B s := by
        apply mul_le_mul_of_nonneg_right _ hpos.le
        calc
          1 = A⁻¹ * A := hinv.symm
          _ ≤ A⁻¹ * (A + B / s ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
      _ = A⁻¹ * ((A + B / s ^ 2) * shiftedGaussian A B s) := by ring

lemma inversion_hasDerivAt (k s : ℝ) (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ => k / t) (-k / s ^ 2) s := by
  convert (hasDerivAt_const s k).div (hasDerivAt_id s) hs using 1 <;> simp

lemma inversion_image (k : ℝ) (hk : 0 < k) :
    (fun s : ℝ => k / s) '' Ioi 0 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact div_pos hk hs
  · intro hy
    refine ⟨k / y, div_pos hk hy, ?_⟩
    field_simp [hk.ne', ne_of_gt (show 0 < y from hy)]

lemma inversion_injOn (k : ℝ) (hk : 0 < k) :
    InjOn (fun s : ℝ => k / s) (Ioi 0) := by
  intro s hs t ht hst
  have : k / (k / s) = k / (k / t) := congrArg (fun y : ℝ => k / y) hst
  have hinv : ∀ x : ℝ, x ≠ 0 → k / (k / x) = x := by
    intro x hx
    field_simp [hk.ne', hx]
  simpa only [hinv s (ne_of_gt hs), hinv t (ne_of_gt ht)] using this

lemma shiftedGaussian_inversion (A B s : ℝ) (hA : A ≠ 0)
    (hB : B ≠ 0) (hs : s ≠ 0) :
    shiftedGaussian A B ((B / A) / s) = shiftedGaussian A B s := by
  have he : shift A B ((B / A) / s) = -(shift A B s) := by
    dsimp [shift]
    field_simp [hA, hB, hs]
    ring
  simp [shiftedGaussian, he]

lemma reciprocalGaussian_integrable (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    IntegrableOn (reciprocalGaussian A B) (Ioi 0) := by
  let k : ℝ := B / A
  have hk : 0 < k := div_pos hB hA
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ => k / t) (-k / s ^ 2) (Ioi 0) s :=
    fun s hs => (inversion_hasDerivAt k s (ne_of_gt hs)).hasDerivWithinAt
  have hchange := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hderiv (inversion_injOn k hk) (shiftedGaussian A B)
  rw [inversion_image k hk] at hchange
  have hkg : IntegrableOn (fun s : ℝ => k * reciprocalGaussian A B s) (Ioi 0) := by
    refine (hchange.mp (shiftedGaussian_integrable A B hA hB)).congr_fun
      (fun s hs => ?_) measurableSet_Ioi
    rw [abs_of_nonpos (by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sq_nonneg s) : -k / s ^ 2 ≤ 0), smul_eq_mul]
    rw [show k = B / A from rfl,
      shiftedGaussian_inversion A B s hA.ne' hB.ne' (ne_of_gt hs)]
    dsimp [reciprocalGaussian, k]
    ring
  refine (hkg.const_mul k⁻¹).congr (Filter.Eventually.of_forall fun s => ?_)
  simp only [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]

lemma integral_shiftedGaussian_inversion (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (∫ s in Ioi 0, shiftedGaussian A B s) =
      (B / A) * ∫ s in Ioi 0, reciprocalGaussian A B s := by
  let k : ℝ := B / A
  have hk : 0 < k := div_pos hB hA
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ => k / t) (-k / s ^ 2) (Ioi 0) s :=
    fun s hs => (inversion_hasDerivAt k s (ne_of_gt hs)).hasDerivWithinAt
  have hchange := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv (inversion_injOn k hk) (shiftedGaussian A B)
  rw [inversion_image k hk] at hchange
  rw [hchange, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  rw [abs_of_nonpos (by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sq_nonneg s) : -k / s ^ 2 ≤ 0), smul_eq_mul]
  rw [show k = B / A from rfl,
    shiftedGaussian_inversion A B s hA.ne' hB.ne' (ne_of_gt hs)]
  dsimp [reciprocalGaussian]
  ring

theorem integral_reciprocalGaussian (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (∫ s in Ioi 0, reciprocalGaussian A B s) = sqrt Real.pi / (2 * B) := by
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (shift A B) (A + B / s ^ 2) (Ioi 0) s :=
    fun s hs => (shift_hasDerivAt A B s (ne_of_gt hs)).hasDerivWithinAt
  have hchange := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv (shift_strictMonoOn A B hA hB).injOn
    (fun y : ℝ => exp (-y ^ 2))
  rw [shift_image A B hA hB, setIntegral_univ] at hchange
  have hg : (∫ y : ℝ, exp (-y ^ 2)) = sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  rw [hg] at hchange
  have hsplit : sqrt Real.pi =
      A * (∫ s in Ioi 0, shiftedGaussian A B s) +
      B * (∫ s in Ioi 0, reciprocalGaussian A B s) := by
    rw [hchange, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((shiftedGaussian_integrable A B hA hB).const_mul A)
        ((reciprocalGaussian_integrable A B hA hB).const_mul B)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    rw [abs_of_pos (by positivity : 0 < A + B / s ^ 2), smul_eq_mul]
    dsimp [shiftedGaussian, reciprocalGaussian]
    ring
  rw [integral_shiftedGaussian_inversion A B hA hB] at hsplit
  have hcancel : A * (B / A) = B := by field_simp [hA.ne']
  rw [← mul_assoc, hcancel] at hsplit
  apply (eq_div_iff (by positivity : 2 * B ≠ 0)).mpr
  linarith

/-- The literal three-dimensional heat density, using a square-root spelling. -/
def heatDensity (r z t : ℝ) : ℝ :=
  exp (-z * t - r ^ 2 / (4 * t)) / (4 * Real.pi * t * sqrt (4 * Real.pi * t))

lemma heatDensity_square_adapter (r z s : ℝ) (hr : 0 < r) (hz : 0 < z)
    (hs : 0 < s) :
    (2 * s) * heatDensity r z (s ^ 2) =
      (exp (-(r * sqrt z)) / (4 * Real.pi * sqrt Real.pi)) *
        reciprocalGaussian (sqrt z) (r / 2) s := by
  have hπ : 0 < Real.pi := pi_pos
  have hsz : (sqrt z) ^ 2 = z := sq_sqrt hz.le
  have hroot : sqrt (4 * Real.pi * s ^ 2) = 2 * sqrt Real.pi * s := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity)]
    simp only [mul_pow, sq_sqrt pi_pos.le]
    ring
  have hexponent : -z * s ^ 2 - r ^ 2 / (4 * s ^ 2) =
      -(r * sqrt z) + -(shift (sqrt z) (r / 2) s) ^ 2 := by
    conv_lhs => rw [← hsz]
    dsimp [shift]
    field_simp [ne_of_gt hs]
    ring
  dsimp [heatDensity, reciprocalGaussian, shiftedGaussian]
  rw [hroot, hexponent, exp_add]
  field_simp [pi_ne_zero, ne_of_gt hs, ne_of_gt (sqrt_pos_of_pos pi_pos)]

lemma square_hasDerivWithinAt (s : ℝ) :
    HasDerivWithinAt (fun t : ℝ => t ^ 2) (2 * s) (Ioi 0) s := by
  simpa using (hasDerivAt_pow 2 s).hasDerivWithinAt

lemma square_injOn : InjOn (fun s : ℝ => s ^ 2) (Ioi 0) := by
  intro s hs t ht hst
  exact (sq_eq_sq₀ hs.le ht.le).mp hst

lemma square_image : (fun s : ℝ => s ^ 2) '' Ioi 0 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact sq_pos_of_pos (show 0 < s from hs)
  · intro ht
    exact ⟨sqrt t, sqrt_pos_of_pos ht, sq_sqrt ht.le⟩

theorem heatDensity_integrable (r z : ℝ) (hr : 0 < r) (hz : 0 < z) :
    IntegrableOn (heatDensity r z) (Ioi 0) := by
  have hchange := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (fun s _ => square_hasDerivWithinAt s) square_injOn (heatDensity r z)
  rw [square_image] at hchange
  apply hchange.mpr
  refine IntegrableOn.congr_fun ((reciprocalGaussian_integrable (sqrt z) (r / 2)
    (sqrt_pos_of_pos hz) (by positivity)).const_mul
    (exp (-(r * sqrt z)) / (4 * Real.pi * sqrt Real.pi)))
      (fun s hs => ?_) measurableSet_Ioi
  have hs' : 0 < s := hs
  rw [abs_of_pos (by positivity : 0 < 2 * s), smul_eq_mul]
  exact (heatDensity_square_adapter r z s hr hz hs).symm

theorem integral_heatDensity (r z : ℝ) (hr : 0 < r) (hz : 0 < z) :
    (∫ t in Ioi 0, heatDensity r z t) = exp (-(sqrt z * r)) / (4 * Real.pi * r) := by
  have hchange := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi (fun s _ => square_hasDerivWithinAt s) square_injOn (heatDensity r z)
  rw [square_image] at hchange
  rw [hchange]
  calc
    (∫ s in Ioi 0, |2 * s| • heatDensity r z (s ^ 2)) =
        ∫ s in Ioi 0, (exp (-(r * sqrt z)) / (4 * Real.pi * sqrt Real.pi)) *
          reciprocalGaussian (sqrt z) (r / 2) s := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
      have hs' : 0 < s := hs
      rw [abs_of_pos (by positivity : 0 < 2 * s), smul_eq_mul]
      exact heatDensity_square_adapter r z s hr hz hs
    _ = exp (-(sqrt z * r)) / (4 * Real.pi * r) := by
      rw [integral_const_mul, integral_reciprocalGaussian (sqrt z) (r / 2)
        (sqrt_pos_of_pos hz) (by positivity)]
      rw [mul_comm r (sqrt z)]
      field_simp [pi_ne_zero, hr.ne', ne_of_gt (sqrt_pos_of_pos pi_pos)]

/-- Exact pointwise adapter to the original exponent `(-3/2 : ℝ)`. -/
lemma heatDensity_rpow_adapter (r z t : ℝ) (ht : 0 < t) :
    heatDensity r z t =
      (4 * Real.pi * t) ^ (-3 / 2 : ℝ) * exp (-z * t - r ^ 2 / (4 * t)) := by
  have hx : 0 < 4 * Real.pi * t := by positivity
  have hp : (4 * Real.pi * t) ^ (-3 / 2 : ℝ) =
      ((4 * Real.pi * t) * sqrt (4 * Real.pi * t))⁻¹ := by
    rw [show (-3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num, rpow_neg hx.le,
      rpow_add hx, rpow_one, ← sqrt_eq_rpow]
  rw [heatDensity, hp]
  ring

theorem heatLaplace_integrable (r z : ℝ) (hr : 0 < r) (hz : 0 < z) :
    IntegrableOn (fun t : ℝ =>
      (4 * Real.pi * t) ^ (-3 / 2 : ℝ) * exp (-z * t - r ^ 2 / (4 * t))) (Ioi 0) := by
  exact (heatDensity_integrable r z hr hz).congr_fun
    (fun t ht => heatDensity_rpow_adapter r z t ht) measurableSet_Ioi

theorem integral_heatLaplace (r z : ℝ) (hr : 0 < r) (hz : 0 < z) :
    (∫ t in Ioi 0, (4 * Real.pi * t) ^ (-3 / 2 : ℝ) *
      exp (-z * t - r ^ 2 / (4 * t))) = exp (-(sqrt z * r)) / (4 * Real.pi * r) := by
  calc
    _ = ∫ t in Ioi 0, heatDensity r z t :=
      setIntegral_congr_fun measurableSet_Ioi
        (fun t ht => (heatDensity_rpow_adapter r z t ht).symm)
    _ = _ := integral_heatDensity r z hr hz

end SixBirdsQGGR.Literature.HelmholtzCoordinateReturn.HeatLaplace



/-! First unqualified source: actual L1 heat-Gaussian pairing in dimension three.
No representation law is supplied as a premise. No accepted source is copied.
ROOT owns compilation and exported-axiom checks; this file has not been compiled. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

open MeasureTheory FourierTransform
open scoped FourierTransform RealInnerProductSpace ComplexInnerProductSpace

namespace SixBirdsQGGR.Literature.HelmholtzCoordinateReturn.Gaussian

abbrev E := EuclideanSpace ℝ (Fin 3)

def rate (t : ℝ) : ℝ := 4 * Real.pi ^ 2 * t

def multiplier (t : ℝ) (ξ : E) : ℂ :=
  Complex.exp (-(rate t : ℂ) * (‖ξ‖ : ℂ) ^ 2)

/-- The literal heat kernel; the exponent is real and the entire real value is cast. -/
def heatKernel (t : ℝ) (z : E) : ℂ :=
  (((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) *
    Real.exp (-‖z‖ ^ 2 / (4 * t)) : ℝ) : ℂ)

def modulated (t : ℝ) (x ξ : E) : ℂ :=
  Complex.exp (-(rate t : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
    2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ))

lemma rate_pos {t : ℝ} (ht : 0 < t) : 0 < rate t := by
  unfold rate
  positivity

lemma multiplier_integrable {t : ℝ} (ht : 0 < t) : Integrable (multiplier t) := by
  change Integrable (fun ξ : E => Complex.exp (-(rate t : ℂ) * (‖ξ‖ : ℂ)^2))
  simpa [neg_mul] using
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := E) (b := (rate t : ℂ)) (by simpa using rate_pos ht) 0 (0 : E))

lemma modulated_integrable {t : ℝ} (ht : 0 < t) (x : E) :
    Integrable (modulated t x) := by
  exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (rate t : ℂ)) (by simpa using rate_pos ht) (2 * Real.pi * Complex.I) x

/-- Exact normalizations: finrank 3, Mathlib's `2*Real.pi` character, and real rpow. -/
lemma gaussian_normalization {t : ℝ} (ht : 0 < t) (z : E) :
    ((Real.pi : ℂ) / (rate t : ℂ)) ^ (3 / 2 : ℂ) *
      Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖z‖ : ℂ) ^ 2 / (rate t : ℂ)) =
        heatKernel t z := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrp : 0 < rate t := rate_pos ht
  have htn : t ≠ 0 := ne_of_gt ht
  have hr : Real.pi / rate t = (4 * Real.pi * t)⁻¹ := by
    unfold rate
    field_simp [hp, htn]
    <;> ring
  have hc : ((Real.pi : ℂ) / (rate t : ℂ)) ^ (3 / 2 : ℂ) =
      (((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
    calc
      _ = (((Real.pi / rate t) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
        simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
          (Complex.ofReal_cpow
            (x := Real.pi / rate t) (by positivity) (3 / 2 : ℝ)).symm
      _ = _ := by rw [hr, Real.rpow_neg_eq_inv_rpow]
  have heR : -Real.pi ^ 2 * ‖z‖ ^ 2 / rate t = -‖z‖ ^ 2 / (4 * t) := by
    unfold rate
    field_simp [hp, htn]
    <;> ring
  have he : -(Real.pi : ℂ) ^ 2 * (‖z‖ : ℂ) ^ 2 / (rate t : ℂ) =
      ((-‖z‖ ^ 2 / (4 * t) : ℝ) : ℂ) := by
    exact_mod_cast heR
  rw [hc, he, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rfl

lemma modulated_fourier {t : ℝ} (ht : 0 < t) (x y : E) :
    𝓕 (modulated t x) y = heatKernel t (x - y) := by
  have hdim : Module.finrank ℝ E = 3 := by simp [E]
  calc
    _ = ((Real.pi : ℂ) / (rate t : ℂ)) ^ (3 / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖x - y‖ : ℂ) ^ 2 / (rate t : ℂ)) := by
      simpa only [modulated, hdim] using
        (fourier_gaussian_innerProductSpace' (b := (rate t : ℂ))
          (by simpa using rate_pos ht) x y)
    _ = _ := gaussian_normalization ht (x - y)

lemma fourier_continuous {u : E → ℂ} (hu : Integrable u) : Continuous (𝓕 u) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hu

lemma fourier_bound (u : E → ℂ) (ξ : E) :
    ‖𝓕 u ξ‖ ≤ ∫ y, ‖u y‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm
    Real.fourierChar volume (innerₗ E) u ξ

lemma weighted_fourier_integrable {t : ℝ} (ht : 0 < t) {u : E → ℂ}
    (hu : Integrable u) : Integrable (fun ξ => 𝓕 u ξ * multiplier t ξ) := by
  exact (multiplier_integrable ht).bdd_mul
    (fourier_continuous hu).aestronglyMeasurable (Filter.Eventually.of_forall (fourier_bound u))

/-- Absolute integrability of the displayed spectral pairing at each positive time. -/
lemma spectral_integrable {t : ℝ} (ht : 0 < t) {u v : E → ℂ}
    (hu : Integrable u) (hv : Integrable v) :
    Integrable (fun ξ => star (𝓕 v ξ) * 𝓕 u ξ * multiplier t ξ) := by
  apply (multiplier_integrable ht).bdd_mul
    (c := (∫ y, ‖v y‖) * (∫ y, ‖u y‖))
    (((fourier_continuous hv).star.mul (fourier_continuous hu)).aestronglyMeasurable)
  filter_upwards [] with ξ
  change ‖star (𝓕 v ξ) * 𝓕 u ξ‖ ≤ (∫ y, ‖v y‖) * (∫ y, ‖u y‖)
  simp only [norm_mul, norm_star]
  exact mul_le_mul (fourier_bound v ξ) (fourier_bound u ξ)
    (norm_nonneg _) (integral_nonneg (fun y => norm_nonneg (v y)))

lemma heatKernel_norm_le {t : ℝ} (ht : 0 < t) (z : E) :
    ‖heatKernel t z‖ ≤ (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) := by
  have hc : 0 ≤ (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have he : Real.exp (-‖z‖ ^ 2 / (4 * t)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  rw [heatKernel, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hc (Real.exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_left he hc).trans_eq (mul_one _)

/-- Absolute coordinate integrability does not need separation: t>0 bounds the kernel. -/
lemma spatial_integrable {t : ℝ} (ht : 0 < t) {u v : E → ℂ}
    (hu : Integrable u) (hv : Integrable v) :
    Integrable (fun p : E × E => star (v p.1) * u p.2 * heatKernel t (p.1 - p.2))
      (volume.prod volume) := by
  have hkernel : Continuous (fun p : E × E => heatKernel t (p.1 - p.2)) := by
    unfold heatKernel
    fun_prop
  apply ((hv.norm.mul_prod hu.norm).mul_const
    ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)))).mono'
    (((hv.aestronglyMeasurable.comp_fst.star).mul hu.aestronglyMeasurable.comp_snd).mul
      hkernel.aestronglyMeasurable)
  filter_upwards [] with p
  change ‖star (v p.1) * u p.2 * heatKernel t (p.1-p.2)‖ ≤
    (‖v p.1‖ * ‖u p.2‖) * (4*Real.pi*t)^(-(3/2:ℝ))
  simp only [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left (heatKernel_norm_le ht (p.1 - p.2))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

lemma inverse_weighted_fourier {t : ℝ} (ht : 0 < t) {u : E → ℂ}
    (hu : Integrable u) (x : E) :
    𝓕⁻ (fun ξ => 𝓕 u ξ * multiplier t ξ) x =
      ∫ y, u y * heatKernel t (x - y) := by
  have hswap : (∫ ξ, 𝓕 u ξ * modulated t x ξ) =
      ∫ y, u y * 𝓕 (modulated t x) y := by
    have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ E)
      (μ := (volume : Measure E)) (ν := (volume : Measure E))
      Real.continuous_fourierChar continuous_inner hu (modulated_integrable ht x)
    simpa [Real.fourier_eq, VectorFourier.fourierIntegral, real_inner_comm] using h
  calc
    _ = ∫ ξ, 𝓕 u ξ * modulated t x ξ := by
      rw [Real.fourierInv_eq']
      apply integral_congr_ae
      filter_upwards with ξ
      simp only [smul_eq_mul, multiplier, modulated]
      rw [Complex.exp_add]
      have hphase : (↑(2 * Real.pi * inner ℝ ξ x) : ℂ) * Complex.I =
          2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ) := by
        rw [real_inner_comm ξ x]
        push_cast
        ring
      rw [hphase]
      ring
    _ = ∫ y, u y * 𝓕 (modulated t x) y := hswap
    _ = _ := by simp_rw [modulated_fourier ht]

/-- Genuine L1 applicability, with absolute Fubini inherited from Mathlib's proved
sesquilinear and bilinear Fourier interchange theorems. Quantifiers cover all
complex L1 functions; there is no compact-support, separation, or L2 premise. -/
theorem heat_pairing {t : ℝ} (ht : 0 < t) {u v : E → ℂ}
    (hu : Integrable u) (hv : Integrable v) :
    (∫ ξ, star (𝓕 v ξ) * 𝓕 u ξ * multiplier t ξ) =
      ∫ x, ∫ y, star (v x) * u y * heatKernel t (x - y) := by
  have hswap : (∫ ξ, star (𝓕 v ξ) * (𝓕 u ξ * multiplier t ξ)) =
      ∫ x, star (v x) * 𝓕⁻ (fun ξ => 𝓕 u ξ * multiplier t ξ) x := by
    have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
      (innerSL ℂ) (L := innerₗ E)
      (μ := (volume : Measure E)) (ν := (volume : Measure E))
      Real.continuous_fourierChar continuous_inner hv (weighted_fourier_integrable ht hu)
    simpa [Real.fourier_eq, Real.fourierInv_eq, VectorFourier.fourierIntegral,
      innerSL_apply_apply, RCLike.inner_apply', real_inner_comm, mul_comm] using h
  calc
    _ = ∫ ξ, star (𝓕 v ξ) * (𝓕 u ξ * multiplier t ξ) := by
      simp_rw [mul_assoc]
    _ = ∫ x, star (v x) * 𝓕⁻ (fun ξ => 𝓕 u ξ * multiplier t ξ) x := hswap
    _ = _ := by
      simp_rw [inverse_weighted_fourier ht hu, ← integral_const_mul, mul_assoc]

lemma multiplier_explicit (t : ℝ) (ξ : E) :
    multiplier t ξ = Complex.exp (((-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  unfold multiplier rate
  congr 1
  push_cast
  ring

/-- The exact displayed physical normalization, still for arbitrary L1 functions. -/
theorem heat_pairing_explicit {t : ℝ} (ht : 0 < t) {u v : E → ℂ}
    (hu : Integrable u) (hv : Integrable v) :
    (∫ ξ, star (𝓕 v ξ) * 𝓕 u ξ *
      Complex.exp (((-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ))) =
      ∫ x, ∫ y, star (v x) * u y *
        ((((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-‖x - y‖ ^ 2 / (4 * t)) : ℝ) : ℂ)) := by
  simpa only [multiplier_explicit, heatKernel] using heat_pairing ht hu hv

end SixBirdsQGGR.Literature.HelmholtzCoordinateReturn.Gaussian



/-! New, unqualified source. The square-root mass is the analytic parameter.
No equality of the spectral and coordinate expressions is assumed in their
analyticity proofs. The positive-real equality is a separately owned child. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped Topology ComplexInnerProductSpace

namespace SixBirdsQGGR.Literature.HelmholtzCoordinateReturn

def rightHalfPlane : Set ℂ := {w | 0 < w.re}

theorem rightHalfPlane_open : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

theorem rightHalfPlane_convex : Convex ℝ rightHalfPlane := by
  intro x hx y hy a b ha hb hab
  change 0 < (a • x + b • y).re
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change 0 < x.re at hx
  change 0 < y.re at hy
  by_cases hzero : a = 0
  · have hbone : b = 1 := by linarith
    simpa [hzero,hbone] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm hzero)) hx)
      (mul_nonneg hb hy.le)

theorem norm_resolvent_denominator_lower {a : ℝ} (ha : 0 ≤ a)
    {w : ℂ} (hw : 0 < w.re) :
    w.re ^ 2 ≤ ‖(a : ℂ) + w ^ 2‖ := by
  have hs : (Real.sqrt a : ℂ)^2 = (a : ℂ) := by
    exact_mod_cast Real.sq_sqrt ha
  have hf : (a : ℂ) + w^2 =
      (w - Complex.I * (Real.sqrt a : ℂ)) *
      (w + Complex.I * (Real.sqrt a : ℂ)) := by
    calc
      _ = w^2 + (Real.sqrt a : ℂ)^2 := by rw [hs]; ring
      _ = _ := by ring_nf; simp [Complex.I_sq]
  have hp := Complex.abs_re_le_norm (w + Complex.I * (Real.sqrt a : ℂ))
  have hm := Complex.abs_re_le_norm (w - Complex.I * (Real.sqrt a : ℂ))
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    mul_zero, sub_zero, add_zero, abs_of_pos hw] at hp hm
  rw [hf, norm_mul]
  nlinarith [norm_nonneg (w + Complex.I * (Real.sqrt a : ℂ)),
    norm_nonneg (w - Complex.I * (Real.sqrt a : ℂ))]

theorem resolvent_denominator_ne_zero {a : ℝ} (ha : 0 ≤ a)
    {w : ℂ} (hw : 0 < w.re) : (a : ℂ) + w^2 ≠ 0 := by
  apply norm_pos_iff.mp
  exact lt_of_lt_of_le (sq_pos_of_pos hw) (norm_resolvent_denominator_lower ha hw)

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable (a : α → ℝ) (g : α → ℂ)

def spectral (w : ℂ) : ℂ := ∫ x, g x / ((a x : ℂ) + w^2) ∂μ

def spectralDerivative (w : ℂ) (x : α) : ℂ :=
  -(g x * (2*w)) / ((a x : ℂ) + w^2)^2

theorem spectral_integrable (ha : Measurable a) (hapos : ∀ x, 0 ≤ a x)
    (hg : Integrable g μ) {w : ℂ} (hw : 0 < w.re) :
    Integrable (fun x => g x / ((a x : ℂ) + w^2)) μ := by
  apply (hg.norm.div_const (w.re^2)).mono'
    ((hg.aestronglyMeasurable.aemeasurable.div
      ((Complex.continuous_ofReal.measurable.comp ha).add (measurable_const (a := w^2))).aemeasurable).aestronglyMeasurable)
  filter_upwards [] with x
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hw)
    (norm_resolvent_denominator_lower (hapos x) hw)

theorem spectral_hasDerivAt (ha : Measurable a) (hapos : ∀ x, 0 ≤ a x)
    (hg : Integrable g μ) {w₀ : ℂ} (hw₀ : 0 < w₀.re) :
    HasDerivAt (spectral (μ := μ) a g)
      (∫ x, spectralDerivative a g w₀ x ∂μ) w₀ := by
  let δ : ℝ := min 1 (w₀.re/2)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  have hre : ∀ w ∈ Metric.ball w₀ δ, w₀.re/2 ≤ w.re := by
    intro w hw
    have hd := Metric.mem_ball.mp hw
    have hh := Complex.abs_re_le_norm (w-w₀)
    rw [Complex.sub_re] at hh
    have hδle : δ ≤ w₀.re/2 := min_le_right _ _
    have hnorm : ‖w-w₀‖ < δ := by simpa only [dist_eq_norm] using hd
    have hn := neg_abs_le (w.re-w₀.re)
    linarith
  have hnorm : ∀ w ∈ Metric.ball w₀ δ, ‖w‖ ≤ ‖w₀‖+1 := by
    intro w hw
    have hd := Metric.mem_ball.mp hw
    have hb := norm_sub_norm_le w w₀
    have hδle : δ ≤ 1 := min_le_left _ _
    rw [dist_eq_norm] at hd
    linarith
  have hbase : 0 < (w₀.re/2)^2 := by positivity
  let C : ℝ := 2*(‖w₀‖+1) / ((w₀.re/2)^2)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdiff : ∀ x w, 0 < w.re →
      HasDerivAt (fun z => g x / ((a x : ℂ)+z^2))
        (spectralDerivative a g w x) w := by
    intro x w hw
    have h := (hasDerivAt_const w (g x)).div
      (((hasDerivAt_id w).pow 2).const_add (a x : ℂ))
      (resolvent_denominator_ne_zero (hapos x) hw)
    simpa [spectralDerivative, mul_comm, mul_left_comm, mul_assoc] using h
  have hmeas : ∀ w, AEStronglyMeasurable
      (fun x => g x / ((a x : ℂ)+w^2)) μ := by
    intro w
    exact (hg.aestronglyMeasurable.aemeasurable.div
      (((Complex.continuous_ofReal.measurable.comp ha).add (measurable_const (a := w^2))).aemeasurable)).aestronglyMeasurable
  have hdmeas : AEStronglyMeasurable (spectralDerivative a g w₀) μ := by
    unfold spectralDerivative
    exact ((hg.aestronglyMeasurable.mul_const (2*w₀)).neg.aemeasurable.div
      ((((Complex.continuous_ofReal.measurable.comp ha).add (measurable_const (a := w₀^2))).pow_const 2).aemeasurable)).aestronglyMeasurable
  have hbound : ∀ x w, w ∈ Metric.ball w₀ δ →
      ‖spectralDerivative a g w x‖ ≤ C*‖g x‖ := by
    intro x w hw
    have hr := hre w hw
    have hwp : 0 < w.re := by linarith
    have hden := norm_resolvent_denominator_lower (hapos x) hwp
    have hden' : (w₀.re/2)^2 ≤ ‖(a x : ℂ)+w^2‖ := by
      exact (sq_le_sq₀ (by linarith) hwp.le).2 hr |>.trans hden
    have hnum : ‖g x‖ * (2*‖w‖) ≤ ‖g x‖ * (2*(‖w₀‖+1)) :=
      mul_le_mul_of_nonneg_left (by linarith [hnorm w hw]) (norm_nonneg _)
    have hden2 : ((w₀.re/2)^2)^2 ≤ ‖(a x : ℂ)+w^2‖^2 :=
      (sq_le_sq₀ hbase.le (norm_nonneg _)).2 hden'
    have hh := div_le_div₀ (by positivity : 0 ≤ ‖g x‖*(2*(‖w₀‖+1))) hnum
      (sq_pos_of_pos hbase) hden2
    simpa [spectralDerivative, C, norm_div, norm_neg, norm_mul,
      norm_pow, show ‖(2:ℂ)‖=2 by norm_num, div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm] using hh
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun w x => g x / ((a x : ℂ)+w^2))
    (F' := spectralDerivative a g) (bound := fun x => C*‖g x‖)
    (Metric.ball_mem_nhds w₀ hδ) (Eventually.of_forall hmeas)
    (spectral_integrable a g ha hapos hg hw₀) hdmeas
    (Eventually.of_forall fun x w hw => hbound x w hw)
    (hg.norm.const_mul C)
    (Eventually.of_forall fun x w hw => hdiff x w (by linarith [hre w hw]))).2

theorem spectral_analytic (ha : Measurable a) (hapos : ∀ x, 0 ≤ a x)
    (hg : Integrable g μ) :
    AnalyticOnNhd ℂ (spectral (μ := μ) a g) rightHalfPlane := by
  apply (Complex.analyticOnNhd_iff_differentiableOn rightHalfPlane_open).2
  intro w hw
  exact (spectral_hasDerivAt a g ha hapos hg hw).differentiableAt.differentiableWithinAt
end

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable (r : α → ℝ) (k : α → ℂ)

def coordinate (w : ℂ) : ℂ := ∫ x, k x * Complex.exp (-w*(r x : ℂ)) ∂μ

theorem coordinate_at_zero : coordinate (μ := μ) r k 0 = ∫ x, k x ∂μ := by
  simp [coordinate]

theorem coordinate_integrable (hr : Measurable r) (hrpos : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hk : Integrable k μ) {w : ℂ} (hw : 0 ≤ w.re) :
    Integrable (fun x => k x * Complex.exp (-w*(r x : ℂ))) μ := by
  apply hk.norm.mono'
    (hk.aestronglyMeasurable.mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hr))).aestronglyMeasurable)
  filter_upwards [hrpos] with x hx
  change ‖k x * Complex.exp (-w*(r x : ℂ))‖ ≤ ‖k x‖
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.2
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg hw hx)

theorem coordinate_tendsto_zero (hr : Measurable r) (hrpos : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hk : Integrable k μ) {β : Type*} {l : Filter β} [l.IsCountablyGenerated]
    {w : β → ℂ} (hw : Tendsto w l (𝓝 0))
    (hre : ∀ᶠ b in l, 0 ≤ (w b).re) :
    Tendsto (fun b => coordinate (μ := μ) r k (w b)) l (𝓝 (∫ x, k x ∂μ)) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (bound := fun x => ‖k x‖)
    (F := fun b x => k x * Complex.exp (-w b*(r x : ℂ)))
    (f := k)
    (hre.mono fun b hb => (coordinate_integrable r k hr hrpos hk hb).aestronglyMeasurable)
    (hre.mono fun b hb => by
      filter_upwards [hrpos] with x hx
      rw [norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      rw [Complex.norm_exp]
      apply Real.exp_le_one_iff.2
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg hb hx))
    hk.norm
    (Eventually.of_forall fun x => by
      have he : Tendsto (fun b => Complex.exp (-w b*(r x : ℂ))) l (𝓝 1) := by
        simpa using Complex.continuous_exp.continuousAt.tendsto.comp ((hw.neg).mul_const (r x : ℂ))
      simpa using tendsto_const_nhds.mul he)
  exact h

theorem coordinate_hasDerivAt (hr : Measurable r)
    (hrpos : ∀ᵐ x ∂μ, 0 ≤ r x) (hk : Integrable k μ)
    {D : ℝ} (hrbound : ∀ᵐ x ∂μ, r x ≤ D)
    {w₀ : ℂ} (hw₀ : 0 < w₀.re) :
    HasDerivAt (coordinate (μ := μ) r k)
      (∫ x, -(k x*(r x : ℂ))*Complex.exp (-w₀*(r x : ℂ)) ∂μ) w₀ := by
  let F : ℂ → α → ℂ := fun w x => k x * Complex.exp (-w*(r x : ℂ))
  let F' : ℂ → α → ℂ := fun w x =>
    -(k x*(r x : ℂ))*Complex.exp (-w*(r x : ℂ))
  let s : Set ℂ := {w | w₀.re/2 < w.re}
  have hs : s ∈ 𝓝 w₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by change w₀.re/2 < w₀.re; linarith)
  have hd : ∀ x w, HasDerivAt (F · x) (F' w x) w := by
    intro x w
    have h := (((hasDerivAt_id w).neg.mul_const (r x : ℂ)).cexp).const_mul (k x)
    simpa [F,F',mul_comm,mul_left_comm,mul_assoc] using h
  have hm : ∀ w, AEStronglyMeasurable (F w) μ := by
    intro w
    exact hk.aestronglyMeasurable.mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hr))).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (F' w₀) μ := by
    exact (hk.aestronglyMeasurable.mul (Complex.continuous_ofReal.measurable.comp hr).aestronglyMeasurable).neg.mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hr))).aestronglyMeasurable
  have hb : ∀ᵐ x ∂μ, ∀ w ∈ s, ‖F' w x‖ ≤ |D| *‖k x‖ := by
    filter_upwards [hrpos,hrbound] with x hx hxb
    intro w hw
    have hwr : 0 ≤ w.re := by change w₀.re/2 < w.re at hw; linarith
    have he : ‖Complex.exp (-w*(r x : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      apply Real.exp_le_one_iff.2
      simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg hwr hx)
    have hrD : |r x| ≤ |D| := by rw [abs_of_nonneg hx]; exact hxb.trans (le_abs_self D)
    calc
      ‖F' w x‖ = ‖k x‖ * |r x| *‖Complex.exp (-w*(r x : ℂ))‖ := by
        simp [F',norm_mul,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ ‖k x‖ * |r x| := mul_le_of_le_one_right (by positivity) he
      _ ≤ |D| *‖k x‖ := by nlinarith [norm_nonneg (k x)]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (bound := fun x => |D| *‖k x‖)
    hs (Eventually.of_forall hm)
    (coordinate_integrable r k hr hrpos hk hw₀.le) hm' hb
    (hk.norm.const_mul |D|) (Eventually.of_forall fun x w _ => hd x w)).2

theorem coordinate_analytic (hr : Measurable r)
    (hrpos : ∀ᵐ x ∂μ, 0 ≤ r x) (hk : Integrable k μ)
    {D : ℝ} (hrbound : ∀ᵐ x ∂μ, r x ≤ D) :
    AnalyticOnNhd ℂ (coordinate (μ := μ) r k) rightHalfPlane := by
  apply (Complex.analyticOnNhd_iff_differentiableOn rightHalfPlane_open).2
  intro w hw
  exact (coordinate_hasDerivAt r k hr hrpos hk hrbound hw).differentiableAt.differentiableWithinAt
end

/-- Actual analytic continuation from the positive ray. The premise is exactly
the separately constructed Gaussian/Laplace child, not the requested complex
resolvent identity. Analyticity is independently proved above. -/
theorem eqOn_rightHalfPlane_of_positive_ray {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f rightHalfPlane)
    (hg : AnalyticOnNhd ℂ g rightHalfPlane)
    (hpos : ∀ s : ℝ, 0 < s → f (s : ℂ) = g (s : ℂ)) :
    EqOn f g rightHalfPlane := by
  have hseq : Tendsto (fun n : ℕ => (1:ℂ) + 1/((n:ℂ)+1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
  have hclosure : (1:ℂ) ∈ closure ({z | f z = g z} \ {1}) := by
    apply mem_closure_of_tendsto hseq
    filter_upwards [] with n
    have hp : 0 < (1:ℝ)+1/((n:ℝ)+1) := by positivity
    have hn : (1:ℂ)+1/((n:ℂ)+1) ≠ 1 := by
      have hc : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0)
      simpa using (one_div_ne_zero hc : (1:ℂ)/((n:ℂ)+1) ≠ 0)
    constructor
    · change f ((1:ℂ)+1/((n:ℂ)+1)) = g ((1:ℂ)+1/((n:ℂ)+1))
      have he := hpos ((1:ℝ)+1/((n:ℝ)+1)) hp
      push_cast at he
      exact he
    · simpa using hn
  exact hf.eqOn_of_preconnected_of_mem_closure hg rightHalfPlane_convex.isPreconnected
    (by change (0:ℝ)<1; norm_num) hclosure

end SixBirdsQGGR.Literature.HelmholtzCoordinateReturn
end

end

/-! Proposed actual-source applicability and prescription return. Append after
the generic HelmholtzCoordinateReturn source. UNQUALIFIED until ROOT checks
the complete positive-ray/continuation/sphere composition. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexInnerProductSpace

namespace SixBirdsQGGR.Literature.HelmholtzCoordinateReturn
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter

/-- The positive-real-part root for the literal upper prescription. Its two
real components remain continuous at threshold; no division by a root occurs. -/
def upperRoot (a eps : ℝ) : ℂ :=
  (Real.sqrt ((Real.sqrt (a^2+eps^2)+a)/2) : ℂ) +
    Complex.I * (Real.sqrt ((Real.sqrt (a^2+eps^2)-a)/2) : ℂ)

theorem upperRoot_re_pos (a : ℝ) {eps : ℝ} (heps : 0 < eps) :
    0 < (upperRoot a eps).re := by
  have hd : |a| < Real.sqrt (a^2+eps^2) := by
    apply (sq_lt_sq₀ (abs_nonneg a) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,Real.sq_sqrt (by positivity)]
    nlinarith [sq_pos_of_pos heps]
  simp only [upperRoot,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero]
  apply Real.sqrt_pos.2
  linarith [neg_abs_le a]

theorem upperRoot_sq (a : ℝ) {eps : ℝ} (heps : 0 < eps) :
    upperRoot a eps ^ 2 = (a : ℂ) + Complex.I * eps := by
  let d : ℝ := Real.sqrt (a^2+eps^2)
  let u : ℝ := Real.sqrt ((d+a)/2)
  let v : ℝ := Real.sqrt ((d-a)/2)
  have hd : |a| < d := by
    apply (sq_lt_sq₀ (abs_nonneg a) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,Real.sq_sqrt (by positivity)]
    nlinarith [sq_pos_of_pos heps]
  have hd2 : d^2 = a^2+eps^2 := Real.sq_sqrt (by positivity)
  have hu2 : u^2 = (d+a)/2 := Real.sq_sqrt (by linarith [neg_abs_le a])
  have hv2 : v^2 = (d-a)/2 := Real.sq_sqrt (by linarith [le_abs_self a])
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have huv2 : (2*u*v)^2 = eps^2 := by
    calc
      _ = 4*u^2*v^2 := by ring
      _ = eps^2 := by rw [hu2,hv2]; nlinarith [hd2]
  have huv : 2*u*v = eps := (sq_eq_sq₀ (by positivity) heps.le).mp huv2
  change ((u : ℂ)+Complex.I*(v : ℂ))^2 = (a : ℂ)+Complex.I*eps
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      pow_two,zero_mul,mul_zero,sub_zero,zero_sub,one_mul,add_zero,zero_add]
    nlinarith [hu2,hv2]
  · simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      pow_two,zero_mul,mul_zero,sub_zero,zero_sub,one_mul,add_zero,zero_add]
    nlinarith [huv]

theorem upperRoot_continuous (a : ℝ) : Continuous (upperRoot a) := by
  unfold upperRoot
  fun_prop

theorem upperRoot_threshold_zero : upperRoot 0 0 = 0 := by
  simp [upperRoot]

theorem upperRoot_threshold_tendsto :
    Tendsto (upperRoot 0) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [upperRoot_threshold_zero] using
    ((upperRoot_continuous 0).continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds

def sphereCoordinate (G M R : ℝ) (centers : Fin 4 → Source.Space)
    (i j : Fin 4) (w : ℂ) : ℂ :=
  coordinate (μ := Coulomb.pairMeasure R centers i j)
    (fun p => dist p.1 p.2)
    (fun p => (Coulomb.coulombKernel G M R centers p : ℂ)) w

def sphereSpectral (G M R : ℝ) (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (i j : Fin 4) (w : ℂ) : ℂ :=
  spectral (μ := (volume : Measure Kernel.E))
    (fun xi => (2*Real.pi)^2*‖xi‖^2)
    (fun xi => ⟪Kernel.fourier (Source.vertex centers hG hM hR j) xi,
      Kernel.fourier (Source.vertex centers hG hM hR i) xi⟫_ℂ) w

theorem sphereSpectral_analytic {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4) :
    AnalyticOnNhd ℂ (sphereSpectral G M R centers hG hM hR i j) rightHalfPlane := by
  apply spectral_analytic
  · fun_prop
  · intro xi; positivity
  · exact L2.integrable_inner _ _

theorem sphereCoordinate_analytic {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) :
    AnalyticOnNhd ℂ (sphereCoordinate G M R centers i j) rightHalfPlane := by
  apply coordinate_analytic (D := dist (centers i) (centers j)+2*R)
  · exact (continuous_fst.dist continuous_snd).measurable
  · exact Eventually.of_forall fun p => dist_nonneg
  · exact (Coulomb.coulombKernel_integrable centers hG hM hR i j hsep).ofReal
  · filter_upwards [Coulomb.pairMeasure_ae_ball R centers i j] with p hp
    exact (Coulomb.ball_pair_distance centers i j hp.1 hp.2).2

theorem sphereCoordinate_tendsto_J {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) :
    Tendsto (fun eps => sphereCoordinate G M R centers i j (upperRoot 0 eps))
      (𝓝[>] (0:ℝ)) (𝓝 (Coulomb.J G M R centers i j : ℂ)) := by
  have h := coordinate_tendsto_zero
    (μ := Coulomb.pairMeasure R centers i j)
    (fun p => dist p.1 p.2)
    (fun p => (Coulomb.coulombKernel G M R centers p : ℂ))
    (continuous_fst.dist continuous_snd).measurable
    (Eventually.of_forall fun p => dist_nonneg)
    (Coulomb.coulombKernel_integrable centers hG hM hR i j hsep).ofReal
    upperRoot_threshold_tendsto
    (by filter_upwards [self_mem_nhdsWithin] with eps heps
        exact (upperRoot_re_pos 0 heps).le)
  rw [integral_complex_ofReal] at h
  exact h

/-- The only currently open input here is the separately constructed actual
positive-ray Gaussian/Laplace identity. This conditional assembly is NOT the
claimed completion of that input or the original literature adapter. -/
theorem sphere_eq_of_positive_ray {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j))
    (hpos : ∀ s : ℝ, 0 < s →
      sphereSpectral G M R centers hG hM hR i j (s : ℂ) =
        sphereCoordinate G M R centers i j (s : ℂ)) :
    EqOn (sphereSpectral G M R centers hG hM hR i j)
      (sphereCoordinate G M R centers i j) rightHalfPlane :=
  eqOn_rightHalfPlane_of_positive_ray (sphereSpectral_analytic centers hG hM hR i j)
    (sphereCoordinate_analytic centers hG hM hR i j hsep) hpos

theorem sphereSpectral_prescription {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (gamma q : ℝ) {eps : ℝ} (heps : 0 < eps) :
    sphereSpectral G M R centers hG hM hR i j (upperRoot (gamma^2-q^2) eps) =
      ∫ xi : Kernel.E, Regulated.resolvent (Kernel.massiveFrequency gamma xi) eps q *
        ⟪Kernel.fourier (Source.vertex centers hG hM hR j) xi,
          Kernel.fourier (Source.vertex centers hG hM hR i) xi⟫_ℂ := by
  apply integral_congr_ae
  filter_upwards [] with xi
  have he : (Kernel.massiveFrequency gamma xi)^2 = (2*Real.pi)^2*‖xi‖^2+gamma^2 :=
    Real.sq_sqrt (by positivity)
  have hec : (Kernel.massiveFrequency gamma xi : ℂ)^2 =
      ((2*Real.pi)^2*‖xi‖^2 : ℝ)+ (gamma:ℂ)^2 := by exact_mod_cast he
  rw [upperRoot_sq _ heps]
  have hd : (((2*Real.pi)^2*‖xi‖^2 : ℝ):ℂ) +
      ((gamma^2-q^2 : ℝ):ℂ) + Complex.I*eps =
      (Kernel.massiveFrequency gamma xi : ℂ)^2 - (q:ℂ)^2 + Complex.I*eps := by
    rw [hec]
    push_cast
    ring
  simp only [Regulated.resolvent,div_eq_mul_inv]
  rw [← add_assoc,hd]
  ring

end SixBirdsQGGR.Literature.HelmholtzCoordinateReturn
end

/-!
P6241 source proposal; ROOT alone compiles and qualifies this packet.
Assembly dependencies:
  SixBirdsQGGR.Literature.CompleteStationaryExchange
  P6239 HelmholtzCoordinateReturnFocused003.lean (HeatLaplace and Gaussian).
No accepted source/object is changed by this file.
-/

noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
set_option autoImplicit false

open MeasureTheory Set Filter FourierTransform
open scoped Topology ComplexInnerProductSpace FourierTransform

namespace SixBirdsQGGR.Literature.HelmholtzCoordinateReturn.PositiveRay

open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange

abbrev E := Kernel.E
abbrev timeMeasure : Measure ℝ := volume.restrict (Ioi 0)

def kinetic (ξ : E) : ℝ := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2

def spectralHeat (s : ℝ) (g : E → ℂ) (q : E × ℝ) : ℂ :=
  g q.1 * (Real.exp (-(kinetic q.1 + s^2) * q.2) : ℂ)

lemma kinetic_nonneg (ξ : E) : 0 ≤ kinetic ξ := by unfold kinetic; positivity

lemma exp_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => (Real.exp (-a*t) : ℂ)) timeMeasure :=
  (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).ofReal

lemma exp_integral {a : ℝ} (ha : 0 < a) :
    (∫ t, (Real.exp (-a*t) : ℂ) ∂timeMeasure) = (1 / a : ℝ) := by
  rw [integral_complex_ofReal, integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp

lemma spectralHeat_measurable (s : ℝ) {g : E → ℂ} (hg : Integrable g) :
    AEStronglyMeasurable (spectralHeat s g) (volume.prod timeMeasure) := by
  have hc : Continuous (fun q : E × ℝ =>
      (Real.exp (-(kinetic q.1+s^2)*q.2) : ℂ)) := by
    unfold kinetic
    fun_prop
  exact hg.aestronglyMeasurable.comp_fst.mul hc.aestronglyMeasurable

lemma spectralHeat_time_integrable {s : ℝ} (hs : 0 < s) (g : E → ℂ) (ξ : E) :
    Integrable (fun t => spectralHeat s g (ξ,t)) timeMeasure :=
  by
    simpa only [spectralHeat] using
      (exp_integrable (by nlinarith [kinetic_nonneg ξ] : 0 < kinetic ξ+s^2)).const_mul (g ξ)

lemma spectralHeat_norm_integral {s : ℝ} (hs : 0 < s) (g : E → ℂ) (ξ : E) :
    (∫ t, ‖spectralHeat s g (ξ,t)‖ ∂timeMeasure) =
      ‖g ξ‖ / (kinetic ξ+s^2) := by
  have ha : 0 < kinetic ξ+s^2 := by nlinarith [kinetic_nonneg ξ]
  simp only [spectralHeat, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp only [mul_zero,Real.exp_zero,div_eq_mul_inv]
  rw [inv_neg]
  ring

/-- The actual time/frequency Fubini budget is ||g||_1/s². -/
theorem spectralHeat_integrable {s : ℝ} (hs : 0 < s) {g : E → ℂ}
    (hg : Integrable g) :
    Integrable (spectralHeat s g) (volume.prod timeMeasure) := by
  have hm := spectralHeat_measurable s hg
  refine (integrable_prod_iff hm).2 ⟨Eventually.of_forall
    (spectralHeat_time_integrable hs g), ?_⟩
  apply (hg.norm.div_const (s^2)).mono' hm.norm.integral_prod_right'
  filter_upwards [] with ξ
  have hkin := kinetic_nonneg ξ
  have ha : 0 < kinetic ξ+s^2 := by nlinarith [sq_pos_of_pos hs]
  rw [spectralHeat_norm_integral hs]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖g ξ‖/(kinetic ξ+s^2))]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hs)
    (le_add_of_nonneg_left (kinetic_nonneg ξ))

theorem spectralHeat_return {s : ℝ} (hs : 0 < s) {g : E → ℂ}
    (hg : Integrable g) :
    (∫ ξ, g ξ / ((kinetic ξ : ℂ)+(s:ℂ)^2)) =
      ∫ t, ∫ ξ, spectralHeat s g (ξ,t) ∂volume ∂timeMeasure := by
  have hi := spectralHeat_integrable hs hg
  calc
    _ = ∫ ξ, ∫ t, spectralHeat s g (ξ,t) ∂timeMeasure := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp only [spectralHeat]
      rw [integral_const_mul,
        exp_integral (by nlinarith [kinetic_nonneg ξ] : 0 < kinetic ξ+s^2)]
      push_cast
      ring
    _ = _ := integral_integral_swap hi

def coefficient (G M R : ℝ) (centers : Fin 4 → E) (p : E × E) : ℂ :=
  ((Source.potential G M R centers p.1 * Source.potential G M R centers p.2 /
    Source.ballVolume R : ℝ) : ℂ)

def spatialHeat (G M R : ℝ) (centers : Fin 4 → E) (s : ℝ)
    (q : (E × E) × ℝ) : ℂ :=
  coefficient G M R centers q.1 *
    (((4*Real.pi*q.2)^(-3/2:ℝ) *
      Real.exp (-(s^2)*q.2 - (dist q.1.1 q.1.2)^2/(4*q.2)) : ℝ) : ℂ)

lemma coefficient_measurable (G M R : ℝ) (centers : Fin 4 → E) :
    Measurable (coefficient G M R centers) := by
  exact Complex.continuous_ofReal.measurable.comp
    ((((Source.potential_measurable G M R centers).comp measurable_fst).mul
      ((Source.potential_measurable G M R centers).comp measurable_snd)).div measurable_const)

lemma coefficient_integrable {G M R : ℝ} (centers : Fin 4 → E)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4) :
    Integrable (coefficient G M R centers) (Coulomb.pairMeasure R centers i j) := by
  apply (integrable_const ((3*G*M/R)^2/Source.ballVolume R)).mono'
    (coefficient_measurable G M R centers).aestronglyMeasurable
  filter_upwards [] with p
  simp only [coefficient, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_mul, abs_of_pos (Source.ballVolume_positive hR)]
  apply div_le_div_of_nonneg_right _ (Source.ballVolume_positive hR).le
  simpa only [pow_two] using mul_le_mul
    (Source.potential_abs_upper centers hG hM hR p.1)
    (Source.potential_abs_upper centers hG hM hR p.2)
    (abs_nonneg _) (by positivity : 0 ≤ 3*G*M/R)

lemma spatialHeat_measurable (G M R : ℝ) (centers : Fin 4 → E) (s : ℝ) :
    Measurable (spatialHeat G M R centers s) := by
  unfold spatialHeat
  apply ((coefficient_measurable G M R centers).comp measurable_fst).mul
  apply Complex.continuous_ofReal.measurable.comp
  fun_prop

lemma spatialHeat_time_integrable {G M R s : ℝ} (centers : Fin 4 → E)
    (hs : 0 < s) {p : E × E} (hp : 0 < dist p.1 p.2) :
    Integrable (fun t => spatialHeat G M R centers s (p,t)) timeMeasure :=
  by
    simpa only [spatialHeat] using
      ((HeatLaplace.heatLaplace_integrable (dist p.1 p.2) (s^2) hp
        (sq_pos_of_pos hs)).ofReal).const_mul (coefficient G M R centers p)

lemma spatialHeat_norm_integral {G M R s : ℝ} (centers : Fin 4 → E)
    (hs : 0 < s) {p : E × E} (hp : 0 < dist p.1 p.2) :
    (∫ t, ‖spatialHeat G M R centers s (p,t)‖ ∂timeMeasure) =
      ‖coefficient G M R centers p‖ *
        (Real.exp (-s*dist p.1 p.2)/(4*Real.pi*dist p.1 p.2)) := by
  calc
    _ = ‖coefficient G M R centers p‖ *
        ∫ t in Ioi 0, (4*Real.pi*t)^(-3/2:ℝ) *
          Real.exp (-(s^2)*t-(dist p.1 p.2)^2/(4*t)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      dsimp only [spatialHeat]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤
          (4*Real.pi*t)^(-3/2:ℝ) *
            Real.exp (-(s^2)*t-(dist p.1 p.2)^2/(4*t)))]
    _ = _ := by
      rw [HeatLaplace.integral_heatLaplace (dist p.1 p.2) (s^2) hp
        (sq_pos_of_pos hs), Real.sqrt_sq_eq_abs, abs_of_pos hs]
      simp only [neg_mul]

/-- Spatial/time Fubini is earned on the SAME physical pair measure.
The scalar heat integral and actual separation supply its uniform budget. -/
theorem spatialHeat_integrable {G M R s : ℝ} (centers : Fin 4 → E)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hs : 0 < s) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) :
    Integrable (spatialHeat G M R centers s)
      ((Coulomb.pairMeasure R centers i j).prod timeMeasure) := by
  let δ := dist (centers i) (centers j)-2*R
  have hδ : 0 < δ := sub_pos.mpr hsep
  have hm := (spatialHeat_measurable G M R centers s).aestronglyMeasurable
    (μ := (Coulomb.pairMeasure R centers i j).prod timeMeasure)
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · filter_upwards [Coulomb.pairMeasure_ae_ball R centers i j] with p hp
    exact spatialHeat_time_integrable centers hs
      (hδ.trans_le (Coulomb.ball_pair_distance centers i j hp.1 hp.2).1)
  · apply ((coefficient_integrable centers hG hM hR i j).norm.div_const
      (4*Real.pi*δ)).mono' hm.norm.integral_prod_right'
    filter_upwards [Coulomb.pairMeasure_ae_ball R centers i j] with p hp
    have hd := (Coulomb.ball_pair_distance centers i j hp.1 hp.2).1
    have hr : 0 < dist p.1 p.2 := hδ.trans_le hd
    rw [spatialHeat_norm_integral centers hs hr,
      Real.norm_of_nonneg (by positivity : 0 ≤
        ‖coefficient G M R centers p‖ *
          (Real.exp (-s*dist p.1 p.2)/(4*Real.pi*dist p.1 p.2)))]
    have he : Real.exp (-s*dist p.1 p.2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    calc
      _ ≤ ‖coefficient G M R centers p‖ * (1/(4*Real.pi*δ)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact div_le_div₀ (by norm_num : (0:ℝ) ≤ 1) he (by positivity)
          (mul_le_mul_of_nonneg_left hd (by positivity))
      _ = _ := by ring

lemma spatialHeat_time_return {G M R s : ℝ} (centers : Fin 4 → E)
    (hs : 0 < s) {p : E × E} (hp : 0 < dist p.1 p.2) :
    (∫ t, spatialHeat G M R centers s (p,t) ∂timeMeasure) =
      (Coulomb.coulombKernel G M R centers p : ℂ) *
        Complex.exp (-(s:ℂ)*(dist p.1 p.2:ℂ)) := by
  dsimp only [spatialHeat]
  rw [integral_const_mul, integral_complex_ofReal,
    HeatLaplace.integral_heatLaplace (dist p.1 p.2) (s^2) hp
      (sq_pos_of_pos hs), Real.sqrt_sq_eq_abs, abs_of_pos hs]
  rw [show -(s:ℂ)*(dist p.1 p.2:ℂ) = ((-s*dist p.1 p.2:ℝ):ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  simp only [coefficient, Coulomb.coulombKernel, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

lemma raw_star (G M R : ℝ) (centers : Fin 4 → E) (j : Fin 4) (x : E) :
    star (Source.vertexRaw G M R centers j x) = Source.vertexRaw G M R centers j x := by
  by_cases hx : x ∈ Metric.ball (centers j) R <;>
    simp [Source.vertexRaw, Source.packetRaw, hx]

lemma raw_pair_heat_indicator {G M R : ℝ} (centers : Fin 4 → E)
    (hR : 0 < R) (i j : Fin 4) (t : ℝ) :
    (fun p : E × E => star (Source.vertexRaw G M R centers j p.2) *
      Source.vertexRaw G M R centers i p.1 * Gaussian.heatKernel t (p.2-p.1)) =
      (Metric.ball (centers i) R ×ˢ Metric.ball (centers j) R).indicator
        (fun p => coefficient G M R centers p * Gaussian.heatKernel t (p.1-p.2)) := by
  funext p
  rw [raw_star]
  have hk : Gaussian.heatKernel t (p.2-p.1) = Gaussian.heatKernel t (p.1-p.2) := by
    simp only [Gaussian.heatKernel, norm_sub_rev]
  rw [hk]
  by_cases hi : p.1 ∈ Metric.ball (centers i) R
  · by_cases hj : p.2 ∈ Metric.ball (centers j) R
    · rw [Set.indicator_of_mem (show p ∈ Metric.ball (centers i) R ×ˢ Metric.ball (centers j) R from ⟨hi,hj⟩), mul_comm
        (Source.vertexRaw G M R centers j p.2),
        Coulomb.vertexRaw_product_on_balls centers hR i j hi hj]
      rfl
    · simp [Source.vertexRaw, Source.packetRaw, hj, hi]
  · simp [Source.vertexRaw, Source.packetRaw, hi]

lemma fourierRaw_ae {G M R : ℝ} (centers : Fin 4 → E)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (j : Fin 4) :
    (Kernel.fourier (Source.vertex centers hG hM hR j) : E → ℂ) =ᵐ[volume]
      𝓕 (Source.vertexRaw G M R centers j) := by
  apply (FourierReturn.vertex_fourier_ae centers hG hM hR j).trans
  apply Eventually.of_forall
  intro ξ
  simp only [Real.fourier_eq, VectorFourier.fourierIntegral]
  apply integral_congr_ae
  filter_upwards [Source.vertex_coe centers hG hM hR j] with x hx
  rw [hx]

/-- At each positive time the independent Gaussian law returns to the actual
potential and sharp packets, including their 1/V normalization. -/
theorem actual_heat_pairing {G M R s t : ℝ} (centers : Fin 4 → E)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (ht : 0 < t) (i j : Fin 4) :
    (∫ ξ, spectralHeat s
      (Uniform.density (Source.vertex centers hG hM hR i)
        (Source.vertex centers hG hM hR j)) (ξ,t)) =
      ∫ p, spatialHeat G M R centers s (p,t) ∂Coulomb.pairMeasure R centers i j := by
  let u := Source.vertexRaw G M R centers i
  let v := Source.vertexRaw G M R centers j
  have hu := FourierReturn.vertexRaw_integrable centers hG hM hR i
  have hv := FourierReturn.vertexRaw_integrable centers hG hM hR j
  have hF : (∫ ξ, spectralHeat s
      (Uniform.density (Source.vertex centers hG hM hR i)
        (Source.vertex centers hG hM hR j)) (ξ,t)) =
      (Real.exp (-(s^2)*t):ℂ) *
        ∫ ξ, star (𝓕 v ξ) * 𝓕 u ξ * Gaussian.multiplier t ξ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [fourierRaw_ae centers hG hM hR i,
      fourierRaw_ae centers hG hM hR j] with ξ hi hj
    change (inner ℂ (Kernel.fourier (Source.vertex centers hG hM hR j) ξ)
      (Kernel.fourier (Source.vertex centers hG hM hR i) ξ) *
      (Real.exp (-(kinetic ξ+s^2)*t) : ℂ) =
        (Real.exp (-(s^2)*t):ℂ) *
          (star (𝓕 v ξ) * 𝓕 u ξ * Gaussian.multiplier t ξ))
    simp only [RCLike.inner_apply', hi, hj]
    rw [Gaussian.multiplier_explicit, ← Complex.ofReal_exp]
    have he : -(kinetic ξ+s^2)*t = -(s^2)*t + -4*Real.pi^2*t*‖ξ‖^2 := by
      unfold kinetic
      ring
    rw [he, Real.exp_add, Complex.ofReal_mul]
    dsimp only [u,v]
    simp only [starRingEnd_apply]
    ring
  rw [hF, Gaussian.heat_pairing ht hu hv]
  rw [integral_integral_symm (Gaussian.spatial_integrable ht hu hv)]
  change (Real.exp (-(s^2)*t):ℂ) *
    (∫ p : E × E, star (v p.2) * u p.1 * Gaussian.heatKernel t (p.2-p.1)) = _
  rw [show (fun p : E × E => star (v p.2) * u p.1 * Gaussian.heatKernel t (p.2-p.1)) =
    (Metric.ball (centers i) R ×ˢ Metric.ball (centers j) R).indicator
      (fun p => coefficient G M R centers p * Gaussian.heatKernel t (p.1-p.2)) from
        raw_pair_heat_indicator centers hR i j t]
  rw [integral_indicator (measurableSet_ball.prod measurableSet_ball),
    Measure.volume_eq_prod E E, ← Measure.prod_restrict]
  change (Real.exp (-(s^2)*t):ℂ) *
    (∫ p, coefficient G M R centers p * Gaussian.heatKernel t (p.1-p.2)
      ∂Coulomb.pairMeasure R centers i j) = _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with p
  simp only [spatialHeat, Gaussian.heatKernel, dist_eq_norm,
    show -(3/2:ℝ) = (-3/2:ℝ) by ring]
  have he : Real.exp (-(s^2)*t) *
      ((4*Real.pi*t)^(-3/2:ℝ) * Real.exp (-‖p.1-p.2‖^2/(4*t))) =
      (4*Real.pi*t)^(-3/2:ℝ) *
        Real.exp (-(s^2)*t-‖p.1-p.2‖^2/(4*t)) := by
    conv_rhs => rw [sub_eq_add_neg, Real.exp_add]
    ring
  simpa only [Complex.ofReal_mul, mul_assoc, mul_left_comm, mul_comm] using
    congrArg (fun r : ℝ => coefficient G M R centers p * (r:ℂ)) he

/-- Exact positive-real physical source return. No representation/integral
equality is a supplied hypothesis. All three Fubini uses have earned budgets. -/
theorem actual_positive_ray {G M R s : ℝ} (centers : Fin 4 → E)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hs : 0 < s) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) :
    (∫ ξ, Uniform.density (Source.vertex centers hG hM hR i)
      (Source.vertex centers hG hM hR j) ξ /
        ((kinetic ξ:ℂ)+(s:ℂ)^2)) =
      ∫ p, (Coulomb.coulombKernel G M R centers p : ℂ) *
        Complex.exp (-(s:ℂ)*(dist p.1 p.2:ℂ))
        ∂Coulomb.pairMeasure R centers i j := by
  rw [spectralHeat_return hs (Uniform.density_integrable _ _)]
  have hspace := spatialHeat_integrable centers hG hM hR hs i j hsep
  calc
    _ = ∫ t, ∫ p, spatialHeat G M R centers s (p,t)
        ∂Coulomb.pairMeasure R centers i j ∂timeMeasure := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact actual_heat_pairing centers hG hM hR ht i j
    _ = ∫ p, ∫ t, spatialHeat G M R centers s (p,t) ∂timeMeasure
        ∂Coulomb.pairMeasure R centers i j :=
      (integral_integral_swap (f := fun (p : E × E) (t : ℝ) =>
        spatialHeat G M R centers s (p,t)) hspace).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [Coulomb.pairMeasure_ae_ball R centers i j] with p hp
      exact spatialHeat_time_return centers hs
        ((sub_pos.mpr hsep).trans_le
          (Coulomb.ball_pair_distance centers i j hp.1 hp.2).1)

end SixBirdsQGGR.Literature.HelmholtzCoordinateReturn.PositiveRay

/-! Final proposed composition: the actual positive-ray identity is proved by
the Gaussian/Laplace child. No representation identity remains a hypothesis.
UNQUALIFIED until ROOT checks the assembled original source return. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexInnerProductSpace

namespace SixBirdsQGGR.Literature.HelmholtzCoordinateReturn
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.CompleteStationaryExchange

theorem sphere_positive_ray {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) {s : ℝ} (hs : 0 < s) :
    sphereSpectral G M R centers hG hM hR i j (s : ℂ) =
      sphereCoordinate G M R centers i j (s : ℂ) := by
  unfold sphereSpectral spectral sphereCoordinate coordinate
  convert PositiveRay.actual_positive_ray centers hG hM hR hs i j hsep using 1
  apply integral_congr_ae
  filter_upwards [] with xi
  have he : (2*Real.pi)^2*‖xi‖^2 = PositiveRay.kinetic xi := by
    unfold PositiveRay.kinetic
    ring
  rw [he]
  rfl

/-- Actual spectral-to-spatial source response, at every real q and positive
epsilon, on the original sharp sphere vertices and normalized pair measure. -/
theorem actual_helmholtz {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) (gamma q : ℝ)
    {eps : ℝ} (heps : 0 < eps) :
    Uniform.response gamma eps
      (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) q =
      sphereCoordinate G M R centers i j (upperRoot (gamma^2-q^2) eps) := by
  calc
    _ = sphereSpectral G M R centers hG hM hR i j
        (upperRoot (gamma^2-q^2) eps) := by
      exact (sphereSpectral_prescription centers hG hM hR i j gamma q heps).symm
    _ = _ := sphere_eq_of_positive_ray centers hG hM hR i j hsep
      (fun s hs => sphere_positive_ray centers hG hM hR i j hsep hs)
      (upperRoot_re_pos (gamma^2-q^2) heps)

/-- The literal +i epsilon source threshold returns to the SAME positive
coordinate Coulomb coefficient, including actual potential and 1/V factor. -/
theorem actual_threshold_coulomb {G M R : ℝ} (centers : Fin 4 → Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i j : Fin 4)
    (hsep : 2*R < dist (centers i) (centers j)) (gamma : ℝ) :
    Tendsto (fun eps => Uniform.response gamma eps
      (Source.vertex centers hG hM hR i) (Source.vertex centers hG hM hR j) gamma)
      (𝓝[>] (0:ℝ)) (𝓝 (Coulomb.J G M R centers i j : ℂ)) := by
  apply (sphereCoordinate_tendsto_J centers hG hM hR i j hsep).congr'
  filter_upwards [self_mem_nhdsWithin] with eps heps
  simpa only [sub_self] using (actual_helmholtz centers hG hM hR i j hsep gamma gamma heps).symm

/-- Exact return to the finite-window source comparison. BOTH the literal
source limit and its actual spatial threshold are derived on the same family.
This audits that transformation under its declared stationary source premise;
it is not a claim about the full interacting normalized output. -/
theorem actual_family_literal_return (N : ℕ) {K : ℝ} (hK : 1000 ≤ K)
    (i j : Fin 4) (hij : i ≠ j) (zeta : ℂ) (hzeta : ‖zeta‖=1) :
    let hp := Counterexample.family_positive N hK
    let centers := Counterexample.familyCenters N K
    let u := Source.vertex centers (by norm_num : (0:ℝ)<1) hp.2.1 hp.2.2.1 i
    let v := Source.vertex centers (by norm_num : (0:ℝ)<1) hp.2.1 hp.2.2.1 j
    let gamma := Counterexample.familyGamma N K
    let L := Counterexample.familyDuration N K
    let J := Coulomb.J 1 (Counterexample.familyMass N K)
      (Counterexample.familyRadius N K) centers i j
    ∃ I : ℂ,
      Tendsto (fun eps => Uniform.literalFrequencySquare gamma L eps u v)
        (𝓝[>] (0:ℝ)) (𝓝 I) ∧
      Tendsto (fun eps => Uniform.response gamma eps u v gamma)
        (𝓝[>] (0:ℝ)) (𝓝 (J:ℂ)) ∧
      0 < J ∧ 1-162/K^3 ≤ ‖I-zeta*((L*J:ℝ):ℂ)‖/(L*J) := by
  dsimp only
  have hp := Counterexample.family_positive N hK
  obtain ⟨I,hI,hJ,he⟩ := Counterexample.actual_family_source_counterexample N hK i j hij zeta hzeta
  refine ⟨I,?_,?_,hJ,he⟩
  · apply hI.congr'
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    exact (Uniform.literalFrequencySquare_eq_sourceAmplitude hp.1 heps
      (Counterexample.familyDuration N K)
      (Source.vertex (Counterexample.familyCenters N K) (by norm_num : (0:ℝ)<1)
        hp.2.1 hp.2.2.1 i)
      (Source.vertex (Counterexample.familyCenters N K) (by norm_num : (0:ℝ)<1)
        hp.2.1 hp.2.2.1 j)).symm
  · exact actual_threshold_coulomb (Counterexample.familyCenters N K)
      (by norm_num : (0:ℝ)<1) hp.2.1 hp.2.2.1 i j
      (Counterexample.family_separated N hK i j hij) (Counterexample.familyGamma N K)

end SixBirdsQGGR.Literature.HelmholtzCoordinateReturn
end

end
end
