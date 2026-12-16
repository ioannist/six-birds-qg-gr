import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import SixBirdsQGGR.Literature.ActualPhysicalFourierState
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! SOURCE CANDIDATE ONLY. ROOT owns compilation and qualification.
This file does NOT claim sharp-packet energy divergence. It constructs the
actual finite heat-energy integrand and attempts the direct oriented-ball
Fourier slicing bridge. The single remaining target estimate is stated in
DERIVATION.md, and is deliberately not supplied as an axiom or hypothesis of
an alleged actual energy-divergence theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace SixBirdsQGGR.Literature.ActualSharpEnergyReturn
open ActualPhysicalSourceKernel ActualPhysicalFourierState
open FiniteTimeScalarAdapter

abbrev Space := ActualPhysicalSourceKernel.Space

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev RawPlane := Fin 2 → ℝ

def heatWeight (mu eps : ℝ) (k : Space) : ℝ :=
  omega 1 mu k * Real.exp (-2*eps*(‖k‖^2+mu^2))

def heatEnergy (mu R : ℝ) (X : Space) (eps : ℝ) : ℝ :=
  ∫ k, heatWeight mu eps k * ‖physicalPacket R X k‖^2 ∂momentumMeasure

theorem heat_weight_nonneg (mu eps : ℝ) (k : Space) :
    0 ≤ heatWeight mu eps k := by
  unfold heatWeight omega
  positivity

theorem heat_weight_continuous (mu eps : ℝ) : Continuous (heatWeight mu eps) := by
  unfold heatWeight omega
  fun_prop

/-- An independent Gaussian multiplier bound. It uses no packet asymptotic. -/
theorem heat_weight_bound {eps : ℝ} (heps : 0 < eps) (mu : ℝ) (k : Space) :
    heatWeight mu eps k ≤ 1 + (2*eps)⁻¹ := by
  let w := omega 1 mu k
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w^2 = ‖k‖^2+mu^2 := by
    dsimp [w,omega]
    simpa only [one_pow,one_mul] using
      (Real.sq_sqrt (show 0 ≤ (1:ℝ)^2*‖k‖^2+mu^2 by positivity))
  have hscalar : w ≤ w^2+1 := by nlinarith [sq_nonneg (w-1)]
  have hexp : Real.exp (-(2*eps*w^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hxe : (2*eps*w^2)*Real.exp (-(2*eps*w^2)) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans
      (Real.exp_le_one_iff.mpr (by norm_num))
  have hinv : (2*eps)*(2*eps)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hquad : w^2*Real.exp (-(2*eps*w^2)) ≤ (2*eps)⁻¹ := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2*eps by positivity)).mp
    calc
      (2*eps)*(w^2*Real.exp (-(2*eps*w^2))) =
          (2*eps*w^2)*Real.exp (-(2*eps*w^2)) := by ring
      _ ≤ 1 := hxe
      _ = (2*eps)*(2*eps)⁻¹ := hinv.symm
  have hfirst := mul_le_mul_of_nonneg_right hscalar
    (Real.exp_pos (-(2*eps*w^2))).le
  change w*Real.exp (-2*eps*(‖k‖^2+mu^2)) ≤ _
  rw [← hw2]
  have heq : -2*eps*w^2 = -(2*eps*w^2) := by ring
  rw [heq]
  nlinarith

/-- Actual Haar-L2 vectors, including the ORIGINAL sharp packet, have finite
heat-energy for every positive heat time. No frequency cutoff is introduced. -/
theorem heat_energy_integrable {eps : ℝ} (heps : 0 < eps) (mu : ℝ)
    (f : OneParticle) :
    Integrable (fun k => heatWeight mu eps k*‖f k‖^2) momentumMeasure := by
  have hd : Integrable (fun k => ‖f k‖^2) momentumMeasure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  apply (hd.const_mul (1+(2*eps)⁻¹)).mono'
  · exact (heat_weight_continuous mu eps).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).norm.pow 2)
  · exact ae_of_all _ fun k => by
      rw [Real.norm_of_nonneg (mul_nonneg (heat_weight_nonneg mu eps k) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (heat_weight_bound heps mu k) (sq_nonneg _)

theorem physical_packet_heat_energy_integrable {eps : ℝ} (heps : 0 < eps)
    (mu R : ℝ) (X : Space) :
    Integrable (fun k => heatWeight mu eps k*‖physicalPacket R X k‖^2)
      momentumMeasure := heat_energy_integrable heps mu (physicalPacket R X)

theorem heat_energy_eq_literal (mu R : ℝ) (X : Space) (eps : ℝ) :
    heatEnergy mu R X eps =
      ∫ k, heatWeight mu eps k*‖sharpPacketIntegral R X k‖^2 ∂momentumMeasure := by
  apply integral_congr_ae
  filter_upwards [physical_packet_integral_ae R X] with k hk
  rw [hk]

/-! Direct spherical-transform route: rotation and exact disk slices. -/

def ballIntegrand (R : ℝ) (k x : Space) : ℂ :=
  if ‖x‖ < R then phase (-inner ℝ k x) else 0

def ballIntegral (R : ℝ) (k : Space) : ℂ := ∫ x, ballIntegrand R k x

theorem ball_integrand_integrable (R : ℝ) (k : Space) :
    Integrable (ballIntegrand R k) volume := by
  have hc : Continuous (fun x : Space => phase (-inner ℝ k x)) :=
    phase_continuous.comp (by fun_prop)
  have hi : IntegrableOn (fun x : Space => phase (-inner ℝ k x))
      (Metric.closedBall (0:Space) R) (volume : Measure Space) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall (0:Space) R) hc.continuousOn
  have hb := hi.mono_set (Metric.ball_subset_closedBall :
    Metric.ball (0:Space) R ⊆ Metric.closedBall 0 R)
  have heq : ballIntegrand R k = (Metric.ball (0:Space) R).indicator
      (fun x => phase (-inner ℝ k x)) := by
    funext x
    change (if ‖x‖ < R then phase (-inner ℝ k x) else 0) = _
    by_cases hx : ‖x‖ < R
    · have hm : x ∈ Metric.ball (0:Space) R := by
        simpa only [Metric.mem_ball,dist_zero_right] using hx
      rw [if_pos hx,Set.indicator_of_mem hm]
    · have hm : x ∉ Metric.ball (0:Space) R := by
        simpa only [Metric.mem_ball,dist_zero_right] using hx
      rw [if_neg hx,Set.indicator_of_notMem hm]
  rw [heq]
  exact hb.integrable_indicator measurableSet_ball

theorem ball_integral_isometry (R : ℝ) (k : Space) (e : Space ≃ₗᵢ[ℝ] Space) :
    ballIntegral R k = ballIntegral R (e k) := by
  calc
    ballIntegral R k = ∫ x, ballIntegrand R (e k) (e x) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp only [ballIntegrand,e.norm_map,e.inner_map_map]
    _ = ballIntegral R (e k) :=
      e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding _

def axisFrequency (r : ℝ) : Space := EuclideanSpace.single 0 r

/-- Householder reflection supplies the ACTUAL rotation for each momentum,
including zero. Thus the angular step is a theorem, not spherical-FT input. -/
theorem ball_integral_axis (R : ℝ) (k : Space) :
    ballIntegral R k = ballIntegral R (axisFrequency ‖k‖) := by
  let e : Space ≃ₗᵢ[ℝ] Space :=
    (ℝ ∙ (k-axisFrequency ‖k‖))ᗮ.reflection
  have hn : ‖k‖ = ‖axisFrequency ‖k‖‖ := by
    simp only [axisFrequency,EuclideanSpace.norm_single,Real.norm_of_nonneg (norm_nonneg k)]
  have he : e k = axisFrequency ‖k‖ := Submodule.reflection_sub hn
  simpa only [he] using ball_integral_isometry R k e

def joinRaw (z : ℝ) (y : RawPlane) : Space := WithLp.toLp 2 (Fin.cons z y)

theorem join_raw_norm_sq (z : ℝ) (y : RawPlane) :
    ‖joinRaw z y‖^2 = z^2+‖(WithLp.toLp 2 y : Plane)‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,joinRaw,
    PiLp.toLp_apply,Fin.cons_zero,Fin.cons_succ,Real.norm_eq_abs,sq_abs]

theorem join_raw_zero (z : ℝ) (y : RawPlane) : joinRaw z y 0 = z := rfl

def splitCoordinates : Space ≃ᵐ ℝ × RawPlane :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

theorem split_coordinates_preserving : MeasurePreserving splitCoordinates :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin 3))

theorem split_inverse (z : ℝ) (y : RawPlane) :
    splitCoordinates.symm (z,y) = joinRaw z y := by
  ext i
  fin_cases i <;> rfl

/-- Exact radius of the planar section; no disk-volume or angular factor is
supplied as a hypothesis. -/
theorem join_mem_ball_iff {R z : ℝ} (hR : 0 < R) (hz : |z| < R) (y : RawPlane) :
    ‖joinRaw z y‖ < R ↔ ‖(WithLp.toLp 2 y : Plane)‖ < Real.sqrt (R^2-z^2) := by
  rw [← sq_lt_sq₀ (norm_nonneg (joinRaw z y)) hR.le,
    join_raw_norm_sq,Real.lt_sqrt (norm_nonneg _)]
  constructor <;> intro h <;> nlinarith

theorem join_not_mem_ball {R z : ℝ} (hR : 0 < R) (hz : ¬ |z| < R) (y : RawPlane) :
    ¬ ‖joinRaw z y‖ < R := by
  intro h
  have hsq := (sq_lt_sq₀ (norm_nonneg (joinRaw z y)) hR.le).mpr h
  have hzsq := (sq_le_sq₀ hR.le (abs_nonneg z)).mpr (le_of_not_gt hz)
  rw [sq_abs] at hzsq
  rw [join_raw_norm_sq] at hsq
  nlinarith [sq_nonneg ‖(WithLp.toLp 2 y : Plane)‖]

theorem disk_section_area {R z : ℝ} (hR : 0 < R) (hz : |z| < R) :
    volume.real (Metric.ball (0 : Plane) (Real.sqrt (R^2-z^2))) =
      Real.pi*(R^2-z^2) := by
  have hzsq := (sq_lt_sq₀ (abs_nonneg z) hR.le).mpr hz
  rw [sq_abs] at hzsq
  rw [measureReal_def,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal Real.pi_pos.le,Real.sq_sqrt (by linarith : 0 ≤ R^2-z^2)]
  ring

def sliceIntegral (R r : ℝ) : ℂ :=
  ∫ z : ℝ, if |z| < R then
    ((Real.pi*(R^2-z^2):ℝ):ℂ)*phase (-r*z) else 0

/-- Fubini's actual inner slice, with the exact pi normalization. -/
theorem inner_ball_slice {R : ℝ} (hR : 0 < R) (r z : ℝ) :
    (∫ y : RawPlane, ballIntegrand R (axisFrequency r) (joinRaw z y)) =
      if |z| < R then ((Real.pi*(R^2-z^2):ℝ):ℂ)*phase (-r*z) else 0 := by
  by_cases hz : |z| < R
  · rw [if_pos hz]
    calc
      _ = ∫ y : RawPlane,
          (Metric.ball (0:Plane) (Real.sqrt (R^2-z^2))).indicator
            (fun _ => phase (-r*z)) (WithLp.toLp 2 y) := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          change ballIntegrand R (axisFrequency r) (joinRaw z y) =
            (Metric.ball (0:Plane) (Real.sqrt (R^2-z^2))).indicator
              (fun _ => phase (-r*z)) (WithLp.toLp 2 y)
          delta ballIntegrand
          rw [show inner ℝ (axisFrequency r) (joinRaw z y) = r*z by
            simp only [axisFrequency,EuclideanSpace.inner_single_left,conj_trivial,join_raw_zero]]
          by_cases hy : ‖(WithLp.toLp 2 y : Plane)‖ < Real.sqrt (R^2-z^2)
          · have hm : WithLp.toLp 2 y ∈ Metric.ball (0:Plane) (Real.sqrt (R^2-z^2)) := by
              simpa only [Metric.mem_ball,dist_zero_right] using hy
            have hj : ‖joinRaw z y‖ < R := (join_mem_ball_iff hR hz y).mpr hy
            rw [if_pos hj,Set.indicator_of_mem hm,neg_mul]
          · have hm : WithLp.toLp 2 y ∉ Metric.ball (0:Plane) (Real.sqrt (R^2-z^2)) := by
              simpa only [Metric.mem_ball,dist_zero_right] using hy
            have hj : ¬ ‖joinRaw z y‖ < R := by
              intro h
              exact hy ((join_mem_ball_iff hR hz y).mp h)
            rw [if_neg hj,Set.indicator_of_notMem hm]
      _ = ∫ y : Plane,
          (Metric.ball (0:Plane) (Real.sqrt (R^2-z^2))).indicator
            (fun _ => phase (-r*z)) y :=
        (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
          (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding _
      _ = _ := by
        rw [integral_indicator_const _ measurableSet_ball,disk_section_area hR hz]
        simp only [Complex.real_smul,smul_eq_mul]
  · rw [if_neg hz]
    have he : (fun y : RawPlane => ballIntegrand R (axisFrequency r) (joinRaw z y)) =
        (fun _ => (0:ℂ)) := by
      funext y
      exact if_neg (join_not_mem_ball hR hz y)
    rw [he,integral_zero]

/-- Direct oriented-ball slicing, before any one-dimensional oscillatory
estimate. This is an equality about the literal original ball integral. -/
theorem ball_integral_eq_slice {R : ℝ} (hR : 0 < R) (k : Space) :
    ballIntegral R k = sliceIntegral R ‖k‖ := by
  rw [ball_integral_axis]
  let e := splitCoordinates.symm
  have hp : MeasurePreserving e :=
    MeasurePreserving.symm splitCoordinates split_coordinates_preserving
  have hi : Integrable (fun p : ℝ × RawPlane =>
      ballIntegrand R (axisFrequency ‖k‖) (e p)) volume :=
    (hp.integrable_comp_emb e.measurableEmbedding).mpr
      (ball_integrand_integrable R (axisFrequency ‖k‖))
  calc
    _ = ∫ p : ℝ × RawPlane, ballIntegrand R (axisFrequency ‖k‖) (e p) :=
      (hp.integral_comp' _).symm
    _ = ∫ z : ℝ, ∫ y : RawPlane,
        ballIntegrand R (axisFrequency ‖k‖) (joinRaw z y) := by
      rw [MeasureTheory.Measure.volume_eq_prod ℝ RawPlane] at hi ⊢
      rw [integral_prod _ hi]
      simp only [e,split_inverse]
    _ = sliceIntegral R ‖k‖ := by
      apply integral_congr_ae
      exact ae_of_all _ (inner_ball_slice hR ‖k‖)

/-- Exact original source translation and normalization. -/
theorem sharp_integral_eq_ball (R : ℝ) (X k : Space) :
    sharpPacketIntegral R X k =
      phase (-inner ℝ k X)*(1/(Real.sqrt (Source.ballVolume R):ℂ))*ballIntegral R k := by
  have ht := ActualFreeSourceSymmetry.packet_transform_translate R X (toFrequency k)
  have hf (Y : Space) : ActualFreeSourceSymmetry.packetTransform R Y (toFrequency k) =
      sharpPacketIntegral R Y k := ordinary_fourier_rescale (Source.packetRaw R Y) k
  rw [hf X,hf 0] at ht
  have hw : ActualFreeSourceSymmetry.packetWave (toFrequency k) X =
      phase (-inner ℝ k X) := fourier_phase_rescale k X
  rw [hw] at ht
  rw [ht]
  have hz : sharpPacketIntegral R 0 k =
      (1/(Real.sqrt (Source.ballVolume R):ℂ))*ballIntegral R k := by
    rw [sharp_packet_integral_literal,ballIntegral,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change phase (-inner ℝ k x) * (Metric.ball (0:Space) R).indicator
        (fun _ => 1/(Real.sqrt (Source.ballVolume R):ℂ)) x =
          (1/(Real.sqrt (Source.ballVolume R):ℂ))*ballIntegrand R k x
      by_cases hx : ‖x‖ < R
      · have hm : x ∈ Metric.ball (0:Space) R := by
          simpa only [Metric.mem_ball,dist_zero_right] using hx
        rw [Set.indicator_of_mem hm]
        change phase (-inner ℝ k x)*(1/(Real.sqrt (Source.ballVolume R):ℂ)) =
          (1/(Real.sqrt (Source.ballVolume R):ℂ))*(if ‖x‖ < R then phase (-inner ℝ k x) else 0)
        rw [if_pos hx]
        ring
      · have hm : x ∉ Metric.ball (0:Space) R := by
          simpa only [Metric.mem_ball,dist_zero_right] using hx
        rw [Set.indicator_of_notMem hm]
        change phase (-inner ℝ k x)*0 =
          (1/(Real.sqrt (Source.ballVolume R):ℂ))*(if ‖x‖ < R then phase (-inner ℝ k x) else 0)
        rw [if_neg hx,mul_zero,mul_zero]
  rw [hz]
  ring

theorem physical_packet_slice_ae {R : ℝ} (hR : 0 < R) (X : Space) :
    (physicalPacket R X : Space → ℂ) =ᵐ[momentumMeasure]
      fun k => phase (-inner ℝ k X)*(1/(Real.sqrt (Source.ballVolume R):ℂ))*
        sliceIntegral R ‖k‖ := by
  filter_upwards [physical_packet_integral_ae R X] with k hk
  rw [hk,sharp_integral_eq_ball,ball_integral_eq_slice hR]

end SixBirdsQGGR.Literature.ActualSharpEnergyReturn
end

/-! SOURCE FRAGMENT. ROOT joins this after ActualSharpEnergyCandidate.lean
in the SAME source owner. No helper-object cycle and no compiler invocation.
Required extra imports, placed at the top of that owner's source:
  Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
  Mathlib.Analysis.SpecialFunctions.Integrals.Basic
  Mathlib.MeasureTheory.Constructions.HaarToSphere
  Mathlib.Analysis.SpecificLimits.Basic
  Mathlib.MeasureTheory.Integral.Lebesgue.Add
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace SixBirdsQGGR.Literature.ActualSharpEnergyReturn
open ActualPhysicalSourceKernel ActualPhysicalFourierState
open FiniteTimeScalarAdapter

def cosinePrimitive (R r z : ℝ) : ℝ :=
  (R^2-z^2)*Real.sin (r*z)/r - 2*z*Real.cos (r*z)/r^2 +
    2*Real.sin (r*z)/r^3

def sinePrimitive (R r z : ℝ) : ℝ :=
  -(R^2-z^2)*Real.cos (r*z)/r - 2*z*Real.sin (r*z)/r^2 -
    2*Real.cos (r*z)/r^3

theorem cosine_primitive_derivative (R : ℝ) {r : ℝ} (hr : r ≠ 0) (z : ℝ) :
    HasDerivAt (cosinePrimitive R r) ((R^2-z^2)*Real.cos (r*z)) z := by
  have hp := (hasDerivAt_const z (R^2)).sub ((hasDerivAt_id z).pow 2)
  have ha := (hasDerivAt_id z).const_mul r
  have hs := ha.sin
  have hc := ha.cos
  have hz := (hasDerivAt_id z).const_mul (2:ℝ)
  convert (((hp.mul hs).div_const r).sub ((hz.mul hc).div_const (r^2))).add
    ((hs.const_mul 2).div_const (r^3)) using 1 <;>
    dsimp [cosinePrimitive] <;> field_simp [hr] <;> ring

theorem sine_primitive_derivative (R : ℝ) {r : ℝ} (hr : r ≠ 0) (z : ℝ) :
    HasDerivAt (sinePrimitive R r) ((R^2-z^2)*Real.sin (r*z)) z := by
  have hp := (hasDerivAt_const z (R^2)).sub ((hasDerivAt_id z).pow 2)
  have ha := (hasDerivAt_id z).const_mul r
  have hs := ha.sin
  have hc := ha.cos
  have hz := (hasDerivAt_id z).const_mul (2:ℝ)
  convert ((((hp.neg.mul hc).div_const r).sub ((hz.mul hs).div_const (r^2))).sub
    ((hc.const_mul 2).div_const (r^3))) using 1 <;>
    dsimp [sinePrimitive] <;> field_simp [hr] <;> ring

theorem cosine_ball_integral (R : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (∫ z in -R..R, (R^2-z^2)*Real.cos (r*z)) =
      4*(Real.sin (r*R)-r*R*Real.cos (r*R))/r^3 := by
  have hi : IntervalIntegrable (fun z : ℝ => (R^2-z^2)*Real.cos (r*z)) volume (-R) R :=
    (by fun_prop : Continuous (fun z : ℝ => (R^2-z^2)*Real.cos (r*z))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => cosine_primitive_derivative R hr z) hi]
  simp only [cosinePrimitive,mul_neg,Real.sin_neg,Real.cos_neg,neg_sq]
  field_simp [hr] <;> ring

theorem sine_ball_integral (R : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (∫ z in -R..R, (R^2-z^2)*Real.sin (r*z)) = 0 := by
  have hi : IntervalIntegrable (fun z : ℝ => (R^2-z^2)*Real.sin (r*z)) volume (-R) R :=
    (by fun_prop : Continuous (fun z : ℝ => (R^2-z^2)*Real.sin (r*z))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => sine_primitive_derivative R hr z) hi]
  simp only [sinePrimitive,mul_neg,Real.sin_neg,Real.cos_neg,neg_sq]
  ring

theorem phase_negative_cos_sin (r z : ℝ) :
    phase (-r*z) = (Real.cos (r*z):ℂ)-(Real.sin (r*z):ℂ)*Complex.I := by
  rw [show -r*z = -(r*z) by ring]
  change Complex.exp (((-(r*z):ℝ):ℂ)*Complex.I) = _
  rw [Complex.exp_mul_I]
  simp only [Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos,← Complex.ofReal_sin]
  ring

theorem slice_integral_interval {R : ℝ} (hR : 0 < R) (r : ℝ) :
    sliceIntegral R r =
      ∫ z in -R..R, ((Real.pi*(R^2-z^2):ℝ):ℂ)*phase (-r*z) := by
  have hs : {z : ℝ | |z| < R} = Ioo (-R) R := by ext z; simp only [mem_setOf_eq,mem_Ioo,abs_lt]
  unfold sliceIntegral
  change (∫ z, {z : ℝ | |z| < R}.indicator
    (fun z => ((Real.pi*(R^2-z^2):ℝ):ℂ)*phase (-r*z)) z) = _
  rw [hs,integral_indicator measurableSet_Ioo,
    intervalIntegral.integral_of_le (by linarith : -R ≤ R),integral_Ioc_eq_integral_Ioo]

/-- Closed spherical Fourier coefficient, DERIVED from the actual slice.
There is no spherical transform input premise. -/
theorem slice_integral_closed {R : ℝ} (hR : 0 < R) {r : ℝ} (hr : r ≠ 0) :
    sliceIntegral R r =
      ((4*Real.pi*(Real.sin (r*R)-r*R*Real.cos (r*R))/r^3 : ℝ):ℂ) := by
  rw [slice_integral_interval hR]
  have he : (fun z : ℝ => ((Real.pi*(R^2-z^2):ℝ):ℂ)*phase (-r*z)) =
      fun z => (Real.pi:ℂ)*(((R^2-z^2)*Real.cos (r*z):ℝ):ℂ)-
        (Real.pi:ℂ)*(((R^2-z^2)*Real.sin (r*z):ℝ):ℂ)*Complex.I := by
    funext z
    rw [phase_negative_cos_sin]
    push_cast
    ring
  have hcI : IntervalIntegrable (fun z : ℝ =>
      (Real.pi:ℂ)*(((R^2-z^2)*Real.cos (r*z):ℝ):ℂ)) volume (-R) R :=
    (show Continuous (fun z : ℝ =>
      (Real.pi:ℂ)*(((R^2-z^2)*Real.cos (r*z):ℝ):ℂ)) from by fun_prop).intervalIntegrable (-R) R
  have hsI : IntervalIntegrable (fun z : ℝ =>
      (Real.pi:ℂ)*(((R^2-z^2)*Real.sin (r*z):ℝ):ℂ)*Complex.I) volume (-R) R :=
    (show Continuous (fun z : ℝ =>
      (Real.pi:ℂ)*(((R^2-z^2)*Real.sin (r*z):ℝ):ℂ)*Complex.I) from by fun_prop).intervalIntegrable (-R) R
  rw [he,intervalIntegral.integral_sub hcI hsI,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal,cosine_ball_integral R hr,sine_ball_integral R hr]
  push_cast
  ring

theorem sharp_integral_closed {R : ℝ} (hR : 0 < R) (X : Space) {k : Space} (hk : k ≠ 0) :
    sharpPacketIntegral R X k = phase (-inner ℝ k X)*
      ((4*Real.pi/Real.sqrt (Source.ballVolume R)*
        (Real.sin (‖k‖*R)-‖k‖*R*Real.cos (‖k‖*R))/‖k‖^3 : ℝ):ℂ) := by
  rw [sharp_integral_eq_ball,ball_integral_eq_slice hR,
    slice_integral_closed hR (norm_ne_zero_iff.mpr hk)]
  push_cast
  ring

def sharpAmplitude (R r : ℝ) : ℝ := Real.sin (r*R)-r*R*Real.cos (r*R)

theorem physical_packet_norm_sq_closed_ae {R : ℝ} (hR : 0 < R) (X : Space) :
    (fun k : Space => ‖physicalPacket R X k‖^2) =ᵐ[momentumMeasure]
      fun k => (4*Real.pi/Real.sqrt (Source.ballVolume R))^2*
        (sharpAmplitude R ‖k‖)^2/‖k‖^6 := by
  have hz : ∀ᵐ k ∂momentumMeasure, k ≠ (0:Space) := by
    unfold momentumMeasure
    exact Measure.ae_smul_measure (ae_iff.mpr (by simp)) _
  filter_upwards [physical_packet_integral_ae R X,hz] with k hk hkn
  rw [hk,sharp_integral_closed hR X hkn,norm_mul,norm_phase,one_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  unfold sharpAmplitude
  field_simp [(norm_ne_zero_iff.mpr hkn)] <;> ring

/-! A differential lower barrier replaces an extra oscillatory-integral
library. Its endpoint constants are exactly the accepted logarithmic bound. -/

def energyBarrier (R r : ℝ) : ℝ :=
  R^2/4*Real.log r + R*(Real.sin (2*R*r)+1)/(8*r) + 1/(2*r^2)

def barrierSlope (R r : ℝ) : ℝ :=
  R^2/2*Real.cos (R*r)^2/r - 1/r^3 -
    R*(Real.sin (2*R*r)+1)/(8*r^2)

theorem energy_barrier_derivative (R : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (energyBarrier R) (barrierSlope R r) r := by
  have hl := (Real.hasDerivAt_log hr).const_mul (R^2/4)
  have ha := (hasDerivAt_id r).const_mul (2*R)
  have hs := (ha.sin.add_const 1).const_mul R
  have hd := (hasDerivAt_id r).const_mul (8:ℝ)
  have hlast := (hasDerivAt_const r (1:ℝ)).div
    (((hasDerivAt_id r).pow 2).const_mul (2:ℝ)) (by positivity : 2*r^2 ≠ 0)
  convert (hl.add (hs.div hd (by exact mul_ne_zero (by norm_num) hr))).add hlast using 1
  simp only [barrierSlope,id_eq,Pi.pow_apply,one_mul,mul_one,Nat.cast_ofNat,
    pow_one,Nat.reduceSub,zero_mul,sub_zero]
  have harg : 2*R*r = 2*(R*r) := by ring
  rw [harg,Real.cos_two_mul]
  field_simp [hr] <;> ring

theorem barrier_slope_lower {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) :
    barrierSlope R r ≤ (sharpAmplitude R r)^2/r^3 := by
  have hsin : 0 ≤ Real.sin (2*R*r)+1 := by linarith [Real.neg_one_le_sin (2*R*r)]
  have hdrop : 0 ≤ R*(Real.sin (2*R*r)+1)/(8*r^2) := by positivity
  have htrig := Real.sin_sq_add_cos_sq (r*R)
  have hsquare := sq_nonneg (r*R*Real.cos (r*R)-2*Real.sin (r*R))
  have hq : (r*R)^2*Real.cos (r*R)^2/2-1 ≤ (sharpAmplitude R r)^2 := by
    unfold sharpAmplitude
    nlinarith [sq_nonneg (Real.cos (r*R))]
  have hdiv := div_le_div_of_nonneg_right hq (pow_pos hr 3).le
  have heq : ((r*R)^2*Real.cos (r*R)^2/2-1)/r^3 =
      R^2/2*Real.cos (R*r)^2/r-1/r^3 := by
    rw [mul_comm R r]
    field_simp [hr.ne'] <;> ring
  rw [heq] at hdiv
  unfold barrierSlope
  linarith

theorem barrier_endpoint_lower {R a b : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hb : 0 < b) :
    R^2/4*Real.log (b/a)-R/(4*a)-1/(2*a^2) ≤
      energyBarrier R b-energyBarrier R a := by
  have hsb : 0 ≤ Real.sin (2*R*b)+1 := by linarith [Real.neg_one_le_sin (2*R*b)]
  have hsa : Real.sin (2*R*a)+1 ≤ 2 := by linarith [Real.sin_le_one (2*R*a)]
  have hbterm : 0 ≤ R*(Real.sin (2*R*b)+1)/(8*b) := by positivity
  have haterm : R*(Real.sin (2*R*a)+1)/(8*a) ≤ R/(4*a) := by
    calc
      _ ≤ R*2/(8*a) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsa hR) (by positivity)
      _ = _ := by field_simp [ha.ne']; ring
  have hbsmall : 0 ≤ 1/(2*b^2) := by positivity
  unfold energyBarrier
  rw [Real.log_div hb.ne' ha.ne']
  nlinarith

/-- The exact scalar logarithmic energy lower bound. Its use below must
retain the independently derived ACTUAL sharp transform. -/
theorem radial_log_lower {R a b : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hab : a ≤ b) :
    R^2/4*Real.log (b/a)-R/(4*a)-1/(2*a^2) ≤
      ∫ r in a..b, (sharpAmplitude R r)^2/r^3 := by
  have hb : 0 < b := ha.trans_le hab
  have hzero : ∀ r ∈ uIcc a b, r ≠ 0 := by
    rw [uIcc_of_le hab]
    intro r hr
    exact (ha.trans_le hr.1).ne'
  have hc1 : ContinuousOn (barrierSlope R) (uIcc a b) := by
    unfold barrierSlope
    fun_prop (disch := aesop)
  have hc2 : ContinuousOn (fun r : ℝ => (sharpAmplitude R r)^2/r^3) (uIcc a b) := by
    unfold sharpAmplitude
    fun_prop (disch := aesop)
  have hi1 : IntervalIntegrable (barrierSlope R) volume a b := hc1.intervalIntegrable
  have hi2 : IntervalIntegrable (fun r : ℝ => (sharpAmplitude R r)^2/r^3) volume a b :=
    hc2.intervalIntegrable
  have hm := intervalIntegral.integral_mono_on hab hi1 hi2
    (fun r hr => barrier_slope_lower hR (ha.trans_le hr.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => energy_barrier_derivative R (hzero r hr)) hi1] at hm
  exact (barrier_endpoint_lower hR ha hb).trans hm

theorem radial_energy_not_integrable {R : ℝ} (hR : 0 < R) :
    ¬ IntegrableOn (fun r : ℝ => (sharpAmplitude R r)^2/r^3) (Ioi 0) := by
  intro hi
  let B : ℝ := ∫ r in Ioi (0:ℝ), (sharpAmplitude R r)^2/r^3
  have hn : ∀ᵐ r ∂(volume.restrict (Ioi (0:ℝ))),
      0 ≤ (sharpAmplitude R r)^2/r^3 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact div_nonneg (sq_nonneg _) (pow_pos (show 0 < r from hr) 3).le
  have hB : 0 ≤ B := integral_nonneg_of_ae hn
  let b := Real.exp (4/R^2*(B+R/4+3/2))
  have hb1 : 1 ≤ b := Real.one_le_exp_iff.mpr (by positivity)
  have hlower := radial_log_lower hR.le (by norm_num : (0:ℝ)<1) hb1
  have hupper : (∫ r in (1:ℝ)..b, (sharpAmplitude R r)^2/r^3) ≤ B := by
    rw [intervalIntegral.integral_of_le hb1]
    exact setIntegral_mono_set hi hn (ae_of_all _ fun r hr => by
      exact (show 0 < r from (by norm_num : (0:ℝ)<1).trans hr.1))
  have hlog : Real.log (b/1) = 4/R^2*(B+R/4+3/2) := by
    simp only [b,div_one,Real.log_exp]
  rw [hlog] at hlower
  have hmain : R^2/4*(4/R^2*(B+R/4+3/2))-R/(4*1)-1/(2*1^2) = B+1 := by
    field_simp [hR.ne'] <;> ring
  rw [hmain] at hlower
  linarith

/-- The full massive energy dominates the kinetic frequency on the ORIGINAL
momentum carrier, independently of the value of the positive mass. -/
theorem norm_le_massive_frequency (mu : ℝ) (k : Space) : ‖k‖ ≤ omega 1 mu k := by
  unfold omega
  apply (Real.le_sqrt (norm_nonneg k) (by positivity)).mpr
  nlinarith [sq_nonneg mu]

/-- ACTUAL SOURCE ENDPOINT: the literal sharp packet is outside the energy
form domain. Its ordinary Fourier bridge is derived above, not supplied. -/
theorem actual_sharp_energy_not_integrable {R : ℝ} (hR : 0 < R)
    (mu : ℝ) (X : Space) :
    ¬ Integrable (fun k => omega 1 mu k*‖physicalPacket R X k‖^2) momentumMeasure := by
  intro hi
  have hkin : Integrable (fun k : Space => ‖k‖*‖physicalPacket R X k‖^2)
      momentumMeasure := by
    apply hi.mono'
    · exact continuous_norm.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (physicalPacket R X)).norm.pow 2)
    · exact ae_of_all _ fun k => by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖k‖*‖physicalPacket R X k‖^2)]
        exact mul_le_mul_of_nonneg_right (norm_le_massive_frequency mu k) (sq_nonneg _)
  let c : ℝ≥0∞ := (ENNReal.ofReal ((2*Real.pi)^3))⁻¹
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < (2*Real.pi)^3)).ne'
  have hkinV : Integrable (fun k : Space => ‖k‖*‖physicalPacket R X k‖^2) volume :=
    (integrable_smul_measure hc0 hct).mp hkin
  have hnV : (fun k : Space => ‖physicalPacket R X k‖^2) =ᵐ[volume]
      fun k => (4*Real.pi/Real.sqrt (Source.ballVolume R))^2*
        (sharpAmplitude R ‖k‖)^2/‖k‖^6 :=
    (Measure.ae_ennreal_smul_measure_iff hc0).mp (physical_packet_norm_sq_closed_ae hR X)
  let A : ℝ := (4*Real.pi/Real.sqrt (Source.ballVolume R))^2
  have hA : A ≠ 0 := by
    dsimp [A]
    exact pow_ne_zero 2 (div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (Real.sqrt_pos.mpr (Source.ballVolume_positive hR)).ne')
  have hradA : Integrable (fun k : Space => A*(sharpAmplitude R ‖k‖)^2/‖k‖^5) volume := by
    apply hkinV.congr
    filter_upwards [hnV] with k hk
    rw [hk]
    by_cases hk0 : ‖k‖ = 0
    · simp [hk0]
    · dsimp [A]
      field_simp [hk0] <;> ring
  have hrad : Integrable (fun k : Space => (sharpAmplitude R ‖k‖)^2/‖k‖^5) volume := by
    have he : (fun k : Space => A*(sharpAmplitude R ‖k‖)^2/‖k‖^5) =
        fun k => A*((sharpAmplitude R ‖k‖)^2/‖k‖^5) := by funext k; ring
    rw [he] at hradA
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hA) _).mp hradA
  have hpolar := (integrable_fun_norm_addHaar (volume : Measure Space)
    (f := fun r : ℝ => (sharpAmplitude R r)^2/r^5)).mp hrad
  apply radial_energy_not_integrable hR
  apply hpolar.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  simp only [finrank_euclideanSpace_fin,show 3-1=2 by omega,smul_eq_mul]
  field_simp [(show 0 < r from hr).ne'] <;> ring

theorem heat_weight_antitone (mu : ℝ) (k : Space) : Antitone (fun eps => heatWeight mu eps k) := by
  intro eps eta hle
  unfold heatWeight
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  have hs : 0 ≤ ‖k‖^2+mu^2 := by positivity
  nlinarith

theorem actual_heat_energy_antitone {eps eta : ℝ} (heps : 0 < eps) (heta : 0 < eta)
    (hle : eps ≤ eta) (mu R : ℝ) (X : Space) :
    heatEnergy mu R X eta ≤ heatEnergy mu R X eps := by
  exact integral_mono (physical_packet_heat_energy_integrable heta mu R X)
    (physical_packet_heat_energy_integrable heps mu R X)
    (fun k => mul_le_mul_of_nonneg_right (heat_weight_antitone mu k hle) (sq_nonneg _))

def sampleHeatTime (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem sample_heat_time_pos (n : ℕ) : 0 < sampleHeatTime n := by
  unfold sampleHeatTime
  positivity

theorem sample_heat_time_antitone : Antitone sampleHeatTime := by
  intro n m hnm
  unfold sampleHeatTime
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)

theorem sample_heat_time_tendsto : Tendsto sampleHeatTime atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Monotone convergence is applied to NONNEGATIVE extended integrals, so
the unregulated nonintegrable Bochner integral is never read as an energy. -/
theorem actual_heat_energy_sequence_tendsto {R : ℝ} (hR : 0 < R)
    (mu : ℝ) (X : Space) :
    Tendsto (fun n => heatEnergy mu R X (sampleHeatTime n)) atTop atTop := by
  let f : ℕ → Space → ℝ := fun n k =>
    heatWeight mu (sampleHeatTime n) k*‖physicalPacket R X k‖^2
  let F : Space → ℝ := fun k => omega 1 mu k*‖physicalPacket R X k‖^2
  have hfint (n : ℕ) : Integrable (f n) momentumMeasure :=
    physical_packet_heat_energy_integrable (sample_heat_time_pos n) mu R X
  have hfnn (n : ℕ) : 0 ≤ᵐ[momentumMeasure] f n :=
    ae_of_all _ fun k => mul_nonneg (heat_weight_nonneg _ _ _) (sq_nonneg _)
  have hFnn : 0 ≤ᵐ[momentumMeasure] F := ae_of_all _ fun k => by
    dsimp [F,omega]
    positivity
  have hFm : AEStronglyMeasurable F momentumMeasure := by
    exact ((show Continuous (omega 1 mu) from by unfold omega; fun_prop).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable (physicalPacket R X)).norm.pow 2)
  have hInf : (∫⁻ k, ENNReal.ofReal (F k) ∂momentumMeasure) = ⊤ := by
    by_contra hfin
    exact actual_sharp_energy_not_integrable hR mu X
      ((MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hFm hFnn).mp hfin)
  have hmono : ∀ᵐ k ∂momentumMeasure,
      Monotone (fun n => ENNReal.ofReal (f n k)) := by
    exact ae_of_all _ fun k n m hnm => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        (heat_weight_antitone mu k (sample_heat_time_antitone hnm)) (sq_nonneg _))
  have hpoint : ∀ᵐ k ∂momentumMeasure,
      Tendsto (fun n => ENNReal.ofReal (f n k)) atTop (𝓝 (ENNReal.ofReal (F k))) := by
    apply ae_of_all
    intro k
    have hc : Continuous (fun eps : ℝ => heatWeight mu eps k*‖physicalPacket R X k‖^2) := by
      unfold heatWeight
      fun_prop
    have ht := hc.continuousAt.tendsto.comp sample_heat_time_tendsto
    have hh : Tendsto (fun n => f n k) atTop (𝓝 (F k)) := by
      simpa only [f,F,heatWeight,mul_zero,zero_mul,Real.exp_zero,mul_one] using ht
    exact (ENNReal.continuous_ofReal.tendsto _).comp hh
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hfint n).aemeasurable.ennreal_ofReal) hmono hpoint
  rw [hInf] at hlim
  apply tendsto_atTop.2
  intro B
  have hevent : ∀ᶠ n in atTop,
      ENNReal.ofReal B < ∫⁻ k, ENNReal.ofReal (f n k) ∂momentumMeasure :=
    hlim.eventually (lt_mem_nhds (by simp : ENNReal.ofReal B < ⊤))
  filter_upwards [hevent] with n hn
  rw [← ofReal_integral_eq_lintegral_ofReal (hfint n) (hfnn n)] at hn
  exact le_of_lt (ENNReal.ofReal_lt_ofReal_iff'.mp hn).1

/-- FULL ACTUAL HEAT-ENERGY ENDPOINT, with the ORIGINAL unfiltered state,
original R and X, full massive omega, and the exact momentum Haar measure.
The assumed R>0 is the source preparation condition, not a UV premise. -/
theorem actual_heat_energy_tendsto {R : ℝ} (hR : 0 < R) (mu : ℝ) (X : Space) :
    Tendsto (heatEnergy mu R X) (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.2
  intro B
  have hseq := actual_heat_energy_sequence_tendsto hR mu X
  obtain ⟨n,hn⟩ := (hseq.eventually (eventually_ge_atTop B)).exists
  have hpos : ∀ᶠ eps in 𝓝[>] (0:ℝ), 0 < eps := self_mem_nhdsWithin
  have hsmall : ∀ᶠ eps in 𝓝[>] (0:ℝ), eps < sampleHeatTime n :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sample_heat_time_pos n))
  filter_upwards [hpos,hsmall] with eps heps hle
  exact hn.trans (actual_heat_energy_antitone heps (sample_heat_time_pos n) hle.le mu R X)

end SixBirdsQGGR.Literature.ActualSharpEnergyReturn
end
