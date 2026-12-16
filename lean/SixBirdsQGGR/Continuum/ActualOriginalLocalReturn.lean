import SixBirdsQGGR.Continuum.ActualWeightedBallReturn
import SixBirdsQGGR.Continuum.ActualMasslessWickForm
import SixBirdsQGGR.Continuum.ActualCompactNormalBallReturn
import SixBirdsQGGR.Continuum.EinsteinLocal
-- Full P6689 geometry is qualified and reused at its accepted source/object hashes.
import SixBirdsQGGR.Continuum.ActualNativePhysicalGeometryReturn
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
P6702 SOURCE ONLY. No compilation, axiom audit or original credit.
The protected existing EinsteinLocal source/object must be consumed by ROOT
at its existing hashes; this source neither copies nor rebuilds that module.

The independent law below proves the limit of the LITERAL weighted integral.
Leading readouts are limUnder of those actual integrals, never defined to be
their desired coefficients. Actual selected area curves are recovered from
the SAME full P6689 G/rho/R0 construction. Original B_i supply the physical
reference-state entropy first law only; no native material identification or
absolute changing-geometry stress derivative is installed as a hypothesis.

The full original native-material/reference return remains a distinct unpaid
DICTIONARY edge, stated precisely at the end and in DERIVATION.md. The native
geometry consumer here retains the actual named native boundary payload.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators Pointwise

namespace SixBirdsQGGR.Continuum.P6702
open C2AmbientLorentzChartConnection P6651 P6658Geometry

abbrev Space := P6658.Space
abbrev Coord := P6614.Coord
abbrev Tensor := P1484.Tensor (Fin 3)

def coefficient : ℝ := 4 * Real.pi / 15

theorem coefficient_pos : 0 < coefficient := by
  unfold coefficient
  positivity

def weighted (f : Coord → ℝ) (o : Coord) (E : Space →L[ℝ] Coord) (r : ℝ) : ℝ :=
  ∫ y in Metric.closedBall (0 : Space) r,
    P6658Source.ballWeight r y * f (o + E y)

def rescaled (f : Coord → ℝ) (o : Coord) (E : Space →L[ℝ] Coord) (r : ℝ) : ℝ :=
  ∫ z in Metric.closedBall (0 : Space) 1,
    P6658Source.ballWeight 1 z * f (o + r • E z)

theorem unit_weight_mass :
    (∫ z in Metric.closedBall (0 : Space) 1,
      P6658Source.ballWeight 1 z) = coefficient := by
  have hc : Continuous (P6658Source.ballWeight 1) := by
    unfold P6658Source.ballWeight
    fun_prop
  rw [P6658.actual_ball_integral_polar _ hc 1 zero_lt_one]
  have hs (t : ℝ) :
      P6658.sphericalMean (P6658Source.ballWeight 1) t =
        (4 * Real.pi) * ((1 - t ^ 2) / 2) := by
    unfold P6658.sphericalMean
    have he (n : P6658.Sphere) :
        P6658Source.ballWeight 1 (t • (n : Space)) = (1-t^2)/2 := by
      have hn : ‖(n : Space)‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using n.property
      simp [P6658Source.ballWeight, norm_smul, Real.norm_eq_abs, hn, sq_abs]
    simp_rw [he]
    rw [integral_const]
    change (C2GlobalSphereVolume.surface Set.univ).toReal * ((1-t^2)/2) = _
    rw [C2GlobalSphereVolume.surface_total_area,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*Real.pi)]
  simp_rw [hs]
  have he : (fun t : ℝ => t^2*((4*Real.pi)*((1-t^2)/2))) =
      fun t => (2*Real.pi)*(t^2-t^4) := by funext t; ring
  have h2 : IntervalIntegrable (fun t : ℝ => t^2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable 0 1
  have h4 : IntervalIntegrable (fun t : ℝ => t^4) volume 0 1 :=
    (continuous_id.pow 4).intervalIntegrable 0 1
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub h2 h4,
    _root_.integral_pow, _root_.integral_pow]
  norm_num [coefficient]
  <;> ring

/-- Change of variables uses the actual three-dimensional L2 Haar measure.
The r^3 volume Jacobian and the r in the CK weight are both retained. -/
theorem weighted_rescaling (f : Coord → ℝ) (o : Coord)
    (E : Space →L[ℝ] Coord) (r : ℝ) (hr : 0 < r) :
    (r^4)⁻¹ * weighted f o E r = rescaled f o E r := by
  let g : Space → ℝ := fun y => P6658Source.ballWeight r y*f (o+E y)
  have hset : r • Metric.closedBall (0 : Space) 1 = Metric.closedBall 0 r := by
    rw [_root_.smul_closedBall r (0 : Space) zero_le_one]
    simp [Real.norm_eq_abs, abs_of_pos hr]
  have hpoint (z : Space) :
      g (r • z) = r*(P6658Source.ballWeight 1 z*f (o+r • E z)) := by
    have hw : P6658Source.ballWeight r (r • z) =
        r*P6658Source.ballWeight 1 z := by
      unfold P6658Source.ballWeight
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      field_simp [hr.ne']
      <;> ring
    simp only [g, hw, map_smul, mul_assoc]
  have hscale := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
    (volume : Measure Space) g (Metric.closedBall (0 : Space) 1) hr
  rw [hset] at hscale
  simp only [Space, P6658.Space, C2GlobalSphere.E3,
    finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hscale
  have he : r * rescaled f o E r = (r^3)⁻¹ * weighted f o E r := by
    simpa only [hpoint, integral_const_mul, weighted, rescaled, g] using hscale
  have hI : weighted f o E r = r^4 * rescaled f o E r := by
    field_simp [hr.ne'] at he
    nlinarith [he]
  rw [hI]
  field_simp [hr.ne']

theorem rescaled_continuous (f : Coord → ℝ) (hf : Continuous f)
    (o : Coord) (E : Space →L[ℝ] Coord) : Continuous (rescaled f o E) := by
  have hc : Continuous (fun p : ℝ × Space =>
      P6658Source.ballWeight 1 p.2 * f (o+p.1 • E p.2)) := by
    unfold P6658Source.ballWeight
    fun_prop
  exact continuous_parametric_integral_of_continuous hc (isCompact_closedBall 0 1)

/-- The actual radius-normalized integral limit, not a coefficient hypothesis.
Global continuity is satisfied by the actual smooth stress/geometric inputs. -/
theorem weighted_leading_limit (f : Coord → ℝ) (hf : Continuous f)
    (o : Coord) (E : Space →L[ℝ] Coord) :
    Tendsto (fun r : ℝ => (r^4)⁻¹ * weighted f o E r)
      (𝓝[>] 0) (𝓝 (coefficient*f o)) := by
  have hzero : rescaled f o E 0 = coefficient*f o := by
    simp only [rescaled, zero_smul, add_zero]
    rw [integral_mul_const, unit_weight_mass]
  have h := (rescaled_continuous f hf o E).tendsto 0
  rw [hzero] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0<r)
  exact (weighted_rescaling f o E r hr).symm

def stressForm (s : P6614.SpinTwoSource) (hbar : ℝ) (o : Coord) : Tensor :=
  Matrix.toBilin' (P6614.stress s hbar o)
def einsteinForm (s : P6614.SpinTwoSource) (hbar GN : ℝ) (o : Coord) : Tensor :=
  Matrix.toBilin' (P6614.einsteinLinear (P6614.metric s hbar GN) o)

theorem stress_matrix_symmetric (s : P6614.SpinTwoSource) (hbar : ℝ)
    (o : Coord) (a b : P6614.Index) :
    P6614.stress s hbar o a b = P6614.stress s hbar o b a := by
  have hq (P : Coord) : P6614.boostedQuadrupole P a b =
      P6614.boostedQuadrupole P b a := by
    unfold P6614.boostedQuadrupole
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have ha (P : Coord) : P6614.stressAmplitude s P a b =
      P6614.stressAmplitude s P b a := by
    unfold P6614.stressAmplitude
    rw [hq]
  have hf : (fun P => (P6614.stressAmplitude s P a b : ℂ)) =
      (fun P => (P6614.stressAmplitude s P b a : ℂ)) :=
    funext (fun P => congrArg (fun t : ℝ => (t : ℂ)) (ha P))
  unfold P6614.stress
  rw [hf]

theorem stressForm_symmetric (s : P6614.SpinTwoSource) (hbar : ℝ) (o : Coord) :
    (stressForm s hbar o).IsSymm := by
  constructor
  intro v w
  simp only [stressForm, Matrix.toBilin'_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  rw [stress_matrix_symmetric s hbar o b a]
  ring

/-- Independent existing Fourier construction; not a new application premise. -/
theorem forms_same_source (s : P6614.SpinTwoSource) (hbar GN : ℝ) (o : Coord) :
    einsteinForm s hbar GN o = (8*Real.pi*GN) • stressForm s hbar o :=
  P6614.actual_fourier_einstein_tensor s hbar GN o

theorem einsteinForm_symmetric (s : P6614.SpinTwoSource) (hbar GN : ℝ) (o : Coord) :
    (einsteinForm s hbar GN o).IsSymm := by
  rw [forms_same_source]
  exact (stressForm_symmetric s hbar o).smul _

theorem stress_contraction_continuous (s : P6614.SpinTwoSource)
    (hbar : ℝ) (u : Coord) : Continuous (fun x => stressForm s hbar x u u) := by
  unfold stressForm
  simp only [Matrix.toBilin'_apply]
  exact continuous_finset_sum _ (fun a ha => continuous_finset_sum _ (fun b hb =>
    (continuous_const.mul (P6614.actual_stress_smooth s hbar a b).continuous).mul
      continuous_const))

theorem geometric_jet_literal (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (o u : Coord) :
    P6658Source.geometricEinsteinJet s hbar GN o u = einsteinForm s hbar GN o u u := by
  unfold P6658Source.geometricEinsteinJet einsteinForm
  exact (P6619.actual_einstein_bilinear_hasDerivAt_flat
    (P6614.metric s hbar GN) (P6614.actual_metric_smooth s hbar GN)
    (P6658Einstein.actual_fourier_metric_symmetric s hbar GN) o u u).deriv

theorem geometric_contraction_continuous (s : P6614.SpinTwoSource)
    (hbar GN : ℝ) (u : Coord) :
    Continuous (fun x => P6658Source.geometricEinsteinJet s hbar GN x u) := by
  have he : (fun x => P6658Source.geometricEinsteinJet s hbar GN x u) =
      fun x => (8*Real.pi*GN)*stressForm s hbar x u u := by
    funext x
    exact P6658Source.geometricEinsteinJet_same_source s hbar GN x u
  rw [he]
  exact continuous_const.mul (stress_contraction_continuous s hbar u)

theorem ck_leading_limit (s : P6614.SpinTwoSource) (hbar : ℝ)
    (o u : Coord) (E : Space →L[ℝ] Coord) :
    Tendsto (fun r : ℝ => (r^4)⁻¹ * P6658Source.ckEnergy s hbar o u E r)
      (𝓝[>] 0) (𝓝 (coefficient * stressForm s hbar o u u)) :=
  weighted_leading_limit _ (stress_contraction_continuous s hbar u) o E

theorem geometric_area_leading_limit (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (o u : Coord) (E : Space →L[ℝ] Coord) :
    Tendsto (fun r : ℝ => (r^4)⁻¹ *
      (-P6658Source.weightedGeometricEinsteinJet s hbar GN o u E r))
      (𝓝[>] 0) (𝓝 (-coefficient * einsteinForm s hbar GN o u u)) := by
  have h := (weighted_leading_limit _
    (geometric_contraction_continuous s hbar GN u) o E).neg
  simpa only [weighted, P6658Source.weightedGeometricEinsteinJet,
    geometric_jet_literal, neg_mul, mul_neg] using h

/-- These are genuine limits of actual physical readouts, not target values. -/
def leadingArea (s : P6614.SpinTwoSource) (hbar GN : ℝ) (o u : Coord)
    (E : Space →L[ℝ] Coord) : ℝ :=
  _root_.limUnder (𝓝[>] (0 : ℝ)) (fun r : ℝ => (r^4)⁻¹ *
    (-P6658Source.weightedGeometricEinsteinJet s hbar GN o u E r))
def leadingModular (s : P6614.SpinTwoSource) (hbar : ℝ) (o u : Coord)
    (E : Space →L[ℝ] Coord) : ℝ :=
  _root_.limUnder (𝓝[>] (0 : ℝ)) (fun r : ℝ => (r^4)⁻¹ *
    P6658Source.ckEnergy s hbar o u E r)

theorem leadingArea_eq (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (o u : Coord) (E : Space →L[ℝ] Coord) :
    leadingArea s hbar GN o u E = -coefficient*einsteinForm s hbar GN o u u :=
  (geometric_area_leading_limit s hbar GN o u E).limUnder_eq

theorem leadingModular_eq (s : P6614.SpinTwoSource) (hbar : ℝ)
    (o u : Coord) (E : Space →L[ℝ] Coord) :
    leadingModular s hbar o u E = coefficient*stressForm s hbar o u u :=
  (ck_leading_limit s hbar o u E).limUnder_eq

/-- Actual fixed-background state tangent on every original compact tensor test.
This reuses the qualified Wick theorem, including its physical hbar. -/
theorem physical_state_tangent (s : P6614.SpinTwoSource) (hbar : ℝ) (hhbar : 0<hbar)
    (f : P6648.SpacetimeTest) (a b : P6614.Index) :
    HasDerivAt (P6648.stressExpectation hbar f a b s)
      (∫ x : Coord, f.value x * P6614.stress s hbar x a b) 0 :=
  P6648.actual_improved_stress_first_variation hbar hhbar s f a b

def frameParameter (o u : Coord) : P6674.Family :=
  ((0,P6619.chart o),P6656.referenceBoost (P6619.chart u))
def spatialFrame (o u : Coord) : Space →L[ℝ] Coord :=
  P6674.referenceSpace (frameParameter o u)

theorem eta_form_literal :
    Matrix.toBilin' P6619.eta = (P1484.lorentz : Tensor) := by
  unfold P1484.lorentz
  apply congrArg (fun M : Matrix P6614.Index P6614.Index ℝ => Matrix.toBilin' M)
  ext a b
  by_cases hab : a=b
  · subst b
    cases a <;> simp [P6619.eta,Matrix.diagonal_apply,P1484.signature,P6614.sign]
  · simp [P6619.eta,Matrix.diagonal_apply,hab]

theorem frameParameter_future (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (o u : Coord) (hu : P1484.FutureUnit u) :
    P6656.FutureLorentz (frameParameter o u).2 := by
  have hg : P6656.eta (P6619.chart u) (P6619.chart u) = -1 := by
    rw [← P6674.eta_bilinear_adapter s hbar GN (P6619.chart u) (P6619.chart u)]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    rw [eta_form_literal]
    exact P1484.lorentz_future_unit hu
  have ht : 0 < P6619.chart u 0 := hu.1
  exact P6656.referenceBoost_lorentz _ hg ht

theorem frameParameter_origin (o u : Coord) :
    P6674.referenceOrigin (frameParameter o u) = o := by
  simp only [P6674.referenceOrigin,frameParameter,ContinuousLinearEquiv.symm_apply_apply]

theorem frameParameter_time (o u : Coord) :
    P6674.referenceTime (frameParameter o u) = u := by
  simp only [P6674.referenceTime,frameParameter,
    P6656.referenceBoost_time_column,ContinuousLinearEquiv.symm_apply_apply]

theorem frameParameter_pairing (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (o u : Coord) (hu : P1484.FutureUnit u) :
    ∀ a b, Matrix.toBilin' P6619.eta
      (P6658Einstein.frameColumn u (spatialFrame o u) a)
      (P6658Einstein.frameColumn u (spatialFrame o u) b) = P6619.eta a b := by
  simpa only [frameParameter_time,spatialFrame] using
    P6674.reference_frame_pairing s hbar GN (frameParameter o u)
      (frameParameter_future s hbar GN o u hu).1

theorem leading_stationary (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (hhbar : 0<hbar) (hGN : 0<GN) (o u : Coord)
    (E : Space →L[ℝ] Coord) :
    (1/(4*GN*hbar))*leadingArea s hbar GN o u E +
      (2*Real.pi/hbar)*leadingModular s hbar o u E = 0 := by
  rw [leadingArea_eq,leadingModular_eq,forms_same_source]
  simp only [LinearMap.smul_apply,smul_eq_mul]
  field_simp [hhbar.ne',hGN.ne']
  <;> ring

/-- The accepted endpoint is applied to limits of the actual readouts.
All future frames are constructed, rather than supplied in a record.
The actual original native-material DICTIONARY is not claimed below. -/
theorem actual_physical_local_return (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (hhbar : 0<hbar) (hGN : 0<GN) (o : Coord) :
    einsteinForm s hbar GN o + (0 : ℝ) • P1484.lorentz =
      (8*Real.pi*GN) • stressForm s hbar o := by
  apply P1484.cft_local_einstein
    (einsteinForm s hbar GN o) (stressForm s hbar o)
    (einsteinForm_symmetric s hbar GN o) (stressForm_symmetric s hbar o)
    0 (1/(4*GN*hbar)) hbar GN
    (by positivity) hhbar.ne' hGN.ne' rfl
    (fun _ => coefficient)
    (fun u => leadingArea s hbar GN o u (spatialFrame o u))
    (fun u => leadingModular s hbar o u (spatialFrame o u))
  · intro u hu
    exact coefficient_pos.ne'
  · intro u hu
    simpa only [zero_mul,add_zero,neg_mul] using
      leadingArea_eq s hbar GN o u (spatialFrame o u)
  · intro u hu
    exact leadingModular_eq s hbar o u (spatialFrame o u)
  · intro u hu
    exact leading_stationary s hbar GN hhbar hGN o u (spatialFrame o u)

/-! NativeBranches is only the exact OUTPUT proposition of the existing
full geometry construction. No field of this predicate is assumed by the
public consumer; actual_native_physical_geometry_return supplies all of it.
Keeping the complete compact-family payload avoids replacing the original
native carrier by a chosen finite list or a per-ball coordinate model. -/
def NativeBranches (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (K : Set P6674.Family) : Prop :=
  ∀ J : Set P6674.Label, IsCompact J →
    (∀ q∈J,q.1∈K ∧ 0<q.2 ∧ q.2<ρ) →
    ∃ (N : Set P6674.Label) (ε : ℝ) (R0 : P6674.Label × ℝ → ℝ)
      (δs l m : ℝ) (hδs : 0<δs),
      IsOpen N ∧ J⊆N ∧ 0<ε ∧ ε≤P6639.sourceInterval s hbar GN ∧
      ContDiffOn ℝ 1 R0 (N ×ˢ Ioo (-ε) ε) ∧
      (∀ q∈N,R0 (q,0)=q.2) ∧
      (∀ q∈J,∀ e∈Ioo (-ε) ε,
        P6680.originalVolume s hbar GN G hG hGc q (fun t=>R0 (q,t)) e=
          P6680.referenceVolume s hbar GN G hG hGc q) ∧
      (∀ q∈J,
        HasDerivAt (P6683.originalArea s hbar GN G hG hGc q (fun t=>R0 (q,t)))
          (P6683.areaDerivative s hbar GN q) 0 ∧
        HasDerivAt (fun e=>(1/(4*GN*hbar))*
          P6683.originalArea s hbar GN G hG hGc q (fun t=>R0 (q,t)) e)
          (-(2*Real.pi/hbar)*P6658Source.ckEnergy s hbar
            (P6674.referenceOrigin q.1) (P6674.referenceTime q.1)
              (P6674.referenceSpace q.1) q.2) 0) ∧
      δs<ε ∧ 0 < l ∧ l < m ∧ m < ρ ∧
      P6683.NativeBoundaryUniformReturn s hbar GN G hG hGc ρ l m (Ioo (-ε) ε) J
        (P6680.sourceCutoff δs hδs)
        (fun z=>P6680.radiusExtension δs hδs (fun a=>R0 (z.1,a)) z.1.2 z.2) R0 ∧
      ∀ q∈J,∀ e : ℝ,|e|≤δs/2 →
        P6686.OriginalIntrinsicReturn s hbar GN G hG hGc q.1 e ρ ∧
        ((fun y : Space => radiusEmbedding
          (P6674.normalEmbedding s hbar GN G hG hGc q.1)
          (fun t=>R0 (q,t)) q.2 (e,y)) '' Metric.closedBall 0 q.2=
          P6619.chart.symm '' P6686.actualClosedBall s hbar GN G hG hGc q.1 e
            (R0 (q,e))) ∧
        ∀ z : Space,‖z‖<ρ → z≠0 →
          P6686.signedBoundaryDistance
            (P6686.actualSheet s hbar GN G hG hGc q.1 e ρ)
            (P6686.relativeBoundary (P6686.actualSheet s hbar GN G hG hGc q.1 e ρ)
              (P6686.actualBall s hbar GN G hG hGc q.1 e (R0 (q,e))))
            (P6686.actualBall s hbar GN G hG hGc q.1 e (R0 (q,e)))
            (P6675.physicalMetric s hbar GN e)
            (P6686.actualEmbedding s hbar GN G hG hGc q.1 e z)=‖z‖-R0 (q,e)

def SelectedRadius (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (p : P6674.Family) (r : ℝ) (R : ℝ → ℝ) : Prop :=
  R 0=r ∧
  HasDerivAt (P6683.originalArea s hbar GN G hG hGc (p,r) R)
    (P6683.areaDerivative s hbar GN (p,r)) 0 ∧
  (∃ ε : ℝ,0<ε ∧ ∀ e∈Ioo (-ε) ε,
    P6680.originalVolume s hbar GN G hG hGc (p,r) R e=
      P6680.referenceVolume s hbar GN G hG hGc (p,r)) ∧
  ∃ (ε δs l m : ℝ) (hδs : 0<δs) (R0 : P6674.Label × ℝ → ℝ),
    (∀ e,R e=R0 ((p,r),e)) ∧ 0<ρ ∧ 0<ε ∧ δs<ε ∧ 0 < l ∧ l < m ∧ m < ρ ∧
    P6683.NativeBoundaryUniformReturn s hbar GN G hG hGc ρ l m (Ioo (-ε) ε) {(p,r)}
      (P6680.sourceCutoff δs hδs)
      (fun z=>P6680.radiusExtension δs hδs (fun a=>R0 (z.1,a)) z.1.2 z.2) R0 ∧
    ∀ e : ℝ,|e|≤δs/2 →
      P6686.OriginalIntrinsicReturn s hbar GN G hG hGc p e ρ ∧
      ((fun y : Space => radiusEmbedding (P6674.normalEmbedding s hbar GN G hG hGc p)
        R r (e,y)) '' Metric.closedBall 0 r=
        P6619.chart.symm '' P6686.actualClosedBall s hbar GN G hG hGc p e (R e)) ∧
      ∀ z : Space,‖z‖<ρ → z≠0 →
        P6686.signedBoundaryDistance (P6686.actualSheet s hbar GN G hG hGc p e ρ)
          (P6686.relativeBoundary (P6686.actualSheet s hbar GN G hG hGc p e ρ)
            (P6686.actualBall s hbar GN G hG hGc p e (R e)))
          (P6686.actualBall s hbar GN G hG hGc p e (R e))
          (P6675.physicalMetric s hbar GN e)
          (P6686.actualEmbedding s hbar GN G hG hGc p e z)=‖z‖-R e

theorem selected_radius_exists (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (hρ : 0<ρ) (K : Set P6674.Family)
    (hbranches : NativeBranches s hbar GN G hG hGc ρ K)
    (p : P6674.Family) (hp : p∈K) (r : ℝ) (hr : 0<r) (hrρ : r<ρ) :
    ∃ R : ℝ → ℝ,SelectedRadius s hbar GN G hG hGc ρ p r R := by
  obtain ⟨N,ε,R0,δs,l,m,hδs,hN,hJN,hε,hεs,hRc,hbase,hVol,hArea,
    hδsε,hl,hlm,hmρ,hNative,hIntrinsic⟩ :=
    hbranches {(p,r)} isCompact_singleton (by
      intro q hq
      have hq' : q=(p,r) := Set.mem_singleton_iff.mp hq
      subst q
      exact ⟨hp,hr,hrρ⟩)
  refine ⟨fun e=>R0 ((p,r),e),?_,?_,?_,?_⟩
  · exact hbase (p,r) (hJN (by simp))
  · exact (hArea (p,r) (by simp)).1
  · exact ⟨ε,hε,fun e he=>hVol (p,r) (by simp) e he⟩
  · exact ⟨ε,δs,l,m,hδs,R0,fun _=>rfl,hρ,hε,hδsε,hl,hlm,hmρ,hNative,
      fun e he=>hIntrinsic (p,r) (by simp) e he⟩

/-- Literal actual-area derivatives for every admitted radius, on the SAME
G/rho. The choice selects existing geometric-volume roots, never coefficients.
No common source interval as r down0 is asserted or required for this iterated
first-variation/radius limit. Full compact-family collars remain in NativeBranches. -/
theorem selected_actual_area_leading (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (hρ : 0<ρ) (K : Set P6674.Family)
    (hbranches : NativeBranches s hbar GN G hG hGc ρ K)
    (p : P6674.Family) (hp : p∈K) :
    ∃ R : ℝ → ℝ → ℝ,
      (∀ r : ℝ,0<r → r<ρ → SelectedRadius s hbar GN G hG hGc ρ p r (R r)) ∧
      Tendsto (fun r : ℝ => (r^4)⁻¹ *
        deriv (P6683.originalArea s hbar GN G hG hGc (p,r) (R r)) 0)
        (𝓝[>] 0) (𝓝 (-coefficient * einsteinForm s hbar GN
          (P6674.referenceOrigin p) (P6674.referenceTime p) (P6674.referenceTime p))) := by
  classical
  have hex : ∀ r : ℝ,∃ R : ℝ → ℝ,
      0<r ∧ r<ρ → SelectedRadius s hbar GN G hG hGc ρ p r R := by
    intro r
    by_cases hr : 0<r ∧ r<ρ
    · obtain ⟨R,hR⟩ := selected_radius_exists s hbar GN G hG hGc ρ hρ K hbranches p hp r hr.1 hr.2
      exact ⟨R,fun _=>hR⟩
    · exact ⟨fun _=>r,fun h=>False.elim (hr h)⟩
  choose R hR using hex
  refine ⟨R,fun r hr hrρ=>hR r ⟨hr,hrρ⟩,?_⟩
  have hlim := geometric_area_leading_limit s hbar GN
    (P6674.referenceOrigin p) (P6674.referenceTime p) (P6674.referenceSpace p)
  apply hlim.congr'
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0,r<ρ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hρ)
  filter_upwards [self_mem_nhdsWithin,hsmall] with r (hr : 0<r) hrρ
  rw [((hR r ⟨hr,hrρ⟩).2.1).deriv]
  rfl

theorem actual_entropy_stationary (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (hhbar : 0<hbar) (hGN : 0<GN)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (p : P6674.Family) (r : ℝ) (R : ℝ → ℝ)
    (hR : SelectedRadius s hbar GN G hG hGc ρ p r R)
    (SIR : ℝ → ℝ)
    (hBi : HasDerivAt SIR ((2*Real.pi/hbar)*P6658Source.ckEnergy s hbar
      (P6674.referenceOrigin p) (P6674.referenceTime p) (P6674.referenceSpace p) r) 0) :
    HasDerivAt (fun e=>(1/(4*GN*hbar))*
      P6683.originalArea s hbar GN G hG hGc (p,r) R e+SIR e) 0 0 := by
  have hc : (1/(4*GN*hbar))*P6683.areaDerivative s hbar GN (p,r)+
      (2*Real.pi/hbar)*P6658Source.ckEnergy s hbar
        (P6674.referenceOrigin p) (P6674.referenceTime p) (P6674.referenceSpace p) r=0 := by
    have h := P6658Source.actual_eta_weightedEinstein_same_source s hbar GN hhbar hGN
      (P6674.referenceOrigin p) (P6674.referenceTime p) (P6674.referenceSpace p) r
    change (1/(4*GN*hbar))*(-P6658Source.weightedGeometricEinsteinJet s hbar GN
      (P6674.referenceOrigin p) (P6674.referenceTime p) (P6674.referenceSpace p) r)+_=0
    linarith [h]
  simpa only [hc] using (hR.2.1.const_mul (1/(4*GN*hbar))).add hBi

/-- Final actual physical LOCAL + full native GEOMETRIC consumer.
Native-material entropy/modular identification is deliberately not assumed.
The complete native-geometry output precedes every small-radius limit.
Original B_i enter only through the subsequent actual entropy theorem above. -/
theorem actual_native_geometric_local_return
    (s : P6614.SpinTwoSource) (hbar GN : ℝ) (hhbar : 0<hbar) (hGN : 0<GN)
    (K : Set P6674.Family) (hK : IsCompact K)
    (hL : ∀ p∈K,P6656.FutureLorentz p.2) :
    ∃ (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (ρ : ℝ),
      0<ρ ∧
      (∀ p∈K,∀ e : ℝ,|e|≤P6639.sourceInterval s hbar GN →
        P6674.NormalChartAt s hbar GN G hG hGc ρ (P6674.atSource p e)) ∧
      NativeBranches s hbar GN G hG hGc ρ K ∧
      ∀ p∈K,∃ R : ℝ → ℝ → ℝ,
        (∀ r : ℝ,0<r → r<ρ → SelectedRadius s hbar GN G hG hGc ρ p r (R r)) ∧
        Tendsto (fun r : ℝ => (r^4)⁻¹ *
          deriv (P6683.originalArea s hbar GN G hG hGc (p,r) (R r)) 0)
          (𝓝[>] 0) (𝓝 (-coefficient*einsteinForm s hbar GN
            (P6674.referenceOrigin p) (P6674.referenceTime p) (P6674.referenceTime p))) ∧
        Tendsto (fun r : ℝ => (r^4)⁻¹ *P6658Source.ckEnergy s hbar
          (P6674.referenceOrigin p) (P6674.referenceTime p) (P6674.referenceSpace p) r)
          (𝓝[>] 0) (𝓝 (coefficient*stressForm s hbar
            (P6674.referenceOrigin p) (P6674.referenceTime p) (P6674.referenceTime p))) ∧
        (einsteinForm s hbar GN (P6674.referenceOrigin p)+(0 : ℝ) • P1484.lorentz=
          (8*Real.pi*GN) • stressForm s hbar (P6674.referenceOrigin p)) ∧
        ∀ r : ℝ,0<r → r<ρ → ∀ SIR : ℝ → ℝ,
          HasDerivAt SIR ((2*Real.pi/hbar)*P6658Source.ckEnergy s hbar
            (P6674.referenceOrigin p) (P6674.referenceTime p) (P6674.referenceSpace p) r) 0 →
          HasDerivAt (fun e=>(1/(4*GN*hbar))*
            P6683.originalArea s hbar GN G hG hGc (p,r) (R r) e+SIR e) 0 0 := by
  obtain ⟨G,hG,hGc,ρ,hρ,hchart,hbranches⟩ :=
    ActualNativePhysicalGeometryReturn.actual_native_physical_geometry_return
      s hbar GN hhbar hGN K hK hL
  have hb : NativeBranches s hbar GN G hG hGc ρ K := hbranches
  refine ⟨G,hG,hGc,ρ,hρ,hchart,hb,?_⟩
  intro p hp
  obtain ⟨R,hR,hArea⟩ := selected_actual_area_leading s hbar GN G hG hGc ρ hρ K hb p hp
  refine ⟨R,hR,hArea,ck_leading_limit s hbar
    (P6674.referenceOrigin p) (P6674.referenceTime p) (P6674.referenceSpace p),
    actual_physical_local_return s hbar GN hhbar hGN (P6674.referenceOrigin p),?_⟩
  intro r hr hrρ SIR hBi
  exact actual_entropy_stationary s hbar GN hhbar hGN G hG hGc ρ p r (R r)
    (hR r hr hrρ) SIR hBi

/-- Universal original center/future-unit application, not a sampled frame
family. The native full compact-family theorem above remains available. -/
theorem every_future_frame_actual_native_application
    (s : P6614.SpinTwoSource) (hbar GN : ℝ) (hhbar : 0<hbar) (hGN : 0<GN)
    (o u : Coord) (hu : P1484.FutureUnit u) :
    ∃ (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (ρ : ℝ),
      0<ρ ∧
      NativeBranches s hbar GN G hG hGc ρ {frameParameter o u} ∧
      ∃ R : ℝ → ℝ → ℝ,
        (∀ r : ℝ,0<r → r<ρ →
          SelectedRadius s hbar GN G hG hGc ρ (frameParameter o u) r (R r)) ∧
        Tendsto (fun r : ℝ => (r^4)⁻¹ *deriv (P6683.originalArea s hbar GN G hG hGc
          (frameParameter o u,r) (R r)) 0)
          (𝓝[>] 0) (𝓝 (-coefficient*einsteinForm s hbar GN o u u)) ∧
        Tendsto (fun r : ℝ => (r^4)⁻¹ *P6658Source.ckEnergy s hbar o u (spatialFrame o u) r)
          (𝓝[>] 0) (𝓝 (coefficient*stressForm s hbar o u u)) ∧
        einsteinForm s hbar GN o+(0 : ℝ) • P1484.lorentz=
          (8*Real.pi*GN) • stressForm s hbar o := by
  have hL : ∀ p∈({frameParameter o u} : Set P6674.Family),P6656.FutureLorentz p.2 := by
    intro p hp
    have hp' : p=frameParameter o u := Set.mem_singleton_iff.mp hp
    subst p
    exact frameParameter_future s hbar GN o u hu
  obtain ⟨G,hG,hGc,ρ,hρ,hchart,hbranches,hphysical⟩ :=
    actual_native_geometric_local_return s hbar GN hhbar hGN
      {frameParameter o u} isCompact_singleton hL
  obtain ⟨R,hR,hA,hM,hE,hS⟩ := hphysical (frameParameter o u) (by simp)
  refine ⟨G,hG,hGc,ρ,hρ,hbranches,R,hR,?_,?_,?_⟩
  · simpa only [frameParameter_origin,frameParameter_time] using hA
  · simpa only [frameParameter_origin,frameParameter_time,spatialFrame] using hM
  · simpa only [frameParameter_origin] using hE

/-!
EXACT UNCOVERED ORIGINAL DICTIONARY EDGE (NOT AN AXIOM OR A PREMISE ABOVE):

For the P6515/P6520/P6609 actual regional controlled Fock/native preparation
Phi_{n,d}(e), the proof still has to identify the literal ORIGINAL selected
Harlow/mincut, bulk marginal entropy and centered bulk reference-modular
readouts after the fixed reference-density subtraction, with their zeroth and
first e jets, in the consumed finite-source -> n -> sharp-d limit order.

The missing source-level conclusion is:

  j1(<L_Harlow> - (h(1/4)/(9/20))*V + eta*A_ref)
      --> j1(eta*originalArea),
  j1(S_bulk - (h(1/10)/(9/20))*V) --> (0,(2*pi/hbar)*ckEnergy),
  j1(K_bulk - (h(1/10)/(9/20))*V*I)
      --> j1((2*pi/hbar)*K_CK),
  E_CK = (hbar*log(3)/pi)*E_D3,

on the SAME original native/source/metric/radius carrier and protocol.
Here j1 means (value at0, derivative at0); eta=1/(4 GN hbar), C=0.
The last modular line concerns the dimensionless reference-modular readout;
the CK generator itself has action units and uses the displayed2*pi/hbar.

ActualFinitePhysicalSourceReadout returns the retained source MATRIX. The
unqualified ActualFiniteConstraintReturn returns bounded bare expectations
and finite-unitary/source cancellations. Neither named declaration asserts
the actual regional controlled n-block entropy/relative-entropy/Holevo jets
above. In particular entropy or source derivatives do not follow from a
bounded-readout/vector norm limit without the actual P6515 estimates.

No statement above assumes these desired identifications. No full native
LOCAL/DICTIONARY completion or original credit is claimed. The already
accepted written P6520/P6609 result is retained, not contradicted; it lacks
the original-domain Lean implementation consumed by that fuller statement.
General MSS/nonzeroLambda, constantLambda, unbounded-family uniformity,
nonlinear/global/regularity/boundary/finite-relative-entropy duties remain.
-/

end SixBirdsQGGR.Continuum.P6702
end

