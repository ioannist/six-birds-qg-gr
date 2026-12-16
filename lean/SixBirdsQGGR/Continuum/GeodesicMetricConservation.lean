import SixBirdsQGGR.Continuum.KerrGlobalCurvatureTensor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! P5259 SOURCE CONSTRUCTION, original V2.C2.FAMILY.
Actual Kerr coefficient metric and actual chartGamma, on every allChart target.
No compiler, checker, test or axiom audit was run by this worker. Root owns
qualification. Trajectory ODE/target hypotheses are explicit; compatibility,
energy differentiability and energy conservation are derived, not inputs.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped BigOperators Topology Manifold ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2GeodesicMetricConservation
open C2GlobalSphere C2KerrCornerAttachment C2CarterRegularEF.Patches
open C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric C2KerrNativeEulerCoordinates
open C2KerrNativeMusicalChristoffel C2KerrNativeLocalConnection
open C2KerrAllChartLocalConnection C2KerrGlobalConnectionGluing
open C2KerrGlobalCurvatureTensor
variable (P : C2KerrCornerAttachment.Parameters)

/-- The SAME accepted entry coefficients, as a continuous bilinear form.
No positive metric, rational surrogate or additional coefficient field. -/
noncomputable def chartMetric (a : Piece) (p : Sphere) (u : E4) :
    E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  ∑ i,∑ j,(ContinuousLinearMap.proj (R := ℝ) i).smulRight
    ((ContinuousLinearMap.proj (R := ℝ) j).smulRight (entry P a p u i j))

theorem chartMetric_apply (a : Piece) (p : Sphere) (u v w : E4) :
    chartMetric P a p u v w=∑ i,∑ j,entry P a p u i j*v i*w j := by
  simp (config := {congrConsts := false}) only [chartMetric,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Actual native metric pairing in every stereographic chart, including
the corner families and both sphere poles. -/
theorem chartMetric_native_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (v w : E4) :
    chartMetric P a p u v w=metric P (allParameter P a p u)
      (allDerivativeEquiv P a p u hu v) (allDerivativeEquiv P a p u hu w) := by
  rw [chartMetric_apply,actual_metric_return P a p u hu]

theorem chartMetric_contDiffAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) :
    ContDiffAt ℝ ω (chartMetric P a p) u := by
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  exact contDiffAt_const.smulRight
    (contDiffAt_const.smulRight ((entry_analyticAt P a p u hu i j).contDiffAt))

/-- Actual Frechet derivative of the actual CLM-valued metric, evaluated
on an arbitrary direction and arbitrary two vectors. -/
theorem chartMetric_fderiv (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (v w z : E4) :
    fderiv ℝ (chartMetric P a p) u v w z=metricVariation P a p u v w z := by
  have hg := ((chartMetric_contDiffAt P a p u hu).differentiableAt (by simp)).hasFDerivAt
  have he := (hg.clm_apply (hasFDerivAt_const w u)).clm_apply (hasFDerivAt_const z u)
  have heval : fderiv ℝ (fun y => chartMetric P a p y w z) u v=
      fderiv ℝ (chartMetric P a p) u v w z := by
    rw [he.fderiv]
    simp (config := {congrConsts := false})
  rw [←heval]
  simp_rw (config := {congrConsts := false}) [chartMetric_apply]
  rw [C2KerrNativeFieldMetricCompatibility.finite_pair_fderiv
    (fun y i j => entry P a p y i j) (fun _ => w) (fun _ => z) u v
    (fun i j => (entry_analyticAt P a p u hu i j).differentiableAt)
    (differentiableAt_const w) (differentiableAt_const z)]
  simpa (config := {congrConsts := false}) only [fderiv_const_apply,
    ContinuousLinearMap.zero_apply,Pi.zero_apply,mul_zero,zero_mul,
    Finset.sum_const_zero,add_zero] using
    (metricVariation_from_directional P a p u v w z)

private theorem push_chartGamma (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (v w : E4) :
    allDerivativeEquiv P a p u hu (chartGamma P a p u v w)=
      C2KerrAllChartLocalConnection.correction P a p u hu v w := by
  rw [chartGamma_apply]
  dsimp only [C2KerrAllChartLocalConnection.correction]
  simp (config := {congrConsts := false}) only
    [map_sum,map_smul,nativeCoefficient_coordinate_return P a p u hu]

/-- Earned compatibility of the ACTUAL chartGamma and ACTUAL metric.
The accepted first-kind identity supplies metricVariation; the native
coefficient return identifies the very same coefficients with chartGamma. -/
theorem chartMetric_compatible (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (v w z : E4) :
    fderiv ℝ (chartMetric P a p) u v w z=
      chartMetric P a p u (chartGamma P a p u v w) z+
      chartMetric P a p u w (chartGamma P a p u v z) := by
  rw [chartMetric_fderiv P a p u hu v w z,
    chartMetric_native_return P a p u hu,chartMetric_native_return P a p u hu,
    push_chartGamma P a p u hu,push_chartGamma P a p u hu]
  exact (correction_metricVariation P a p u hu v w z).symm

/-- Literal coordinate norm, with no sign restriction. -/
noncomputable def coordinateEnergy (a : Piece) (p : Sphere)
    (q v : ℝ → E4) (t : ℝ) : ℝ :=
  chartMetric P a p (q t) (v t) (v t)

/-- Literal native metric evaluated on the actual parameter differential.
The definition contains no target-membership proof or conserved quantity. -/
noncomputable def nativeEnergy (a : Piece) (p : Sphere)
    (q v : ℝ → E4) (t : ℝ) : ℝ :=
  metric P (allParameter P a p (q t))
    (mfderiv CoordinateModel ProductModel (allParameter P a p) (q t) (v t))
    (mfderiv CoordinateModel ProductModel (allParameter P a p) (q t) (v t))

theorem nativeEnergy_coordinate_return (a : Piece) (p : Sphere)
    (q v : ℝ → E4) (t : ℝ) (ht : q t∈(allChart P a p).target) :
    nativeEnergy P a p q v t=coordinateEnergy P a p q v t := by
  unfold nativeEnergy coordinateEnergy
  rw [chartMetric_native_return P a p (q t) ht]
  rfl

/-- Pointwise chain rule for ANY actual chart-spray trajectory. The
derivative alphabet is q'=v, v'=-chartGamma(q)(v,v), within an arbitrary
real time set. Actual target membership earns the derivative of g. -/
theorem coordinateEnergy_hasDerivWithinAt_zero (a : Piece) (p : Sphere)
    (q v : ℝ → E4) (s : Set ℝ) (t : ℝ)
    (ht : q t∈(allChart P a p).target)
    (hq : HasDerivWithinAt q (v t) s t)
    (hv : HasDerivWithinAt v (-chartGamma P a p (q t) (v t) (v t)) s t) :
    HasDerivWithinAt (coordinateEnergy P a p q v) 0 s t := by
  have hg := ((chartMetric_contDiffAt P a p (q t) ht).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivWithinAt t hq
  have h := (hg.clm_apply hv).clm_apply hv
  have hz :
      (fderiv ℝ (chartMetric P a p) (q t) (v t) (v t)+
        chartMetric P a p (q t) (-chartGamma P a p (q t) (v t) (v t))) (v t)+
        chartMetric P a p (q t) (v t) (-chartGamma P a p (q t) (v t) (v t))=0 := by
    rw [ContinuousLinearMap.add_apply,chartMetric_compatible P a p (q t) ht]
    simp (config := {congrConsts := false}) only [map_neg,ContinuousLinearMap.neg_apply]
    ring
  exact h.congr_deriv hz

/-- The same zero derivative for the literal native pairing. The full
trajectory remains in the actual chart target, so the return is valid on
the whole time set, not merely at its center. -/
theorem nativeEnergy_hasDerivWithinAt_zero (a : Piece) (p : Sphere)
    (q v : ℝ → E4) (s : Set ℝ) (t : ℝ) (ht : t∈s)
    (hQ : ∀ τ∈s,q τ∈(allChart P a p).target)
    (hq : HasDerivWithinAt q (v t) s t)
    (hv : HasDerivWithinAt v (-chartGamma P a p (q t) (v t) (v t)) s t) :
    HasDerivWithinAt (nativeEnergy P a p q v) 0 s t := by
  apply (coordinateEnergy_hasDerivWithinAt_zero P a p q v s t (hQ t ht) hq hv).congr_of_mem
    (fun τ hτ => nativeEnergy_coordinate_return P a p q v τ (hQ τ hτ)) ht

private theorem constant_on_closed_interval (f : ℝ → ℝ) (l r : ℝ)
    (hf : ∀ t∈Icc l r,HasDerivWithinAt f 0 (Icc l r) t) :
    ∀ t∈Icc l r,f t=f l := by
  apply constant_of_has_deriv_right_zero
  · exact fun t ht => (hf t ht).continuousWithinAt
  · intro t ht
    exact (hf t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- Conservation on a real CLOSED interval. Derivatives within the
interval suffice, including both endpoints; no open-time extension is
assumed. The target is every actual chart target with no extra narrowing. -/
theorem coordinateEnergy_conserved (a : Piece) (p : Sphere) (q v : ℝ → E4)
    (l r t₀ : ℝ) (ht₀ : t₀∈Icc l r)
    (hQ : ∀ t∈Icc l r,q t∈(allChart P a p).target)
    (hq : ∀ t∈Icc l r,HasDerivWithinAt q (v t) (Icc l r) t)
    (hv : ∀ t∈Icc l r,HasDerivWithinAt v
      (-chartGamma P a p (q t) (v t) (v t)) (Icc l r) t) :
    ∀ t∈Icc l r,coordinateEnergy P a p q v t=coordinateEnergy P a p q v t₀ := by
  have hc := constant_on_closed_interval (coordinateEnergy P a p q v) l r
    (fun t ht => coordinateEnergy_hasDerivWithinAt_zero P a p q v (Icc l r) t
      (hQ t ht) (hq t ht) (hv t ht))
  exact fun t ht => (hc t ht).trans (hc t₀ ht₀).symm

/-- Conservation of the LITERAL native metric norm in the entire native
tangent fiber, returned via the actual parameter differential. -/
theorem nativeEnergy_conserved (a : Piece) (p : Sphere) (q v : ℝ → E4)
    (l r t₀ : ℝ) (ht₀ : t₀∈Icc l r)
    (hQ : ∀ t∈Icc l r,q t∈(allChart P a p).target)
    (hq : ∀ t∈Icc l r,HasDerivWithinAt q (v t) (Icc l r) t)
    (hv : ∀ t∈Icc l r,HasDerivWithinAt v
      (-chartGamma P a p (q t) (v t) (v t)) (Icc l r) t) :
    ∀ t∈Icc l r,nativeEnergy P a p q v t=nativeEnergy P a p q v t₀ := by
  have hc := constant_on_closed_interval (nativeEnergy P a p q v) l r
    (fun t ht => nativeEnergy_hasDerivWithinAt_zero P a p q v (Icc l r) t ht hQ
      (hq t ht) (hv t ht))
  exact fun t ht => (hc t ht).trans (hc t₀ ht₀).symm

/-- Strictly negative initial native norm stays strictly negative on the
whole closed time interval. No time orientation or completeness premise. -/
theorem native_timelike_preserved (a : Piece) (p : Sphere) (q v : ℝ → E4)
    (l r t₀ : ℝ) (ht₀ : t₀∈Icc l r)
    (hQ : ∀ t∈Icc l r,q t∈(allChart P a p).target)
    (hq : ∀ t∈Icc l r,HasDerivWithinAt q (v t) (Icc l r) t)
    (hv : ∀ t∈Icc l r,HasDerivWithinAt v
      (-chartGamma P a p (q t) (v t) (v t)) (Icc l r) t)
    (hneg : nativeEnergy P a p q v t₀<0) :
    ∀ t∈Icc l r,nativeEnergy P a p q v t<0 := by
  intro t ht
  rw [nativeEnergy_conserved P a p q v l r t₀ ht₀ hQ hq hv t ht]
  exact hneg

/-- The identical strict-sign preservation for the actual coordinate
metric; this is the same native norm by nativeEnergy_coordinate_return. -/
theorem coordinate_timelike_preserved (a : Piece) (p : Sphere) (q v : ℝ → E4)
    (l r t₀ : ℝ) (ht₀ : t₀∈Icc l r)
    (hQ : ∀ t∈Icc l r,q t∈(allChart P a p).target)
    (hq : ∀ t∈Icc l r,HasDerivWithinAt q (v t) (Icc l r) t)
    (hv : ∀ t∈Icc l r,HasDerivWithinAt v
      (-chartGamma P a p (q t) (v t) (v t)) (Icc l r) t)
    (hneg : coordinateEnergy P a p q v t₀<0) :
    ∀ t∈Icc l r,coordinateEnergy P a p q v t<0 := by
  intro t ht
  rw [coordinateEnergy_conserved P a p q v l r t₀ ht₀ hQ hq hv t ht]
  exact hneg

end SixBirdsQGGR.Continuum.C2GeodesicMetricConservation
end
