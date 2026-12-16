import SixBirdsQGGR.Continuum.KerrNativeLocalConnection
import SixBirdsQGGR.Continuum.KerrEquatorialDerivativeBridges
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! P5200 SOURCE ONLY, original V2.C2.FAMILY. Native nondegeneracy earns
actual coordinate metric-operator invertibility; Banach inverse calculus
earns analytic inverse/Christoffel variation and the actual native output
field mapping law. Only ACCEPTED parents are used. P5195 is not imported.
No compiler/checker/generator run; root owns qualification.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function
open scoped BigOperators Topology Manifold ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrNativeConnectionVariation
open C2GlobalSphere C2KerrCornerAttachment C2CarterRegularEF.Patches
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates C2KerrRingCurvature
open C2KerrEquatorialDerivativeBridges C2KerrNativeMusicalChristoffel C2KerrNativeLocalConnection
variable (P : C2KerrCornerAttachment.Parameters)

noncomputable def rankOne (i j : Fin 4) : E4 →L[ℝ] E4 :=
  (ContinuousLinearMap.proj (R := ℝ) j).smulRight (coordinateVector i)

/-- Actual full-metric lowering operator, expressed by rank-one linear maps
only to make its operator-norm regularity explicit. No positive metric. -/
noncomputable def metricOperator (c : Chart) (x : E4) : E4 →L[ℝ] E4 :=
  ∑ i,∑ j,fullMetric (chartSign c) P.M P.a x i j • rankOne i j

theorem metricOperator_apply (c : Chart) (x u : E4) (i : Fin 4) :
    metricOperator P c x u i=∑ j,fullMetric (chartSign c) P.M P.a x i j*u j := by
  simp (config := {congrConsts := false})
    [metricOperator,rankOne,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
     ContinuousLinearMap.smulRight_apply,coordinateVector,Finset.sum_apply,Pi.smul_apply,
     smul_eq_mul,mul_ite]

/-- Exact relation to the actual native metric, for every tangent pair. -/
theorem metricOperator_native_pairing (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (u v : E4) :
    metric P (attachedEuler P c x) (attachedDerivativeEquiv P c x hx hθ u)
      (attachedDerivativeEquiv P c x hx hθ v)=∑ i,u i*metricOperator P c x v i := by
  change metric P (attachedEuler P c x)
    (mfderiv CoordinateModel NativeModel (attachedEuler P c) x u)
    (mfderiv CoordinateModel NativeModel (attachedEuler P c) x v)=_
  rw [attachedEuler_fullMetric_return P c x u v hx]
  apply Finset.sum_congr rfl
  intro i hi
  rw [metricOperator_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem metricOperator_kernel (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (u : E4)
    (hu : metricOperator P c x u=0) : u=0 := by
  have hn : attachedDerivativeEquiv P c x hx hθ u=0 := by
    apply metric_nondegenerate P (attachedEuler P c x)
    intro Z
    obtain ⟨v,rfl⟩ := (attachedDerivativeEquiv P c x hx hθ).surjective Z
    rw [metric_symmetric,metricOperator_native_pairing P c x hx hθ,hu]
    simp (config := {congrConsts := false})
  apply (attachedDerivativeEquiv P c x hx hθ).injective
  rw [hn,map_zero]

theorem metricOperator_bijective (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) :
    Bijective (metricOperator P c x) := by
  have hi : Injective (metricOperator P c x) := by
    intro u v huv
    have hz : metricOperator P c x (u-v)=0 := by rw [map_sub,huv,sub_self]
    exact sub_eq_zero.mp (metricOperator_kernel P c x hx hθ (u-v) hz)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp hi⟩

noncomputable def metricOperatorEquiv (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) : E4 ≃L[ℝ] E4 :=
  (LinearEquiv.ofBijective (metricOperator P c x).toLinearMap
    (metricOperator_bijective P c x hx hθ)).toContinuousLinearEquiv

theorem metricOperator_isInvertible (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) :
    (metricOperator P c x).IsInvertible :=
  ⟨metricOperatorEquiv P c x hx hθ,rfl⟩

theorem regular_Sigma_ne_zero (x : E4) (hx : x∈eulerRegularSet P) : Sigma P.a x≠0 :=
  ne_of_gt ((eulerRegularSet_formula P x).mp hx)

theorem metricOperator_contDiffAt (c : Chart) (x : E4) (hx : x∈eulerRegularSet P) :
    ContDiffAt ℝ ω (metricOperator P c) x := by
  change ContDiffAt ℝ ω
    (fun y => ∑ i,∑ j,fullMetric (chartSign c) P.M P.a y i j • rankOne i j) x
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  exact ((fullMetric_analyticAt (chartSign c) P.M P.a x i j
    (regular_Sigma_ne_zero P x hx)).contDiffAt).smul_const (rankOne i j)

noncomputable def inverseMetricOperator (c : Chart) (x : E4) : E4 →L[ℝ] E4 :=
  (metricOperator P c x).inverse

/-- Inverse variation is proved by the actual Banach operator-inversion
  theorem at the native-earned invertible operator. It is not a premise. -/
theorem inverseMetricOperator_contDiffAt (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) :
    ContDiffAt ℝ ω (inverseMetricOperator P c) x :=
  (metricOperator_isInvertible P c x hx hθ).contDiffAt_map_inverse.comp x
    (metricOperator_contDiffAt P c x hx)

theorem inverseMetricOperator_analyticAt (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) :
    AnalyticAt ℝ (inverseMetricOperator P c) x :=
  (inverseMetricOperator_contDiffAt P c x hx hθ).analyticAt

noncomputable def lowerVector (c : Chart) (x : E4) (b d : Fin 4) : E4 :=
  fun e => actualFirstKind (chartSign c) P.M P.a x e b d
noncomputable def christoffelCoordinates (c : Chart) (x : E4) (b d : Fin 4) : E4 :=
  inverseMetricOperator P c x (lowerVector P c x b d)

theorem lowerVector_contDiffAt (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (b d : Fin 4) :
    ContDiffAt ℝ ω (fun y => lowerVector P c y b d) x := by
  apply contDiffAt_pi.mpr
  intro e
  have h₁ : ContDiffAt ℝ ω (fun y => actualFirstJet (chartSign c) P.M P.a y b e d) x :=
    (actualFirstJet_analyticAt _ _ _ x b e d (regular_Sigma_ne_zero P x hx)).contDiffAt
  have h₂ : ContDiffAt ℝ ω (fun y => actualFirstJet (chartSign c) P.M P.a y d e b) x :=
    (actualFirstJet_analyticAt _ _ _ x d e b (regular_Sigma_ne_zero P x hx)).contDiffAt
  have h₃ : ContDiffAt ℝ ω (fun y => actualFirstJet (chartSign c) P.M P.a y e b d) x :=
    (actualFirstJet_analyticAt _ _ _ x e b d (regular_Sigma_ne_zero P x hx)).contDiffAt
  exact ((h₁.add h₂).sub h₃).div_const 2

theorem christoffelCoordinates_contDiffAt (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (b d : Fin 4) :
    ContDiffAt ℝ ω (fun y => christoffelCoordinates P c y b d) x :=
  (inverseMetricOperator_contDiffAt P c x hx hθ).clm_apply (lowerVector_contDiffAt P c x hx b d)

theorem christoffelCoordinates_analyticAt (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (b d : Fin 4) :
    AnalyticAt ℝ (fun y => christoffelCoordinates P c y b d) x :=
  (christoffelCoordinates_contDiffAt P c x hx hθ b d).analyticAt

/-- Actual native Christoffel coefficients on the ENTIRE regular nonpolar
domain, earned by unique native metric lifting; no identification premise. -/
theorem nativeChristoffel_coordinate_return (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (b d : Fin 4) :
    nativeChristoffel P c x hx hθ b d=
      attachedDerivativeEquiv P c x hx hθ (christoffelCoordinates P c x b d) := by
  symm
  apply nativeChristoffel_unique P c x hx hθ b d
  intro u
  rw [metric_symmetric,metricOperator_native_pairing P c x hx hθ]
  change (∑ i,u i*metricOperator P c x
    ((metricOperator P c x).inverse (lowerVector P c x b d)) i)=_
  rw [(metricOperator_isInvertible P c x hx hθ).self_apply_inverse]
  apply Finset.sum_congr rfl
  intro i hi
  change u i*actualFirstKind (chartSign c) P.M P.a x i b d=_
  ring

/-- Actual coordinate writing of the ACCEPTED native operator. The return
below is proved for every field before any regularity claim is made. -/
noncomputable def outputCoordinates (c : Chart) (U V : Field P) (x : E4) : E4 :=
  fderiv ℝ (pulled P c V) x (pulled P c U x)+
    ∑ b,∑ d,(pulled P c U x b*pulled P c V x d) • christoffelCoordinates P c x b d

theorem localCovariant_coordinate_return (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V : Field P) :
    localCovariant P c x hx hθ U V=
      attachedDerivativeEquiv P c x hx hθ (outputCoordinates P c U V x) := by
  unfold localCovariant correction outputCoordinates
  simp (config := {congrConsts := false}) only [map_add,map_sum,map_smul,nativeChristoffel_coordinate_return P c x hx hθ]

theorem pulled_contDiffAt_order (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (m : WithTop ℕ∞) (hm : m+1≤ ω) (V : Field P)
    (hV : ContMDiffAt NativeModel NativeModel.tangent m
      (fun z => (V z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x)) :
    ContDiffAt ℝ m (pulled P c V) x := by
  have h := hV.mpullback_vectorField_preimage (attachedEuler_analyticAt P c x hx)
    (Euler_mfderiv_isInvertible P c x hx hθ) hm
  exact contMDiffAt_vectorSpace_iff_contDiffAt.mp h

/-- Exact finite-order mapping law: native C^n in slot one and native
C^(n+1) in slot two give C^n actual output coefficients. -/
theorem outputCoordinates_contDiffAt (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (n : ℕ) (U V : Field P)
    (hU : ContMDiffAt NativeModel NativeModel.tangent n
      (fun z => (U z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x))
    (hV : ContMDiffAt NativeModel NativeModel.tangent (n+1:ℕ)
      (fun z => (V z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x)) :
    ContDiffAt ℝ n (outputCoordinates P c U V) x := by
  have hu := pulled_contDiffAt_order P c x hx hθ (n:WithTop ℕ∞) (by simp) U hU
  have hv := pulled_contDiffAt_order P c x hx hθ ((n+1:ℕ):WithTop ℕ∞) (by simp) V hV
  have hvn : ContDiffAt ℝ n (pulled P c V) x := hv.of_le (by exact_mod_cast Nat.le_succ n)
  have hder : ContDiffAt ℝ n
      (fun y => fderiv ℝ (pulled P c V) y (pulled P c U y)) x :=
    (hv.fderiv_right (m := (n:WithTop ℕ∞)) (by simp)).clm_apply hu
  have hcor : ContDiffAt ℝ n (fun y => ∑ b,∑ d,
      (pulled P c U y b*pulled P c V y d) • christoffelCoordinates P c y b d) x := by
    apply ContDiffAt.sum
    intro b hb
    apply ContDiffAt.sum
    intro d hd
    exact ((contDiffAt_pi.mp hu b).mul (contDiffAt_pi.mp hvn d)).smul
      ((christoffelCoordinates_contDiffAt P c x hx hθ b d).of_le (by simp))
  exact hder.add hcor

/-- Actual derivative of the EARNED inverse, from differentiating the actual
neighborhood left-inverse identity; no inverse derivative field is supplied. -/
theorem inverse_mfderiv_center (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) :
    mfderiv NativeModel CoordinateModel (attachedEulerInverse P c x hθ) (attachedEuler P c x)=
      (attachedDerivativeEquiv P c x hx hθ).symm.toContinuousLinearMap := by
  have hf := (attachedEuler_analyticAt P c x hx).mdifferentiableAt (by simp)
  have hi := (attachedEulerInverse_analyticAt P c x hx hθ).mdifferentiableAt (by simp)
  have he := attachedEulerInverse_left P c x hx hθ
  ext X
  obtain ⟨u,rfl⟩ := (attachedDerivativeEquiv P c x hx hθ).surjective X
  change mfderiv NativeModel CoordinateModel (attachedEulerInverse P c x hθ)
      (attachedEuler P c x) (attachedDerivativeEquiv P c x hx hθ u)=
    (attachedDerivativeEquiv P c x hx hθ).symm (attachedDerivativeEquiv P c x hx hθ u)
  rw [ContinuousLinearEquiv.symm_apply_apply,attachedDerivativeEquiv_apply]
  calc
    _=mfderiv CoordinateModel CoordinateModel
        (attachedEulerInverse P c x hθ ∘ attachedEuler P c) x u :=
      (mfderiv_comp_apply x hi hf u).symm
    _=u := by rw [he.mfderiv_eq,mfderiv_id]; rfl

theorem inverse_mfderiv_isInvertible_center (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) :
    (mfderiv NativeModel CoordinateModel (attachedEulerInverse P c x hθ) (attachedEuler P c x)).IsInvertible :=
  ⟨(attachedDerivativeEquiv P c x hx hθ).symm,(inverse_mfderiv_center P c x hx hθ).symm⟩

/-- Native pushforward through the actual inverse is itself Mathlib's
actual vector-field pullback; no disconnected component-to-native alias. -/
noncomputable def inversePush (c : Chart) (x : E4) (hθ : Real.sin (x 2)≠0) (A : E4 → E4) : Field P :=
  VectorField.mpullback NativeModel CoordinateModel (attachedEulerInverse P c x hθ) A

theorem inversePush_contMDiffAt (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (m : WithTop ℕ∞) (hm : m+1≤ ω) (A : E4 → E4) (hA : ContDiffAt ℝ m A x) :
    ContMDiffAt NativeModel NativeModel.tangent m
      (fun z => (inversePush P c x hθ A z : TangentBundle NativeModel (Attached P)))
      (attachedEuler P c x) := by
  have ha : ContMDiffAt CoordinateModel CoordinateModel.tangent m
      (fun y => (⟨y,A y⟩ : TangentBundle CoordinateModel E4))
      (attachedEulerInverse P c x hθ (attachedEuler P c x)) := by
    rw [attachedEulerInverse_value P c x hx hθ]
    exact contMDiffAt_vectorSpace_iff_contDiffAt.mpr hA
  exact ha.mpullback_vectorField_preimage (attachedEulerInverse_analyticAt P c x hx hθ)
    (inverse_mfderiv_isInvertible_center P c x hx hθ) hm

/-- The actual inverse-push field is the ACCEPTED actual native output
field on a genuine neighborhood, not merely equal at the center. -/
theorem inversePush_output_eventuallyEq (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V : Field P) :
    inversePush P c x hθ (outputCoordinates P c U V)=ᶠ[𝓝 (attachedEuler P c x)]
      localNativeCovariant P c x hθ U V := by
  have hH := attachedEulerInverse_analyticAt P c x hx hθ
  have hHn := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hH
  have hRn := (attachedEulerInverse_right P c x hx hθ).eventuallyEq_nhds
  filter_upwards [localNative_domain_eventually P c x hx hθ,hHn,hRn] with z hz hzH hzR
  generalize hy : attachedEulerInverse P c x hθ z=y at *
  change y∈eulerRegularSet P ∧ Real.sin (y 2)≠0 ∧ attachedEuler P c y=z at hz
  rcases hz with ⟨hyr,hyθ,hfy⟩
  subst z
  let E := attachedDerivativeEquiv P c y hyr hyθ
  have hInv : mfderiv NativeModel CoordinateModel (attachedEulerInverse P c x hθ)
      (attachedEuler P c y)=E.symm.toContinuousLinearMap := by
    ext Z
    apply E.injective
    have hf : MDifferentiableAt CoordinateModel NativeModel (attachedEuler P c)
        (attachedEulerInverse P c x hθ (attachedEuler P c y)) := by
      rw [hy]
      exact (attachedEuler_analyticAt P c y hyr).mdifferentiableAt (by simp)
    have hc := mfderiv_comp_apply (attachedEuler P c y) hf
      (hzH.mdifferentiableAt (by simp)) Z
    rw [hy] at hc
    calc
      _=mfderiv NativeModel NativeModel
          (attachedEuler P c ∘ attachedEulerInverse P c x hθ) (attachedEuler P c y) Z := hc.symm
      _=Z := by rw [hzR.mfderiv_eq,mfderiv_id]; rfl
      _=E (E.symm Z) := (E.apply_symm_apply Z).symm
  have hlocal : localNativeCovariant P c x hθ U V (attachedEuler P c y)=
      localCovariant P c y hyr hyθ U V := by
    let q := attachedEulerInverse P c x hθ (attachedEuler P c y)
    have hq : q=y := hy
    have hqr : q∈eulerRegularSet P := by rw [hq]; exact hyr
    have hqt : Real.sin (q 2)≠0 := by rw [hq]; exact hyθ
    have hs : (⟨q,hqr,hqt⟩ : {r : E4 // r∈eulerRegularSet P ∧ Real.sin (r 2)≠0})=
        ⟨y,hyr,hyθ⟩ := Subtype.ext hq
    have hv := congrArg (fun r : {r : E4 // r∈eulerRegularSet P ∧ Real.sin (r 2)≠0} =>
      (localCovariant P c r.1 r.2.1 r.2.2 U V : E2 × E2)) hs
    simp (config := {congrConsts := false}) only [localNativeCovariant,hy]
    simp (config := {congrConsts := false}) [hyr,hyθ]
    exact hv
  change (mfderiv NativeModel CoordinateModel (attachedEulerInverse P c x hθ)
    (attachedEuler P c y)).inverse
      (outputCoordinates P c U V (attachedEulerInverse P c x hθ (attachedEuler P c y)))=_
  rw [hInv,ContinuousLinearMap.inverse_equiv,hy,hlocal,
    localCovariant_coordinate_return P c y hyr hyθ]
  rfl

/-- Actual native OUTPUT SECTION mapping law at every regular nonpolar
point: U C^n and V C^(n+1) imply the fixed local native output is C^n.
The transfer uses neighborhood equality of actual native sections. -/
theorem localNativeCovariant_contMDiffAt (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (n : ℕ) (U V : Field P)
    (hU : ContMDiffAt NativeModel NativeModel.tangent n
      (fun z => (U z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x))
    (hV : ContMDiffAt NativeModel NativeModel.tangent (n+1:ℕ)
      (fun z => (V z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x)) :
    ContMDiffAt NativeModel NativeModel.tangent n
      (fun z => (localNativeCovariant P c x hθ U V z : TangentBundle NativeModel (Attached P)))
      (attachedEuler P c x) := by
  have hcoord := outputCoordinates_contDiffAt P c x hx hθ n U V hU hV
  have hpush := inversePush_contMDiffAt P c x hx hθ (n:WithTop ℕ∞) (by simp)
    (outputCoordinates P c U V) hcoord
  apply hpush.congr_of_eventuallyEq
  filter_upwards [inversePush_output_eventuallyEq P c x hx hθ U V] with z hz
  exact congrArg (fun w : GlobalNative P z => (w : TangentBundle NativeModel (Attached P))) hz.symm

end SixBirdsQGGR.Continuum.C2KerrNativeConnectionVariation
end
