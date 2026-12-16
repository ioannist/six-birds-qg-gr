import SixBirdsQGGR.Continuum.KerrNativeLocalConnection
import SixBirdsQGGR.Continuum.KerrEquatorialDerivativeBridges
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! P5195 SOURCE ONLY, original V2.C2.FAMILY. Genuine arbitrary-native-field
metric compatibility. P5190 is a SOURCE-ONLY parent pending root acceptance.
The native scalar is literally metric P z (V z) (W z). Its differentiability
and derivative are constructed, never supplied as an endpoint premise.
No global gluing, regular output-field variation, Riemann or naturality claim.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function
open scoped BigOperators Topology Manifold ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrNativeFieldMetricCompatibility
open C2GlobalSphere C2KerrCornerAttachment C2CarterRegularEF.Patches
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates C2KerrRingCurvature
open C2KerrEquatorialDerivativeBridges C2KerrNativeMusicalChristoffel C2KerrNativeLocalConnection
variable (P : C2KerrCornerAttachment.Parameters)

/-- The literal actual native scalar pairing, with no coordinate replacement
in its definition. -/
noncomputable def fieldPair (V W : Field P) (z : Attached P) : ℝ :=
  metric P z (V z) (W z)

noncomputable def coordinateFieldPair (c : Chart) (V W : Field P) (x : E4) : ℝ :=
  ∑ i,∑ j,fullMetric (chartSign c) P.M P.a x i j*pulled P c V x i*pulled P c W x j

theorem component_hasFDerivAt (v : E4 → E4) (x : E4)
    (hv : DifferentiableAt ℝ v x) (i : Fin 4) :
    HasFDerivAt (fun y => v y i)
      ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ v x)) x := by
  let L : E4 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hL : HasFDerivAt (fun z : E4 => z i) L (v x) := L.hasFDerivAt
  exact hL.comp x hv.hasFDerivAt

theorem component_fderiv (v : E4 → E4) (x : E4)
    (hv : DifferentiableAt ℝ v x) (i : Fin 4) (u : E4) :
    fderiv ℝ (fun y => v y i) x u=(fderiv ℝ v x u) i := by
  rw [(component_hasFDerivAt v x hv i).fderiv]
  rfl

/-- Genuine finite product differentiation, prior to using any connection
identity. Functions and their actual derivatives are ordinary real functions. -/
theorem triple_product_fderiv (f g h : E4 → ℝ) (x u : E4)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) :
    fderiv ℝ (fun y => f y*g y*h y) x u=
      fderiv ℝ f x u*g x*h x+f x*fderiv ℝ g x u*h x+f x*g x*fderiv ℝ h x u := by
  have hprod := fderiv_fun_mul (hf.mul hg) hh
  change fderiv ℝ (fun y : E4 => f y*g y*h y) x=_ at hprod
  have hpair := fderiv_fun_mul hf hg
  change fderiv ℝ (f*g) x=_ at hpair
  rw [hprod,hpair]
  simp (config := {congrConsts := false}) only
    [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Pi.mul_apply]
  ring

theorem finite_pair_differentiable (g : E4 → Mat) (v w : E4 → E4) (x : E4)
    (hg : ∀ i j,DifferentiableAt ℝ (fun y => g y i j) x)
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    DifferentiableAt ℝ (fun y => ∑ i,∑ j,g y i j*v y i*w y j) x := by
  apply DifferentiableAt.fun_sum
  intro i hi
  apply DifferentiableAt.fun_sum
  intro j hj
  exact ((hg i j).mul (component_hasFDerivAt v x hv i).differentiableAt).mul
    (component_hasFDerivAt w x hw j).differentiableAt

theorem finite_pair_fderiv (g : E4 → Mat) (v w : E4 → E4) (x u : E4)
    (hg : ∀ i j,DifferentiableAt ℝ (fun y => g y i j) x)
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    fderiv ℝ (fun y => ∑ i,∑ j,g y i j*v y i*w y j) x u=
      (∑ i,∑ j,fderiv ℝ (fun y => g y i j) x u*v x i*w x j)+
      (∑ i,∑ j,g x i j*(fderiv ℝ v x u) i*w x j)+
      (∑ i,∑ j,g x i j*v x i*(fderiv ℝ w x u) j) := by
  have hvi := fun i => (component_hasFDerivAt v x hv i).differentiableAt
  have hwj := fun j => (component_hasFDerivAt w x hw j).differentiableAt
  have hterm : ∀ i j,DifferentiableAt ℝ (fun y => g y i j*v y i*w y j) x :=
    fun i j => ((hg i j).mul (hvi i)).mul (hwj j)
  have hrow : ∀ i,DifferentiableAt ℝ (fun y => ∑ j,g y i j*v y i*w y j) x :=
    fun i => DifferentiableAt.fun_sum (fun j hj => hterm i j)
  calc
    _=∑ i,∑ j,(fderiv ℝ (fun y => g y i j) x u*v x i*w x j+
        g x i j*(fderiv ℝ v x u) i*w x j+
        g x i j*v x i*(fderiv ℝ w x u) j) := by
      rw [fderiv_fun_sum (fun i hi => hrow i)]
      simp (config := {congrConsts := false}) only [ContinuousLinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [fderiv_fun_sum (fun j hj => hterm i j)]
      simp (config := {congrConsts := false}) only [ContinuousLinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro j hj
      rw [triple_product_fderiv _ _ _ x u (hg i j) (hvi i) (hwj j),
        component_fderiv v x hv i u,component_fderiv w x hw j u]
    _=_ := by simp (config := {congrConsts := false}) only [Finset.sum_add_distrib] <;> ring

theorem coordinateVector_sum (u : E4) : (∑ k,u k • coordinateVector k)=u := by
  ext j
  simp (config := {congrConsts := false})
    [coordinateVector,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

theorem linear_coordinates (L : E4 →L[ℝ] ℝ) (u : E4) :
    L u=∑ k,u k*L (coordinateVector k) := by
  conv_lhs => rw [←coordinateVector_sum u]
  simp (config := {congrConsts := false}) only [map_sum,map_smul,smul_eq_mul]

/-- The exact Function.update derivative agrees with the actual Frechet
derivative on the actual coordinate basis, derived by the chain rule. -/
theorem coordinateD_fderiv (f : E4 → ℝ) (x : E4)
    (hf : DifferentiableAt ℝ f x) (k : Fin 4) :
    coordinateD f x k=fderiv ℝ f x (coordinateVector k) := by
  have hb : Pi.single k (1:ℝ)=coordinateVector k := by
    ext j
    by_cases hj : j=k <;> simp (config := {congrConsts := false}) [coordinateVector,Pi.single_apply,hj]
  have hh : HasFDerivAt f (fderiv ℝ f x) (Function.update x k (x k)) := by
    simpa (config := {congrConsts := false}) only [Function.update_eq_self] using hf.hasFDerivAt
  have hd := HasFDerivAt.comp_hasDerivAt (x k) (f := Function.update x k)
    hh (hasDerivAt_update x k (x k))
  change deriv (fun z => f (Function.update x k z)) (x k)=_
  simpa (config := {congrConsts := false}) only [Function.comp_apply,hb] using hd.deriv

theorem Sigma_ne_zero_of_regular (x : E4) (hx : x∈eulerRegularSet P) : Sigma P.a x≠0 :=
  ne_of_gt ((eulerRegularSet_formula P x).mp hx)

theorem metricEntry_differentiable (c : Chart) (x : E4) (hx : x∈eulerRegularSet P)
    (i j : Fin 4) : DifferentiableAt ℝ (fun y => fullMetric (chartSign c) P.M P.a y i j) x := by
  have hc : ContDiffAt ℝ 1 (fun y => fullMetric (chartSign c) P.M P.a y i j) x :=
    (fullMetric_analyticAt (chartSign c) P.M P.a x i j (Sigma_ne_zero_of_regular P x hx)).contDiffAt
  exact hc.differentiableAt (by norm_num)

theorem metricEntry_fderiv (c : Chart) (x : E4) (hx : x∈eulerRegularSet P)
    (i j : Fin 4) (u : E4) :
    fderiv ℝ (fun y => fullMetric (chartSign c) P.M P.a y i j) x u=
      ∑ b,u b*actualFirstJet (chartSign c) P.M P.a x b i j := by
  rw [linear_coordinates]
  apply Finset.sum_congr rfl
  intro b hb
  rw [←coordinateD_fderiv _ x (metricEntry_differentiable P c x hx i j) b]
  rfl

theorem native_euler_pair (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (u v : E4) :
    metric P (attachedEuler P c x) (attachedDerivativeEquiv P c x hx hθ u)
      (attachedDerivativeEquiv P c x hx hθ v)=
        ∑ i,∑ j,fullMetric (chartSign c) P.M P.a x i j*u i*v j :=
  attachedEuler_fullMetric_return P c x u v hx

theorem fieldPair_pullback_value (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (V W : Field P) :
    fieldPair P V W (attachedEuler P c x)=coordinateFieldPair P c V W x := by
  unfold fieldPair coordinateFieldPair
  rw [←pushed_pulled P c x hx hθ V,←pushed_pulled P c x hx hθ W]
  exact native_euler_pair P c x hx hθ _ _

theorem fieldPair_pullback_eventuallyEq (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (V W : Field P) :
    fieldPair P V W ∘ attachedEuler P c=ᶠ[𝓝 x]coordinateFieldPair P c V W := by
  have hr : ∀ᶠ y in 𝓝 x,y∈eulerRegularSet P := (eulerRegularSet_open P).mem_nhds hx
  have hc : ContinuousAt (fun y : E4 => Real.sin (y 2)) x :=
    Real.continuous_sin.continuousAt.comp (continuous_apply 2).continuousAt
  filter_upwards [hr,hc.eventually_ne hθ] with y hy hyt
  exact fieldPair_pullback_value P c y hy hyt V W

theorem coordinateFieldPair_differentiable (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (V W : Field P)
    (hV : FieldC1At P V (attachedEuler P c x)) (hW : FieldC1At P W (attachedEuler P c x)) :
    DifferentiableAt ℝ (coordinateFieldPair P c V W) x :=
  finite_pair_differentiable _ _ _ x (metricEntry_differentiable P c x hx)
    (pulled_differentiableAt P c x hx hθ V hV) (pulled_differentiableAt P c x hx hθ W hW)

/-- The actual native scalar pairing agrees with the genuine differentiable
coordinate function composed with the EARNED actual inverse on a neighborhood. -/
theorem fieldPair_inverse_eventuallyEq (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (V W : Field P) :
    fieldPair P V W=ᶠ[𝓝 (attachedEuler P c x)]
      coordinateFieldPair P c V W ∘ attachedEulerInverse P c x hθ := by
  filter_upwards [localNative_domain_eventually P c x hx hθ] with z hz
  change fieldPair P V W z=coordinateFieldPair P c V W (attachedEulerInverse P c x hθ z)
  calc
    _=fieldPair P V W (attachedEuler P c (attachedEulerInverse P c x hθ z)) :=
      congrArg (fieldPair P V W) hz.2.2.symm
    _=_ := fieldPair_pullback_value P c _ hz.1 hz.2.1 V W

/-- Native differentiability of the LITERAL scalar pairing is constructed
from native C1 fields, actual coefficient analyticity and the actual inverse. -/
theorem fieldPair_mdifferentiableAt (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (V W : Field P)
    (hV : FieldC1At P V (attachedEuler P c x)) (hW : FieldC1At P W (attachedEuler P c x)) :
    MDifferentiableAt NativeModel 𝓘(ℝ,ℝ) (fieldPair P V W) (attachedEuler P c x) := by
  have hc := coordinateFieldPair_differentiable P c x hx hθ V W hV hW
  have hi := (attachedEulerInverse_analyticAt P c x hx hθ).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt CoordinateModel 𝓘(ℝ,ℝ) (coordinateFieldPair P c V W)
      (attachedEulerInverse P c x hθ (attachedEuler P c x)) := by
    rw [attachedEulerInverse_value P c x hx hθ]
    exact hc.mdifferentiableAt
  exact (hg.comp (attachedEuler P c x) hi).congr_of_eventuallyEq
    (fieldPair_inverse_eventuallyEq P c x hx hθ V W)

/-- Explicit metric coefficient variation; its input is the original actual
coordinate derivative, not a supplied field metric-compatibility identity. -/
noncomputable def metricVariation (c : Chart) (x : E4) (u v w : E4) : ℝ :=
  ∑ b,∑ d,∑ e,u b*v d*w e*actualFirstJet (chartSign c) P.M P.a x b d e

theorem metricVariation_from_directional (c : Chart) (x : E4) (hx : x∈eulerRegularSet P)
    (u v w : E4) :
    (∑ i,∑ j,fderiv ℝ (fun y => fullMetric (chartSign c) P.M P.a y i j) x u*v i*w j)=
      metricVariation P c x u v w := by
  simp_rw (config := {congrConsts := false}) [metricEntry_fderiv P c x hx]
  simp (config := {congrConsts := false}) only [Finset.sum_mul]
  calc
    _=∑ i,∑ b,∑ j,(u b*actualFirstJet (chartSign c) P.M P.a x b i j)*v i*w j := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _=∑ b,∑ i,∑ j,(u b*actualFirstJet (chartSign c) P.M P.a x b i j)*v i*w j :=
      Finset.sum_comm
    _=_ := by
      unfold metricVariation
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem metric_sum_left (z : Attached P) (X : Fin 4 → GlobalNative P z) (Y : GlobalNative P z) :
    metric P z (∑ i,X i) Y=∑ i,metric P z (X i) Y := by
  change metricBilin P z (∑ i,X i) Y=_
  simp (config := {congrConsts := false}) only [map_sum,LinearMap.sum_apply,metricBilin_apply]

theorem correction_pairing (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (u v w : E4) :
    metric P (attachedEuler P c x) (correction P c x hx hθ u v)
      (attachedDerivativeEquiv P c x hx hθ w)=
        ∑ b,∑ d,(u b*v d)*(∑ e,actualFirstKind (chartSign c) P.M P.a x e b d*w e) := by
  unfold correction
  rw [metric_sum_left]
  apply Finset.sum_congr rfl
  intro b hb
  rw [metric_sum_left]
  apply Finset.sum_congr rfl
  intro d hd
  rw [metric_smul_left,nativeChristoffel_pairing]

/-- The native correction absorbs precisely the metric-coefficient part of
the ACTUAL product derivative, after actual field differentiation is earned. -/
theorem correction_metricVariation (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (u v w : E4) :
    metric P (attachedEuler P c x) (correction P c x hx hθ u v)
        (attachedDerivativeEquiv P c x hx hθ w)+
      metric P (attachedEuler P c x) (attachedDerivativeEquiv P c x hx hθ v)
        (correction P c x hx hθ u w)=metricVariation P c x u v w := by
  rw [metric_symmetric P _ (attachedDerivativeEquiv P c x hx hθ v)
    (correction P c x hx hθ u w),correction_pairing,correction_pairing]
  simp (config := {congrConsts := false}) only [Finset.mul_sum]
  have hs : (∑ b,∑ e,∑ d,(u b*w e)*(actualFirstKind (chartSign c) P.M P.a x d b e*v d))=
      ∑ b,∑ d,∑ e,(u b*w e)*(actualFirstKind (chartSign c) P.M P.a x d b e*v d) := by
    apply Finset.sum_congr rfl
    intro b hb
    exact Finset.sum_comm
  rw [hs]
  unfold metricVariation
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  calc
    _=u b*v d*w e*(actualFirstKind (chartSign c) P.M P.a x e b d+
        actualFirstKind (chartSign c) P.M P.a x d b e) := by ring
    _=_ := by
      rw [actualFirstKind_metric_identity,actualFirstJet_symmetric (chartSign c) P.M P.a x b e d]

theorem coordinateFieldPair_fderiv (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (V W : Field P)
    (hV : FieldC1At P V (attachedEuler P c x)) (hW : FieldC1At P W (attachedEuler P c x)) (u : E4) :
    fderiv ℝ (coordinateFieldPair P c V W) x u=
      metricVariation P c x u (pulled P c V x) (pulled P c W x)+
      metric P (attachedEuler P c x)
        (attachedDerivativeEquiv P c x hx hθ (fderiv ℝ (pulled P c V) x u))
        (W (attachedEuler P c x))+
      metric P (attachedEuler P c x) (V (attachedEuler P c x))
        (attachedDerivativeEquiv P c x hx hθ (fderiv ℝ (pulled P c W) x u)) := by
  have hv := pulled_differentiableAt P c x hx hθ V hV
  have hw := pulled_differentiableAt P c x hx hθ W hW
  change fderiv ℝ (fun y => ∑ i,∑ j,fullMetric (chartSign c) P.M P.a y i j*
    pulled P c V y i*pulled P c W y j) x u=_
  rw [finite_pair_fderiv _ _ _ x u (metricEntry_differentiable P c x hx) hv hw,
    metricVariation_from_directional P c x hx]
  rw [←pushed_pulled P c x hx hθ W,←pushed_pulled P c x hx hθ V,
    native_euler_pair,native_euler_pair]

/-- The requested arbitrary-native-field metric compatibility. U is any
native field; only V and W need native C1 regularity. The native scalar
pairing's differentiability is earned above, not a hypothesis. -/
theorem localCovariant_metric_compatible (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V W : Field P)
    (hV : FieldC1At P V (attachedEuler P c x)) (hW : FieldC1At P W (attachedEuler P c x)) :
    mfderiv NativeModel 𝓘(ℝ,ℝ) (fun z => metric P z (V z) (W z))
        (attachedEuler P c x) (U (attachedEuler P c x))=
      metric P (attachedEuler P c x) (localCovariant P c x hx hθ U V) (W (attachedEuler P c x))+
      metric P (attachedEuler P c x) (V (attachedEuler P c x)) (localCovariant P c x hx hθ U W) := by
  have hp := fieldPair_mdifferentiableAt P c x hx hθ V W hV hW
  have he : fderiv ℝ (fieldPair P V W ∘ attachedEuler P c) x=
      fderiv ℝ (coordinateFieldPair P c V W) x :=
    (fieldPair_pullback_eventuallyEq P c x hx hθ V W).fderiv_eq
  change mfderiv NativeModel 𝓘(ℝ,ℝ) (fieldPair P V W)
    (attachedEuler P c x) (U (attachedEuler P c x))=_
  rw [←scalar_fderiv_return P c x hx hθ (fieldPair P V W) U hp,he,
    coordinateFieldPair_fderiv P c x hx hθ V W hV hW]
  have hc := correction_metricVariation P c x hx hθ
    (pulled P c U x) (pulled P c V x) (pulled P c W x)
  rw [pushed_pulled P c x hx hθ W,pushed_pulled P c x hx hθ V] at hc
  unfold localCovariant
  rw [metric_add_left,metric_add_right]
  rw [←hc]
  abel

theorem localNativeCovariant_metric_compatible_center (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V W : Field P)
    (hV : FieldC1At P V (attachedEuler P c x)) (hW : FieldC1At P W (attachedEuler P c x)) :
    mfderiv NativeModel 𝓘(ℝ,ℝ) (fun z => metric P z (V z) (W z))
        (attachedEuler P c x) (U (attachedEuler P c x))=
      metric P (attachedEuler P c x)
        (localNativeCovariant P c x hθ U V (attachedEuler P c x)) (W (attachedEuler P c x))+
      metric P (attachedEuler P c x) (V (attachedEuler P c x))
        (localNativeCovariant P c x hθ U W (attachedEuler P c x)) := by
  rw [localNativeCovariant_center P c x hx hθ,localNativeCovariant_center P c x hx hθ]
  exact localCovariant_metric_compatible P c x hx hθ U V W hV hW

/-- The same actual-field identity holds at EVERY native point of an earned
neighborhood for the FIXED anchored native operator, whenever V,W are C1
at that point. No inverse law or desired derivative identity is a premise. -/
theorem localNativeCovariant_metric_compatible_neighborhood (c : Chart) (x₀ : E4)
    (hx₀ : x₀∈eulerRegularSet P) (hθ₀ : Real.sin (x₀ 2)≠0) :
    ∀ᶠ z in 𝓝 (attachedEuler P c x₀),∀ U V W : Field P,
      FieldC1At P V z → FieldC1At P W z →
      mfderiv NativeModel 𝓘(ℝ,ℝ) (fun q => metric P q (V q) (W q)) z (U z)=
        metric P z (localNativeCovariant P c x₀ hθ₀ U V z) (W z)+
        metric P z (V z) (localNativeCovariant P c x₀ hθ₀ U W z) := by
  filter_upwards [localNative_domain_eventually P c x₀ hx₀ hθ₀] with z hz
  generalize hy : attachedEulerInverse P c x₀ hθ₀ z=y at *
  change y∈eulerRegularSet P ∧ Real.sin (y 2)≠0 ∧ attachedEuler P c y=z at hz
  rcases hz with ⟨hyr,hyθ,hfy⟩
  subst z
  have hop (A B : Field P) :
      localNativeCovariant P c x₀ hθ₀ A B (attachedEuler P c y)=
        localCovariant P c y hyr hyθ A B := by
    let r := attachedEulerInverse P c x₀ hθ₀ (attachedEuler P c y)
    have hr : r=y := hy
    have hrr : r∈eulerRegularSet P := by rw [hr]; exact hyr
    have hrθ : Real.sin (r 2)≠0 := by rw [hr]; exact hyθ
    have hs : (⟨r,hrr,hrθ⟩ : {q : E4 // q∈eulerRegularSet P ∧ Real.sin (q 2)≠0})=
        ⟨y,hyr,hyθ⟩ := Subtype.ext hr
    have hv := congrArg
      (fun q : {q : E4 // q∈eulerRegularSet P ∧ Real.sin (q 2)≠0} =>
        (localCovariant P c q.1 q.2.1 q.2.2 A B : E2 × E2)) hs
    simp (config := {congrConsts := false}) only [localNativeCovariant,hy]
    simp (config := {congrConsts := false}) [hyr,hyθ]
    exact hv
  intro U V W hV hW
  rw [hop U V,hop U W]
  exact localCovariant_metric_compatible P c y hyr hyθ U V W hV hW

end SixBirdsQGGR.Continuum.C2KerrNativeFieldMetricCompatibility
end
