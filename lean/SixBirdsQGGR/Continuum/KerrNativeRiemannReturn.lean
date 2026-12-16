import SixBirdsQGGR.Continuum.KerrNativeConnectionVariation
import SixBirdsQGGR.Continuum.KerrNativeFieldMetricCompatibility
import SixBirdsQGGR.Continuum.KerrFullTensorContraction

/-!
P5212 SOURCE ONLY, original V2.C2.FAMILY. Actual fixed-anchor native
curvature is defined by iterated localNativeCovariant and native mlieBracket.
The iterated derivative return uses proved NEIGHBORHOOD equalities. Actual
inverse-pushed coordinate frames are smooth, and their lowered native
curvature returns to the accepted full four-dimensional equatorial jet.
No compiler/checker/generator ran. Root owns qualification. Global gluing,
frame-independent tensor packaging, naturality and extensions are downstream.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function
open scoped BigOperators Topology Manifold ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrNativeRiemannReturn
open C2GlobalSphere C2KerrCornerAttachment C2CarterRegularEF.Patches
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates C2KerrRingCurvature
open C2KerrEquatorialDerivativeBridges C2KerrNativeMusicalChristoffel
open C2KerrNativeLocalConnection C2KerrNativeConnectionVariation
open C2KerrNativeFieldMetricCompatibility C2KerrFullTensorContraction
variable (P : C2KerrCornerAttachment.Parameters)

theorem nativeMetric_sub_left (z : Attached P) (X Y Z : GlobalNative P z) :
    metric P z (X-Y) Z=metric P z X Z-metric P z Y Z := by
  change metricBilin P z (X-Y) Z=metricBilin P z X Z-metricBilin P z Y Z
  rw [map_sub,LinearMap.sub_apply]

theorem nativeMetric_zero_left (z : Attached P) (Z : GlobalNative P z) :
    metric P z 0 Z=0 := by
  change metricBilin P z 0 Z=0
  simp (config := {congrConsts := false}) only [map_zero,LinearMap.zero_apply]

/-- The coordinate expression is separate from the native definition. -/
noncomputable def coordinateConnection (c : Chart) (A B : E4 → E4) (x : E4) : E4 :=
  fderiv ℝ B x (A x)+∑ b,∑ d,(A x b*B x d) • christoffelCoordinates P c x b d

theorem outputCoordinates_eq (c : Chart) (U V : Field P) :
    outputCoordinates P c U V=coordinateConnection P c (pulled P c U) (pulled P c V) := rfl

theorem coordinateConnection_germ (c : Chart) (x : E4) (A A' B B' : E4 → E4)
    (hA : A=ᶠ[𝓝 x]A') (hB : B=ᶠ[𝓝 x]B') :
    coordinateConnection P c A B x=coordinateConnection P c A' B' x := by
  simp (config := {congrConsts := false}) only
    [coordinateConnection,hA.eq_of_nhds,hB.eq_of_nhds,hB.fderiv_eq]

theorem coordinateConnection_eventuallyEq (c : Chart) (x : E4) (A A' B B' : E4 → E4)
    (hA : A=ᶠ[𝓝 x]A') (hB : B=ᶠ[𝓝 x]B') :
    coordinateConnection P c A B=ᶠ[𝓝 x]coordinateConnection P c A' B' := by
  filter_upwards [hA.eventuallyEq_nhds,hB.eventuallyEq_nhds] with y hyA hyB
  exact coordinateConnection_germ P c y A A' B B' hyA hyB

/-- Actual pullback through the fixed earned inverse cancels actual Euler
pullback on a whole neighborhood. No inverse derivative is an input. -/
theorem pulled_inversePush_eventuallyEq (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (A : E4 → E4) :
    pulled P c (inversePush P c x hθ A)=ᶠ[𝓝 x]A := by
  have hH := attachedEulerInverse_analyticAt P c x hx hθ
  have hHn := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hH
  have hFn := (attachedEuler_analyticAt P c x hx).continuousAt.tendsto.eventually hHn
  have hLn := (attachedEulerInverse_left P c x hx hθ).eventuallyEq_nhds
  have hr : ∀ᶠ y in 𝓝 x,y∈eulerRegularSet P := (eulerRegularSet_open P).mem_nhds hx
  have ht : ContinuousAt (fun y : E4 => Real.sin (y 2)) x :=
    Real.continuous_sin.continuousAt.comp (continuous_apply 2).continuousAt
  filter_upwards [hr,ht.eventually_ne hθ,hFn,hLn] with y hyr hyt hyH hyL
  let E := attachedDerivativeEquiv P c y hyr hyt
  have hE : (E : E4 →L[ℝ] GlobalNative P (attachedEuler P c y))=
      mfderiv CoordinateModel NativeModel (attachedEuler P c) y := rfl
  have hInv : mfderiv NativeModel CoordinateModel (attachedEulerInverse P c x hθ)
      (attachedEuler P c y)=E.symm.toContinuousLinearMap := by
    ext Z
    obtain ⟨u,rfl⟩ := E.surjective Z
    change mfderiv NativeModel CoordinateModel (attachedEulerInverse P c x hθ)
      (attachedEuler P c y) (E u)=E.symm (E u)
    rw [ContinuousLinearEquiv.symm_apply_apply]
    change mfderiv NativeModel CoordinateModel (attachedEulerInverse P c x hθ)
      (attachedEuler P c y) (mfderiv CoordinateModel NativeModel (attachedEuler P c) y u)=u
    calc
      _=mfderiv CoordinateModel CoordinateModel
          (attachedEulerInverse P c x hθ ∘ attachedEuler P c) y u :=
        (mfderiv_comp_apply y (hyH.mdifferentiableAt (by simp))
          ((attachedEuler_analyticAt P c y hyr).mdifferentiableAt (by simp)) u).symm
      _=u := by rw [hyL.mfderiv_eq,mfderiv_id]; rfl
  have hv : attachedEulerInverse P c x hθ (attachedEuler P c y)=y := hyL.eq_of_nhds
  change (mfderiv CoordinateModel NativeModel (attachedEuler P c) y).inverse
    ((mfderiv NativeModel CoordinateModel (attachedEulerInverse P c x hθ)
      (attachedEuler P c y)).inverse
      (A (attachedEulerInverse P c x hθ (attachedEuler P c y))))=A y
  rw [←hE,hInv,ContinuousLinearMap.inverse_equiv,ContinuousLinearMap.inverse_equiv,hv]
  exact E.symm_apply_apply (A y)

/-- This is the essential fixed-anchor germ used by every iterated
derivative below. Center-only equalities are never differentiated. -/
theorem pulled_localNativeCovariant_eventuallyEq (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V : Field P) :
    pulled P c (localNativeCovariant P c x hθ U V)=ᶠ[𝓝 x]
      outputCoordinates P c U V := by
  have hn := pulled_eventuallyEq P c x hx _ _
    (inversePush_output_eventuallyEq P c x hx hθ U V)
  exact hn.symm.trans
    (pulled_inversePush_eventuallyEq P c x hx hθ (outputCoordinates P c U V))

/-- Genuine curvature of the EXISTING native field operator, with one
fixed native-neighborhood anchor in all three terms. Convention R(U,V)W. -/
noncomputable def nativeRiemann (c : Chart) (x₀ : E4) (hθ₀ : Real.sin (x₀ 2)≠0)
    (U V W : Field P) : Field P := fun z =>
  localNativeCovariant P c x₀ hθ₀ U (localNativeCovariant P c x₀ hθ₀ V W) z-
    localNativeCovariant P c x₀ hθ₀ V (localNativeCovariant P c x₀ hθ₀ U W) z-
    localNativeCovariant P c x₀ hθ₀ (VectorField.mlieBracket NativeModel U V) W z

noncomputable def coordinateCurvature (c : Chart) (A B C : E4 → E4) (x : E4) : E4 :=
  coordinateConnection P c A (coordinateConnection P c B C) x-
    coordinateConnection P c B (coordinateConnection P c A C) x-
    coordinateConnection P c (VectorField.lieBracket ℝ A B) C x

/-- Arbitrary-field native-versus-coordinate return. Native C1 of U,V
earns native bracket transport; no curvature/coefficient identity is assumed. -/
theorem nativeRiemann_coordinate_return (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V W : Field P)
    (hU : FieldC1At P U (attachedEuler P c x))
    (hV : FieldC1At P V (attachedEuler P c x)) :
    nativeRiemann P c x hθ U V W (attachedEuler P c x)=
      attachedDerivativeEquiv P c x hx hθ
        (coordinateCurvature P c (pulled P c U) (pulled P c V) (pulled P c W) x) := by
  have hvw := pulled_localNativeCovariant_eventuallyEq P c x hx hθ V W
  have huw := pulled_localNativeCovariant_eventuallyEq P c x hx hθ U W
  rw [outputCoordinates_eq] at hvw huw
  have hb := pulled_native_bracket P c x hx U V hU hV
  unfold nativeRiemann
  rw [localNativeCovariant_center P c x hx hθ,
    localNativeCovariant_center P c x hx hθ,
    localNativeCovariant_center P c x hx hθ,
    localCovariant_coordinate_return P c x hx hθ,
    localCovariant_coordinate_return P c x hx hθ,
    localCovariant_coordinate_return P c x hx hθ,←map_sub,←map_sub]
  congr 1
  dsimp only [outputCoordinates]
  simp (config := {congrConsts := false}) only [coordinateCurvature,
    coordinateConnection,hvw.eq_of_nhds,hvw.fderiv_eq,huw.eq_of_nhds,huw.fderiv_eq,hb]

/-- C2 of the differentiated field earns C1 of the inner actual native
section, so the second native derivative is taken on a genuine C1 field. -/
theorem inner_native_section_C1 (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (V W : Field P)
    (hV : FieldC1At P V (attachedEuler P c x))
    (hW : ContMDiffAt NativeModel NativeModel.tangent 2
      (fun z => (W z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x)) :
    FieldC1At P (localNativeCovariant P c x hθ V W) (attachedEuler P c x) := by
  exact localNativeCovariant_contMDiffAt P c x hx hθ 1 V W hV hW

/-- Native coordinate fields are the actual pullback of constant fields
through the fixed earned native inverse, not vectors named after a frame. -/
noncomputable def nativeFrame (c : Chart) (x : E4) (hθ : Real.sin (x 2)≠0)
    (i : Fin 4) : Field P :=
  inversePush P c x hθ (fun _ => coordinateVector i)

theorem nativeFrame_contMDiffAt (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (i : Fin 4) (n : ℕ) :
    ContMDiffAt NativeModel NativeModel.tangent n
      (fun z => (nativeFrame P c x hθ i z : TangentBundle NativeModel (Attached P)))
      (attachedEuler P c x) := by
  exact inversePush_contMDiffAt P c x hx hθ (n:WithTop ℕ∞) (by simp)
    (fun _ => coordinateVector i) contDiffAt_const

theorem nativeFrame_C1 (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (i : Fin 4) :
    FieldC1At P (nativeFrame P c x hθ i) (attachedEuler P c x) :=
  nativeFrame_contMDiffAt P c x hx hθ i 1

theorem nativeFrame_pulled_eventuallyEq (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (i : Fin 4) :
    pulled P c (nativeFrame P c x hθ i)=ᶠ[𝓝 x](fun _ => coordinateVector i) :=
  pulled_inversePush_eventuallyEq P c x hx hθ (fun _ => coordinateVector i)

theorem nativeFrame_value (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (i : Fin 4) :
    nativeFrame P c x hθ i (attachedEuler P c x)=
      attachedDerivativeEquiv P c x hx hθ (coordinateVector i) := by
  rw [←pushed_pulled P c x hx hθ (nativeFrame P c x hθ i),
    (nativeFrame_pulled_eventuallyEq P c x hx hθ i).eq_of_nhds]

/-- Actual frame applicability for EVERY native tangent vector. -/
theorem nativeFrame_spans (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (Z : GlobalNative P (attachedEuler P c x)) :
    ∃ u : E4,Z=∑ i,u i • nativeFrame P c x hθ i (attachedEuler P c x) := by
  let E := attachedDerivativeEquiv P c x hx hθ
  refine ⟨E.symm Z,?_⟩
  simp (config := {congrConsts := false}) only [nativeFrame_value P c x hx hθ,←map_smul]
  rw [←map_sum,coordinateVector_sum,ContinuousLinearEquiv.apply_symm_apply]

theorem metric_coordinate_test (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (X : GlobalNative P (attachedEuler P c x)) (u : E4) :
    metric P (attachedEuler P c x) X (attachedDerivativeEquiv P c x hx hθ u)=
      ∑ i,u i*metric P (attachedEuler P c x) X
        (nativeFrame P c x hθ i (attachedEuler P c x)) := by
  change (metricBilin P (attachedEuler P c x) X)
    (attachedDerivativeEquiv P c x hx hθ u)=_
  conv_lhs => rw [←coordinateVector_sum u]
  simp (config := {congrConsts := false}) only
    [map_sum,map_smul,smul_eq_mul,metricBilin_apply,nativeFrame_value P c x hx hθ]

theorem nativeFrame_bracket_zero (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (i j : Fin 4) :
    VectorField.mlieBracket NativeModel (nativeFrame P c x hθ i)
      (nativeFrame P c x hθ j) (attachedEuler P c x)=0 := by
  rw [←pushed_pulled P c x hx hθ
    (VectorField.mlieBracket NativeModel (nativeFrame P c x hθ i) (nativeFrame P c x hθ j)),
    pulled_native_bracket P c x hx (nativeFrame P c x hθ i) (nativeFrame P c x hθ j)
    (nativeFrame_C1 P c x hx hθ i) (nativeFrame_C1 P c x hx hθ j)]
  have hbr := (nativeFrame_pulled_eventuallyEq P c x hx hθ i).lieBracket_vectorField_eq
    (𝕜 := ℝ) (nativeFrame_pulled_eventuallyEq P c x hx hθ j)
  rw [hbr]
  simp (config := {congrConsts := false}) [VectorField.lieBracket]

theorem coordinateConnection_basis_first (c : Chart) (x : E4)
    (i : Fin 4) (A : E4 → E4) :
    coordinateConnection P c (fun _ => coordinateVector i) A x=
      fderiv ℝ A x (coordinateVector i)+∑ d,A x d • christoffelCoordinates P c x i d := by
  simp (config := {congrConsts := false})
    [coordinateConnection,coordinateVector,ite_mul,ite_smul]

theorem coordinateConnection_basis_basis (c : Chart) (i j : Fin 4) :
    coordinateConnection P c (fun _ => coordinateVector i) (fun _ => coordinateVector j)=
      fun y => christoffelCoordinates P c y i j := by
  funext y
  rw [coordinateConnection_basis_first]
  simp (config := {congrConsts := false}) [coordinateVector,ite_smul]

/-- The fixed-anchor connection on actual native frame fields pulls back
to the actual analytic Christoffel function on a whole neighborhood. -/
theorem frameCovariant_pulled_eventuallyEq (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (i j : Fin 4) :
    pulled P c (localNativeCovariant P c x hθ
      (nativeFrame P c x hθ i) (nativeFrame P c x hθ j))=ᶠ[𝓝 x]
        (fun y => christoffelCoordinates P c y i j) := by
  have h := pulled_localNativeCovariant_eventuallyEq P c x hx hθ
    (nativeFrame P c x hθ i) (nativeFrame P c x hθ j)
  rw [outputCoordinates_eq] at h
  have hc := coordinateConnection_eventuallyEq P c x _ _ _ _
    (nativeFrame_pulled_eventuallyEq P c x hx hθ i)
    (nativeFrame_pulled_eventuallyEq P c x hx hθ j)
  rw [coordinateConnection_basis_basis] at hc
  exact h.trans hc

theorem frameCovariant_center (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (i j : Fin 4) :
    localNativeCovariant P c x hθ (nativeFrame P c x hθ i)
      (nativeFrame P c x hθ j) (attachedEuler P c x)=nativeChristoffel P c x hx hθ i j := by
  rw [←pushed_pulled P c x hx hθ
    (localNativeCovariant P c x hθ (nativeFrame P c x hθ i) (nativeFrame P c x hθ j)),
    (frameCovariant_pulled_eventuallyEq P c x hx hθ i j).eq_of_nhds,
    nativeChristoffel_coordinate_return P c x hx hθ]

theorem frameCovariant_C1 (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (i j : Fin 4) :
    FieldC1At P (localNativeCovariant P c x hθ
      (nativeFrame P c x hθ i) (nativeFrame P c x hθ j)) (attachedEuler P c x) :=
  inner_native_section_C1 P c x hx hθ _ _ (nativeFrame_C1 P c x hx hθ i)
    (nativeFrame_contMDiffAt P c x hx hθ j 2)

theorem christoffelCoordinates_lowered (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (i b d : Fin 4) :
    (∑ u,fullMetric (chartSign c) P.M P.a x u i*christoffelCoordinates P c x b d u)=
      actualFirstKind (chartSign c) P.M P.a x i b d := by
  have h := nativeChristoffel_pair_basis P c x hx hθ i b d
  rw [nativeChristoffel_coordinate_return P c x hx hθ,native_euler_pair] at h
  simpa (config := {congrConsts := false}) [coordinateVector,mul_ite] using h

/-- Equality of the LITERAL native scalar with the first-kind coefficient
on a coordinate neighborhood. This is the scalar differentiated below. -/
theorem frameCovariant_pair_firstKind_eventuallyEq (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (i b d : Fin 4) :
    fieldPair P (localNativeCovariant P c x hθ
        (nativeFrame P c x hθ b) (nativeFrame P c x hθ d))
      (nativeFrame P c x hθ i) ∘ attachedEuler P c=ᶠ[𝓝 x]
        (fun y => actualFirstKind (chartSign c) P.M P.a y i b d) := by
  have hp := fieldPair_pullback_eventuallyEq P c x hx hθ
    (localNativeCovariant P c x hθ (nativeFrame P c x hθ b) (nativeFrame P c x hθ d))
    (nativeFrame P c x hθ i)
  have hd := frameCovariant_pulled_eventuallyEq P c x hx hθ b d
  have hi := nativeFrame_pulled_eventuallyEq P c x hx hθ i
  have hr : ∀ᶠ y in 𝓝 x,y∈eulerRegularSet P := (eulerRegularSet_open P).mem_nhds hx
  have ht : ContinuousAt (fun y : E4 => Real.sin (y 2)) x :=
    Real.continuous_sin.continuousAt.comp (continuous_apply 2).continuousAt
  filter_upwards [hp,hd,hi,hr,ht.eventually_ne hθ] with y hyp hyd hyi hyr hyt
  calc
    _=coordinateFieldPair P c
      (localNativeCovariant P c x hθ (nativeFrame P c x hθ b) (nativeFrame P c x hθ d))
      (nativeFrame P c x hθ i) y := hyp
    _=∑ u,fullMetric (chartSign c) P.M P.a y u i*christoffelCoordinates P c y b d u := by
      dsimp only [coordinateFieldPair]
      simp (config := {congrConsts := false})
        [hyd,hyi,coordinateVector,mul_ite]
    _=_ := christoffelCoordinates_lowered P c y hyr hyt i b d

/-- Actual metric-compatible differentiation of the actual native scalar.
Both native input fields of metric compatibility are proved C1 above. -/
theorem frame_metric_derivative (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (k b d i : Fin 4) :
    fderiv ℝ (fun y => actualFirstKind (chartSign c) P.M P.a y i b d) x (coordinateVector k)=
      metric P (attachedEuler P c x)
        (localNativeCovariant P c x hθ (nativeFrame P c x hθ k)
          (localNativeCovariant P c x hθ (nativeFrame P c x hθ b)
            (nativeFrame P c x hθ d)) (attachedEuler P c x))
        (nativeFrame P c x hθ i (attachedEuler P c x))+
      metric P (attachedEuler P c x)
        (nativeChristoffel P c x hx hθ b d) (nativeChristoffel P c x hx hθ k i) := by
  let V := localNativeCovariant P c x hθ (nativeFrame P c x hθ b) (nativeFrame P c x hθ d)
  let W := nativeFrame P c x hθ i
  let U := nativeFrame P c x hθ k
  have hV : FieldC1At P V (attachedEuler P c x) := frameCovariant_C1 P c x hx hθ b d
  have hW : FieldC1At P W (attachedEuler P c x) := nativeFrame_C1 P c x hx hθ i
  have hpair := fieldPair_mdifferentiableAt P c x hx hθ V W hV hW
  have hs := scalar_fderiv_return P c x hx hθ (fieldPair P V W) U hpair
  have hg : fderiv ℝ (fieldPair P V W ∘ attachedEuler P c) x=
      fderiv ℝ (fun y => actualFirstKind (chartSign c) P.M P.a y i b d) x :=
    (frameCovariant_pair_firstKind_eventuallyEq P c x hx hθ i b d).fderiv_eq
  have hu : pulled P c U x=coordinateVector k :=
    (nativeFrame_pulled_eventuallyEq P c x hx hθ k).eq_of_nhds
  change fderiv ℝ (fieldPair P V W ∘ attachedEuler P c) x=_ at hg
  rw [hu,hg] at hs
  have hm := localNativeCovariant_metric_compatible_center P c x hx hθ U V W hV hW
  change mfderiv NativeModel 𝓘(ℝ,ℝ) (fieldPair P V W)
    (attachedEuler P c x) (U (attachedEuler P c x))=_ at hm
  have h := hs.trans hm
  change fderiv ℝ (fun y => actualFirstKind (chartSign c) P.M P.a y i b d) x (coordinateVector k)=_
    at h
  simpa (config := {congrConsts := false}) only
    [U,V,W,frameCovariant_center P c x hx hθ] using h

theorem localNativeCovariant_zero_direction (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V : Field P)
    (hU : U (attachedEuler P c x)=0) :
    localNativeCovariant P c x hθ U V (attachedEuler P c x)=0 := by
  have hu : pulled P c U x=0 := by
    rw [pulled_eq_native_inverse P c x hx hθ U,hU,map_zero]
  rw [localNativeCovariant_center P c x hx hθ,localCovariant_coordinate_return P c x hx hθ]
  dsimp only [outputCoordinates]
  simp (config := {congrConsts := false}) [hu]

/-- All four slots are genuine native frame fields. The definition itself
contains no coordinate Riemann, jet table, inverse matrix or scalar answer. -/
noncomputable def nativeFrameLowered (c : Chart) (x : E4) (hθ : Real.sin (x 2)≠0) : Tensor4 :=
  fun i b k l => metric P (attachedEuler P c x)
    (nativeRiemann P c x hθ (nativeFrame P c x hθ k) (nativeFrame P c x hθ l)
      (nativeFrame P c x hθ b) (attachedEuler P c x))
    (nativeFrame P c x hθ i (attachedEuler P c x))

/-- Native iterated curvature, lowered by the actual native metric, returns
to first-kind derivatives plus actual native Christoffel pairings. -/
theorem nativeFrameLowered_firstKind_return (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (i b k l : Fin 4) :
    nativeFrameLowered P c x hθ i b k l=
      fderiv ℝ (fun y => actualFirstKind (chartSign c) P.M P.a y i l b) x (coordinateVector k)-
      fderiv ℝ (fun y => actualFirstKind (chartSign c) P.M P.a y i k b) x (coordinateVector l)-
      metric P (attachedEuler P c x) (nativeChristoffel P c x hx hθ l b)
        (nativeChristoffel P c x hx hθ k i)+
      metric P (attachedEuler P c x) (nativeChristoffel P c x hx hθ k b)
        (nativeChristoffel P c x hx hθ l i) := by
  have hk := frame_metric_derivative P c x hx hθ k l b i
  have hl := frame_metric_derivative P c x hx hθ l k b i
  have hb := localNativeCovariant_zero_direction P c x hx hθ
    (VectorField.mlieBracket NativeModel (nativeFrame P c x hθ k) (nativeFrame P c x hθ l))
    (nativeFrame P c x hθ b) (nativeFrame_bracket_zero P c x hx hθ k l)
  unfold nativeFrameLowered nativeRiemann
  rw [nativeMetric_sub_left,nativeMetric_sub_left,hb]
  simp (config := {congrConsts := false}) only [nativeMetric_zero_left,sub_zero]
  linarith

/-- Actual first-kind derivative, from differentiating the original first
metric derivatives. No coefficient-derivative identification is an input. -/
theorem actualFirstKind_fderiv (c : Chart) (x : E4) (hx : x∈eulerRegularSet P)
    (k i b d : Fin 4) :
    fderiv ℝ (fun y => actualFirstKind (chartSign c) P.M P.a y i b d) x (coordinateVector k)=
      (actualSecondJet (chartSign c) P.M P.a x k b i d+
        actualSecondJet (chartSign c) P.M P.a x k d i b-
        actualSecondJet (chartSign c) P.M P.a x k i b d)/2 := by
  have hS := regular_Sigma_ne_zero P x hx
  have h₁ : DifferentiableAt ℝ (fun y => actualFirstJet (chartSign c) P.M P.a y b i d) x :=
    (actualFirstJet_analyticAt _ _ _ x b i d hS).differentiableAt
  have h₂ : DifferentiableAt ℝ (fun y => actualFirstJet (chartSign c) P.M P.a y d i b) x :=
    (actualFirstJet_analyticAt _ _ _ x d i b hS).differentiableAt
  have h₃ : DifferentiableAt ℝ (fun y => actualFirstJet (chartSign c) P.M P.a y i b d) x :=
    (actualFirstJet_analyticAt _ _ _ x i b d hS).differentiableAt
  have hd := ((h₁.hasFDerivAt.add h₂.hasFDerivAt).sub h₃.hasFDerivAt).mul_const (1/2:ℝ)
  have he : (fun y => actualFirstKind (chartSign c) P.M P.a y i b d)=
      (fun y => (actualFirstJet (chartSign c) P.M P.a y b i d+
        actualFirstJet (chartSign c) P.M P.a y d i b-
        actualFirstJet (chartSign c) P.M P.a y i b d)*(1/2:ℝ)) := by
    funext y
    unfold actualFirstKind
    ring
  simp (config := {congrConsts := false}) only [Pi.add_apply,Pi.sub_apply] at hd
  rw [he,hd.fderiv]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,smul_eq_mul]
  rw [←coordinateD_fderiv _ x h₁ k,←coordinateD_fderiv _ x h₂ k,
    ←coordinateD_fderiv _ x h₃ k]
  change (1/2:ℝ)*(actualSecondJet (chartSign c) P.M P.a x k b i d+
    actualSecondJet (chartSign c) P.M P.a x k d i b-
    actualSecondJet (chartSign c) P.M P.a x k i b d)=_
  ring

theorem firstKind_difference_at_equator (c : Chart) (t r phi : ℝ) (hr : r≠0)
    (i b k l : Fin 4) :
    fderiv ℝ (fun y => actualFirstKind (chartSign c) P.M P.a y i l b)
        (equatorPoint t r phi) (coordinateVector k)-
      fderiv ℝ (fun y => actualFirstKind (chartSign c) P.M P.a y i k b)
        (equatorPoint t r phi) (coordinateVector l)=
      linearRiemann (chartSign c) P.M P.a r i b k l := by
  rw [actualFirstKind_fderiv P c _ (equator_regular P t r phi hr),
    actualFirstKind_fderiv P c _ (equator_regular P t r phi hr)]
  simp (config := {congrConsts := false}) only
    [actualSecondJet_at_equator (chartSign c) P.M P.a t r phi hr,
     linearRiemann,secondJet_metric_symmetric,secondJet_coordinate_symmetric]
  ring

/-- Actual native Christoffel pairing at every real nonzero equatorial
radius, returned using the accepted actual native musical inverse. -/
theorem nativeChristoffel_pair_at_equator (c : Chart) (t r phi : ℝ) (hr : r≠0)
    (b d k l : Fin 4) :
    metric P (attachedEuler P c (equatorPoint t r phi))
      (nativeChristoffel P c (equatorPoint t r phi) (equator_regular P t r phi hr)
        (equator_nonpolar t r phi) b d)
      (nativeChristoffel P c (equatorPoint t r phi) (equator_regular P t r phi hr)
        (equator_nonpolar t r phi) k l)=
      gammaProduct (chartSign c) P.M P.a r b d k l := by
  rw [nativeChristoffel_at_equator P c t r phi hr k l]
  change metric P (attachedEuler P c (equatorPoint t r phi))
    (nativeChristoffel P c _ (equator_regular P t r phi hr) (equator_nonpolar t r phi) b d)
    (attachedDerivativeEquiv P c _ (equator_regular P t r phi hr) (equator_nonpolar t r phi)
      (Matrix.mulVec (equatorInverse (chartSign c) P.M P.a r)
        (fun e => christoffelFirst (chartSign c) P.M P.a r e k l)))=_
  rw [nativeChristoffel_pairing]
  change (∑ e,actualFirstKind (chartSign c) P.M P.a (equatorPoint t r phi) e b d*
      (∑ f,equatorInverse (chartSign c) P.M P.a r e f*
        christoffelFirst (chartSign c) P.M P.a r f k l))=_
  simp_rw (config := {congrConsts := false})
    [actualFirstKind_at_equator (chartSign c) P.M P.a t r phi hr,Finset.mul_sum]
  unfold gammaProduct
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro f hf
  ring

/-- Exact native-to-genuine-real-2jet return, all 256 components, every
real nonzero radius (negative included), both actual EF signs. -/
theorem nativeFrameLowered_eq_jetRiemann (c : Chart) (t r phi : ℝ) (hr : r≠0)
    (i b k l : Fin 4) :
    nativeFrameLowered P c (equatorPoint t r phi) (equator_nonpolar t r phi) i b k l=
      jetRiemann (chartSign c) P.M P.a r i b k l := by
  rw [nativeFrameLowered_firstKind_return P c _ (equator_regular P t r phi hr),
    firstKind_difference_at_equator P c t r phi hr,
    nativeChristoffel_pair_at_equator P c t r phi hr,
    nativeChristoffel_pair_at_equator P c t r phi hr,
    jetRiemann_split]
  have h₁ : gammaProduct (chartSign c) P.M P.a r l b k i=
      gammaProduct (chartSign c) P.M P.a r i k b l := by
    rw [gammaProduct_first_symmetric _ _ _ _ l b k i,
      gammaProduct_last_symmetric _ _ _ _ b l k i,
      gammaProduct_blocks_symmetric _ _ _ _ b l i k]
  have h₂ : gammaProduct (chartSign c) P.M P.a r k b l i=
      gammaProduct (chartSign c) P.M P.a r i l b k := by
    rw [gammaProduct_first_symmetric _ _ _ _ k b l i,
      gammaProduct_last_symmetric _ _ _ _ b k l i,
      gammaProduct_blocks_symmetric _ _ _ _ b k i l]
  rw [h₁,h₂]
  ring

/-- Full native-vector return, not merely matching one scalar readout.
Metric nondegeneracy and the earned full native frame test EVERY tangent. -/
theorem nativeRiemann_at_equator (c : Chart) (t r phi : ℝ) (hr : r≠0)
    (b k l : Fin 4) :
    nativeRiemann P c (equatorPoint t r phi) (equator_nonpolar t r phi)
      (nativeFrame P c (equatorPoint t r phi) (equator_nonpolar t r phi) k)
      (nativeFrame P c (equatorPoint t r phi) (equator_nonpolar t r phi) l)
      (nativeFrame P c (equatorPoint t r phi) (equator_nonpolar t r phi) b)
      (attachedEuler P c (equatorPoint t r phi))=
      equatorDerivativeEquiv P c t r phi hr
        (Matrix.mulVec (equatorInverse (chartSign c) P.M P.a r)
          (fun i => jetRiemann (chartSign c) P.M P.a r i b k l)) := by
  apply native_pairing_ext P _
  intro Z
  obtain ⟨u,rfl⟩ := (equatorDerivativeEquiv P c t r phi hr).surjective Z
  have htest := metric_coordinate_test P c (equatorPoint t r phi)
    (equator_regular P t r phi hr) (equator_nonpolar t r phi)
    (nativeRiemann P c (equatorPoint t r phi) (equator_nonpolar t r phi)
      (nativeFrame P c (equatorPoint t r phi) (equator_nonpolar t r phi) k)
      (nativeFrame P c (equatorPoint t r phi) (equator_nonpolar t r phi) l)
      (nativeFrame P c (equatorPoint t r phi) (equator_nonpolar t r phi) b)
      (attachedEuler P c (equatorPoint t r phi))) u
  change metric P (attachedEuler P c (equatorPoint t r phi))
    (nativeRiemann P c (equatorPoint t r phi) (equator_nonpolar t r phi)
      (nativeFrame P c (equatorPoint t r phi) (equator_nonpolar t r phi) k)
      (nativeFrame P c (equatorPoint t r phi) (equator_nonpolar t r phi) l)
      (nativeFrame P c (equatorPoint t r phi) (equator_nonpolar t r phi) b)
      (attachedEuler P c (equatorPoint t r phi)))
    (equatorDerivativeEquiv P c t r phi hr u)=_ at htest
  rw [htest]
  change (∑ i,u i*nativeFrameLowered P c (equatorPoint t r phi)
      (equator_nonpolar t r phi) i b k l)=
    metric P (attachedEuler P c (equatorPoint t r phi))
      (equatorDerivativeEquiv P c t r phi hr
        (Matrix.mulVec (equatorInverse (chartSign c) P.M P.a r)
          (fun i => jetRiemann (chartSign c) P.M P.a r i b k l)))
      (equatorDerivativeEquiv P c t r phi hr u)
  rw [equator_raised_pairing]
  apply Finset.sum_congr rfl
  intro i hi
  rw [nativeFrameLowered_eq_jetRiemann P c t r phi hr]
  ring

/-- Literal four-index contraction of the actual native curvature frame
components. The raising matrix is the earned actual native musical inverse
at the equator. Frame independence/global gluing is a separate duty. -/
noncomputable def nativeEquatorialFrameContraction (c : Chart) (t r phi : ℝ) : ℝ :=
  let R := nativeFrameLowered P c (equatorPoint t r phi) (equator_nonpolar t r phi)
  ∑ i,∑ j,∑ k,∑ l,R i j k l*
    raiseFour (equatorInverse (chartSign c) P.M P.a r) R i j k l

theorem nativeEquatorialFrameContraction_eq (c : Chart) (t r phi : ℝ) (hr : r≠0) :
    nativeEquatorialFrameContraction P c t r phi=48*P.M^2/r^6 := by
  have hR : nativeFrameLowered P c (equatorPoint t r phi) (equator_nonpolar t r phi)=
      jetRiemann (chartSign c) P.M P.a r := by
    funext i b k l
    exact nativeFrameLowered_eq_jetRiemann P c t r phi hr i b k l
  unfold nativeEquatorialFrameContraction
  rw [hR]
  change fullContraction (chartSign c) P.M P.a r=48*P.M^2/r^6
  exact fullContraction_eq (chartSign c) P.M P.a r (chartSign_square c) hr

end SixBirdsQGGR.Continuum.C2KerrNativeRiemannReturn
end
