import SixBirdsQGGR.Continuum.KerrNativeRiemannReturn
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
P5220 SOURCE ONLY, original V2.C2.FAMILY. P5212 is an explicitly
SOURCE-ONLY dependency pending root qualification. Actual native iterated
curvature depends only on central tangent values, by real C2 pullback
calculus and earned symmetry of the actual second derivative. Native
multilinear packaging and arbitrary actual frame-change returns follow.
No Lean/checker/generator invoked; root owns all qualification.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function
open scoped BigOperators Topology Manifold ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrNativeCurvatureTensoriality
open C2GlobalSphere C2KerrCornerAttachment C2CarterRegularEF.Patches
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates C2KerrRingCurvature
open C2KerrEquatorialDerivativeBridges C2KerrNativeMusicalChristoffel
open C2KerrNativeLocalConnection C2KerrNativeConnectionVariation
open C2KerrNativeFieldMetricCompatibility C2KerrFullTensorContraction
open C2KerrNativeRiemannReturn

abbrev BilinearOperator := E4 →L[ℝ] E4 →L[ℝ] E4

/-- A genuine continuous bilinear operator, assembled from the actual
analytic Christoffel vector functions. Its regularity is earned below. -/
noncomputable def gammaOperator (P : Parameters) (c : Chart) (x : E4) : BilinearOperator :=
  ∑ b,∑ d,(ContinuousLinearMap.proj (R := ℝ) b).smulRight
    ((ContinuousLinearMap.proj (R := ℝ) d).smulRight (christoffelCoordinates P c x b d))

theorem gammaOperator_apply (P : Parameters) (c : Chart) (x u v : E4) :
    gammaOperator P c x u v=
      ∑ b,∑ d,(u b*v d) • christoffelCoordinates P c x b d := by
  simp (config := {congrConsts := false}) only [gammaOperator,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply,ContinuousLinearMap.smul_apply,smul_smul]

theorem gammaOperator_contDiffAt (P : Parameters) (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) :
    ContDiffAt ℝ ω (gammaOperator P c) x := by
  apply ContDiffAt.sum
  intro b hb
  apply ContDiffAt.sum
  intro d hd
  exact contDiffAt_const.smulRight
    (contDiffAt_const.smulRight (christoffelCoordinates_contDiffAt P c x hx hθ b d))

/-! The cancellation theorem below is ordinary calculus for an arbitrary
actual differentiable bilinear-operator function. It assumes no curvature,
tensoriality or derivative-symmetry endpoint. -/
noncomputable def covariant (G : E4 → BilinearOperator) (A B : E4 → E4) (x : E4) : E4 :=
  fderiv ℝ B x (A x)+G x (A x) (B x)

noncomputable def iteratedCurvature (G : E4 → BilinearOperator)
    (A B C : E4 → E4) (x : E4) : E4 :=
  covariant G A (covariant G B C) x-covariant G B (covariant G A C) x-
    covariant G (VectorField.lieBracket ℝ A B) C x

/-- This value uses only the three central vectors and actual G,dG at x. -/
noncomputable def curvatureValue (G : E4 → BilinearOperator) (x u v w : E4) : E4 :=
  fderiv ℝ G x u v w-fderiv ℝ G x v u w+
    G x u (G x v w)-G x v (G x u w)

theorem bilinearField_differentiable (G : E4 → BilinearOperator) (B C : E4 → E4)
    (x : E4) (hG : DifferentiableAt ℝ G x)
    (hB : DifferentiableAt ℝ B x) (hC : DifferentiableAt ℝ C x) :
    DifferentiableAt ℝ (fun y => G y (B y) (C y)) x :=
  (hG.clm_apply hB).clm_apply hC

/-- Twice using the actual continuous-linear evaluation derivative earns
all three product terms, including actual operator variation. -/
theorem bilinearField_fderiv (G : E4 → BilinearOperator) (B C : E4 → E4)
    (x h : E4) (hG : DifferentiableAt ℝ G x)
    (hB : DifferentiableAt ℝ B x) (hC : DifferentiableAt ℝ C x) :
    fderiv ℝ (fun y => G y (B y) (C y)) x h=
      fderiv ℝ G x h (B x) (C x)+G x (fderiv ℝ B x h) (C x)+
        G x (B x) (fderiv ℝ C x h) := by
  have hd := (hG.hasFDerivAt.clm_apply hB.hasFDerivAt).clm_apply hC.hasFDerivAt
  rw [hd.fderiv]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  abel

theorem covariant_differentiable (G : E4 → BilinearOperator) (B C : E4 → E4)
    (x : E4) (hG : DifferentiableAt ℝ G x)
    (hB : DifferentiableAt ℝ B x) (hC : ContDiffAt ℝ 2 C x) :
    DifferentiableAt ℝ (covariant G B C) x := by
  have hc := hC.differentiableAt (by norm_num)
  have hc' : DifferentiableAt ℝ (fderiv ℝ C) x :=
    (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (hc'.clm_apply hB).add (bilinearField_differentiable G B C x hG hB hc)

theorem covariant_fderiv (G : E4 → BilinearOperator) (B C : E4 → E4)
    (x h : E4) (hG : DifferentiableAt ℝ G x)
    (hB : DifferentiableAt ℝ B x) (hC : ContDiffAt ℝ 2 C x) :
    fderiv ℝ (covariant G B C) x h=
      fderiv ℝ (fderiv ℝ C) x h (B x)+fderiv ℝ C x (fderiv ℝ B x h)+
      fderiv ℝ G x h (B x) (C x)+G x (fderiv ℝ B x h) (C x)+
      G x (B x) (fderiv ℝ C x h) := by
  have hc := hC.differentiableAt (by norm_num)
  have hc' : DifferentiableAt ℝ (fderiv ℝ C) x :=
    (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold covariant
  rw [fderiv_fun_add (hc'.clm_apply hB) (bilinearField_differentiable G B C x hG hB hc),
    ContinuousLinearMap.add_apply,fderiv_clm_apply hc' hB,
    bilinearField_fderiv G B C x h hG hB hc]
  simp (config := {congrConsts := false}) only
    [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  abel

/-- Actual real second-derivative symmetry is EARNED from C2, and removes
the only second-derivative term. All first-field derivative/bracket terms
cancel by the explicit product formula and linearity. No torsion assumption
on G is required for tensoriality. -/
theorem iteratedCurvature_eq_value (G : E4 → BilinearOperator) (A B C : E4 → E4)
    (x : E4) (hG : DifferentiableAt ℝ G x)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hC : ContDiffAt ℝ 2 C x) :
    iteratedCurvature G A B C x=curvatureValue G x (A x) (B x) (C x) := by
  have hs : fderiv ℝ (fderiv ℝ C) x (A x) (B x)=
      fderiv ℝ (fderiv ℝ C) x (B x) (A x) :=
    (hC.isSymmSndFDerivAt (by norm_num)).eq (A x) (B x)
  unfold iteratedCurvature
  change (fderiv ℝ (covariant G B C) x (A x)+G x (A x) (covariant G B C x))-
    (fderiv ℝ (covariant G A C) x (B x)+G x (B x) (covariant G A C x))-
    (fderiv ℝ C x (VectorField.lieBracket ℝ A B x)+
      G x (VectorField.lieBracket ℝ A B x) (C x))=_
  rw [covariant_fderiv G B C x (A x) hG hB hC,
    covariant_fderiv G A C x (B x) hG hA hC]
  simp (config := {congrConsts := false}) only [covariant,VectorField.lieBracket,
    curvatureValue,map_add,map_sub,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,hs]
  abel

/-! The central residual is an actual trilinear map. Its laws are derived
from the continuous linear operators above, not assumed as a tensor field. -/
theorem curvatureValue_add_first (G : E4 → BilinearOperator) (x u u' v w : E4) :
    curvatureValue G x (u+u') v w=curvatureValue G x u v w+curvatureValue G x u' v w := by
  simp (config := {congrConsts := false}) only [curvatureValue,map_add,
    ContinuousLinearMap.add_apply]
  abel

theorem curvatureValue_add_second (G : E4 → BilinearOperator) (x u v v' w : E4) :
    curvatureValue G x u (v+v') w=curvatureValue G x u v w+curvatureValue G x u v' w := by
  simp (config := {congrConsts := false}) only [curvatureValue,map_add,
    ContinuousLinearMap.add_apply]
  abel

theorem curvatureValue_add_third (G : E4 → BilinearOperator) (x u v w w' : E4) :
    curvatureValue G x u v (w+w')=curvatureValue G x u v w+curvatureValue G x u v w' := by
  simp (config := {congrConsts := false}) only [curvatureValue,map_add,
    ContinuousLinearMap.add_apply]
  abel

theorem curvatureValue_smul_first (G : E4 → BilinearOperator) (x u v w : E4) (a : ℝ) :
    curvatureValue G x (a • u) v w=a • curvatureValue G x u v w := by
  simp (config := {congrConsts := false}) only [curvatureValue,map_smul,
    ContinuousLinearMap.smul_apply,smul_add,smul_sub]

theorem curvatureValue_smul_second (G : E4 → BilinearOperator) (x u v w : E4) (a : ℝ) :
    curvatureValue G x u (a • v) w=a • curvatureValue G x u v w := by
  simp (config := {congrConsts := false}) only [curvatureValue,map_smul,
    ContinuousLinearMap.smul_apply,smul_add,smul_sub]

theorem curvatureValue_smul_third (G : E4 → BilinearOperator) (x u v w : E4) (a : ℝ) :
    curvatureValue G x u v (a • w)=a • curvatureValue G x u v w := by
  simp (config := {congrConsts := false}) only [curvatureValue,map_smul,
    ContinuousLinearMap.smul_apply,smul_add,smul_sub]

noncomputable def coordinateTensor (G : E4 → BilinearOperator) (x : E4) :
    MultilinearMap ℝ (fun _ : Fin 3 => E4) E4 :=
  MultilinearMap.mk' (fun v => curvatureValue G x (v 0) (v 1) (v 2))
    (by
      intro v i u w
      fin_cases i <;>
        simp (config := {congrConsts := false}) [curvatureValue_add_first,
          curvatureValue_add_second,curvatureValue_add_third])
    (by
      intro v i a u
      fin_cases i <;>
        simp (config := {congrConsts := false}) [curvatureValue_smul_first,
          curvatureValue_smul_second,curvatureValue_smul_third])

noncomputable def valueLinearFirst (G : E4 → BilinearOperator) (x v w : E4) : E4 →ₗ[ℝ] E4 where
  toFun u := curvatureValue G x u v w
  map_add' := fun u u' => curvatureValue_add_first G x u u' v w
  map_smul' := fun a u => curvatureValue_smul_first G x u v w a

noncomputable def valueLinearSecond (G : E4 → BilinearOperator) (x u w : E4) : E4 →ₗ[ℝ] E4 where
  toFun v := curvatureValue G x u v w
  map_add' := fun v v' => curvatureValue_add_second G x u v v' w
  map_smul' := fun a v => curvatureValue_smul_second G x u v w a

noncomputable def valueLinearThird (G : E4 → BilinearOperator) (x u v : E4) : E4 →ₗ[ℝ] E4 where
  toFun w := curvatureValue G x u v w
  map_add' := fun w w' => curvatureValue_add_third G x u v w w'
  map_smul' := fun a w => curvatureValue_smul_third G x u v w a

theorem vectorLinear_coordinates (L : E4 →ₗ[ℝ] E4) (u : E4) :
    L u=∑ i,u i • L (coordinateVector i) := by
  conv_lhs => rw [←coordinateVector_sum u]
  rw [map_sum]
  simp (config := {congrConsts := false}) only [map_smul]

/-- Full independent three-slot coefficient expansion. No finite-field
sampling or restriction of tangent directions occurs. -/
theorem curvatureValue_expand (G : E4 → BilinearOperator) (x u v w : E4) :
    curvatureValue G x u v w=∑ k,∑ l,∑ b,
      (u k*v l*w b) • curvatureValue G x (coordinateVector k) (coordinateVector l)
        (coordinateVector b) := by
  change valueLinearFirst G x v w u=_
  rw [vectorLinear_coordinates]
  apply Finset.sum_congr rfl
  intro k hk
  change u k • valueLinearSecond G x (coordinateVector k) w v=_
  rw [vectorLinear_coordinates,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  change u k • (v l • valueLinearThird G x (coordinateVector k) (coordinateVector l) w)=_
  rw [vectorLinear_coordinates,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  simp (config := {congrConsts := false}) only [smul_smul,mul_assoc] <;> rfl

variable (P : Parameters)

theorem actual_coordinateConnection (c : Chart) :
    coordinateConnection P c=covariant (gammaOperator P c) := by
  funext A B y
  rw [coordinateConnection,covariant,gammaOperator_apply]

theorem actual_coordinateCurvature (c : Chart) :
    coordinateCurvature P c=iteratedCurvature (gammaOperator P c) := by
  funext A B C y
  simp (config := {congrConsts := false}) only [coordinateCurvature,iteratedCurvature,actual_coordinateConnection]

theorem pulled_C2 (c : Chart) (x : E4) (hx : x∈eulerRegularSet P)
    (hθ : Real.sin (x 2)≠0) (W : Field P)
    (hW : ContMDiffAt NativeModel NativeModel.tangent 2
      (fun z => (W z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x)) :
    ContDiffAt ℝ 2 (pulled P c W) x :=
  pulled_contDiffAt_order P c x hx hθ 2 (by simp) W hW

/-- Exact return of the ACTUAL native iterated expression to the central
three-vector residual. Pullback C2 and real Hessian symmetry are earned. -/
theorem nativeRiemann_central_return (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V W : Field P)
    (hU : FieldC1At P U (attachedEuler P c x))
    (hV : FieldC1At P V (attachedEuler P c x))
    (hW : ContMDiffAt NativeModel NativeModel.tangent 2
      (fun z => (W z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x)) :
    nativeRiemann P c x hθ U V W (attachedEuler P c x)=
      attachedDerivativeEquiv P c x hx hθ
        (curvatureValue (gammaOperator P c) x (pulled P c U x) (pulled P c V x)
          (pulled P c W x)) := by
  rw [nativeRiemann_coordinate_return P c x hx hθ U V W hU hV,
    actual_coordinateCurvature P c]
  rw [iteratedCurvature_eq_value _ _ _ _ x
    ((gammaOperator_contDiffAt P c x hx hθ).differentiableAt (by simp))
    (pulled_differentiableAt P c x hx hθ U hU)
    (pulled_differentiableAt P c x hx hθ V hV)
    (pulled_C2 P c x hx hθ W hW)]

/-- Genuine native multilinear curvature map at the actual point. No
regularity, tensoriality or frame-independence field is assumed. -/
noncomputable def nativeTensor (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) :
    MultilinearMap ℝ (fun _ : Fin 3 => GlobalNative P (attachedEuler P c x))
      (GlobalNative P (attachedEuler P c x)) :=
  MultilinearMap.mk'
    (fun v => attachedDerivativeEquiv P c x hx hθ
      (curvatureValue (gammaOperator P c) x
        ((attachedDerivativeEquiv P c x hx hθ).symm (v 0))
        ((attachedDerivativeEquiv P c x hx hθ).symm (v 1))
        ((attachedDerivativeEquiv P c x hx hθ).symm (v 2))))
    (by
      intro v i u w
      fin_cases i <;>
        simp (config := {congrConsts := false}) [map_add,curvatureValue_add_first,
          curvatureValue_add_second,curvatureValue_add_third])
    (by
      intro v i a u
      fin_cases i <;>
        simp (config := {congrConsts := false}) [map_smul,curvatureValue_smul_first,
          curvatureValue_smul_second,curvatureValue_smul_third])

theorem nativeTensor_field_return (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V W : Field P)
    (hU : FieldC1At P U (attachedEuler P c x))
    (hV : FieldC1At P V (attachedEuler P c x))
    (hW : ContMDiffAt NativeModel NativeModel.tangent 2
      (fun z => (W z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x)) :
    nativeRiemann P c x hθ U V W (attachedEuler P c x)=
      nativeTensor P c x hx hθ ![U (attachedEuler P c x),V (attachedEuler P c x),
        W (attachedEuler P c x)] := by
  rw [nativeRiemann_central_return P c x hx hθ U V W hU hV hW]
  simp (config := {congrConsts := false}) only [nativeTensor,MultilinearMap.mk'_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    pulled_eq_native_inverse P c x hx hθ] <;> rfl

/-- Tensoriality of the actual iterated operator: two triples of fields
with equal CENTRAL values have equal curvature, without germ equality. -/
theorem nativeRiemann_depends_only_on_values (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V W U' V' W' : Field P)
    (hU : FieldC1At P U (attachedEuler P c x)) (hV : FieldC1At P V (attachedEuler P c x))
    (hW : ContMDiffAt NativeModel NativeModel.tangent 2
      (fun z => (W z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x))
    (hU' : FieldC1At P U' (attachedEuler P c x)) (hV' : FieldC1At P V' (attachedEuler P c x))
    (hW' : ContMDiffAt NativeModel NativeModel.tangent 2
      (fun z => (W' z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x))
    (eU : U (attachedEuler P c x)=U' (attachedEuler P c x))
    (eV : V (attachedEuler P c x)=V' (attachedEuler P c x))
    (eW : W (attachedEuler P c x)=W' (attachedEuler P c x)) :
    nativeRiemann P c x hθ U V W (attachedEuler P c x)=
      nativeRiemann P c x hθ U' V' W' (attachedEuler P c x) := by
  rw [nativeTensor_field_return P c x hx hθ U V W hU hV hW,
    nativeTensor_field_return P c x hx hθ U' V' W' hU' hV' hW',eU,eV,eW]

/-- Every actual native tangent vector has a genuinely smooth native field
representative through the earned inverse; no extension-of-field premise. -/
noncomputable def constantNativeField (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (Z : GlobalNative P (attachedEuler P c x)) : Field P :=
  inversePush P c x hθ (fun _ => (attachedDerivativeEquiv P c x hx hθ).symm Z)

theorem constantNativeField_contMDiffAt (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (Z : GlobalNative P (attachedEuler P c x)) (n : ℕ) :
    ContMDiffAt NativeModel NativeModel.tangent n
      (fun z => (constantNativeField P c x hx hθ Z z : TangentBundle NativeModel (Attached P)))
      (attachedEuler P c x) :=
  inversePush_contMDiffAt P c x hx hθ (n:WithTop ℕ∞) (by simp) _ contDiffAt_const

theorem constantNativeField_value (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (Z : GlobalNative P (attachedEuler P c x)) :
    constantNativeField P c x hx hθ Z (attachedEuler P c x)=Z := by
  rw [←pushed_pulled P c x hx hθ (constantNativeField P c x hx hθ Z)]
  have h := (pulled_inversePush_eventuallyEq P c x hx hθ
    (fun _ => (attachedDerivativeEquiv P c x hx hθ).symm Z)).eq_of_nhds
  change pulled P c (constantNativeField P c x hx hθ Z) x=
    (attachedDerivativeEquiv P c x hx hθ).symm Z at h
  rw [h,ContinuousLinearEquiv.apply_symm_apply]

/-- The native multilinear tensor is realized by the actual iterated
operator on constructed smooth fields for EVERY central tangent triple. -/
theorem nativeTensor_realized (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (u v w : GlobalNative P (attachedEuler P c x)) :
    nativeTensor P c x hx hθ ![u,v,w]=
      nativeRiemann P c x hθ (constantNativeField P c x hx hθ u)
        (constantNativeField P c x hx hθ v) (constantNativeField P c x hx hθ w)
        (attachedEuler P c x) := by
  rw [nativeTensor_field_return P c x hx hθ _ _ _
    (constantNativeField_contMDiffAt P c x hx hθ u 1)
    (constantNativeField_contMDiffAt P c x hx hθ v 1)
    (constantNativeField_contMDiffAt P c x hx hθ w 2),
    constantNativeField_value P c x hx hθ u,constantNativeField_value P c x hx hθ v,
    constantNativeField_value P c x hx hθ w]

/-- Central coefficient tensor returns to the ACTUAL native frame
curvature, using smoothness of the inverse-pushed fields, not an assumption. -/
theorem nativeTensor_basis_return (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (k l b : Fin 4) :
    nativeTensor P c x hx hθ
      ![nativeFrame P c x hθ k (attachedEuler P c x),
        nativeFrame P c x hθ l (attachedEuler P c x),
        nativeFrame P c x hθ b (attachedEuler P c x)]=
      attachedDerivativeEquiv P c x hx hθ
        (curvatureValue (gammaOperator P c) x (coordinateVector k) (coordinateVector l)
          (coordinateVector b)) := by
  simp (config := {congrConsts := false}) [nativeTensor,nativeFrame_value P c x hx hθ]

/-- Exact actual-expression = full frame-coefficient evaluation return.
All three index sums range independently over Fin4. -/
theorem nativeRiemann_frame_expansion (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V W : Field P)
    (hU : FieldC1At P U (attachedEuler P c x)) (hV : FieldC1At P V (attachedEuler P c x))
    (hW : ContMDiffAt NativeModel NativeModel.tangent 2
      (fun z => (W z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x)) :
    nativeRiemann P c x hθ U V W (attachedEuler P c x)=
      ∑ k,∑ l,∑ b,(pulled P c U x k*pulled P c V x l*pulled P c W x b) •
        nativeRiemann P c x hθ (nativeFrame P c x hθ k) (nativeFrame P c x hθ l)
          (nativeFrame P c x hθ b) (attachedEuler P c x) := by
  rw [nativeRiemann_central_return P c x hx hθ U V W hU hV hW,
    curvatureValue_expand]
  simp (config := {congrConsts := false}) only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro b hb
  congr 1
  rw [nativeRiemann_central_return P c x hx hθ _ _ _
    (nativeFrame_C1 P c x hx hθ k) (nativeFrame_C1 P c x hx hθ l)
    (nativeFrame_contMDiffAt P c x hx hθ b 2),
    (nativeFrame_pulled_eventuallyEq P c x hx hθ k).eq_of_nhds,
    (nativeFrame_pulled_eventuallyEq P c x hx hθ l).eq_of_nhds,
    (nativeFrame_pulled_eventuallyEq P c x hx hθ b).eq_of_nhds]

/-! Actual frame change: any continuous linear equivalence from the full
coordinate space to the SAME native tangent fiber. Coordinate tensors are
related by the earned transition equivalence, never by assumed laws. -/
noncomputable def tensorInFrame (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) :
    MultilinearMap ℝ (fun _ : Fin 3 => E4) E4 :=
  F.symm.toLinearEquiv.toLinearMap.compMultilinearMap
    ((nativeTensor P c x hx hθ).compLinearMap (fun _ => F.toLinearEquiv.toLinearMap))

/-- Equality under EVERY actual frame change in the full native fiber. -/
theorem tensorInFrame_change (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (F H : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) (v : Fin 3 → E4) :
    tensorInFrame P c x hx hθ H v=
      H.symm (F (tensorInFrame P c x hx hθ F (fun i => F.symm (H (v i))))) := by
  simp (config := {congrConsts := false}) [tensorInFrame]

theorem tensorInFrame_native_return (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) (U V W : Field P)
    (hU : FieldC1At P U (attachedEuler P c x)) (hV : FieldC1At P V (attachedEuler P c x))
    (hW : ContMDiffAt NativeModel NativeModel.tangent 2
      (fun z => (W z : TangentBundle NativeModel (Attached P))) (attachedEuler P c x)) :
    nativeRiemann P c x hθ U V W (attachedEuler P c x)=
      F (tensorInFrame P c x hx hθ F
        ![F.symm (U (attachedEuler P c x)),F.symm (V (attachedEuler P c x)),
          F.symm (W (attachedEuler P c x))]) := by
  rw [nativeTensor_field_return P c x hx hθ U V W hU hV hW]
  change nativeTensor P c x hx hθ ![U (attachedEuler P c x),V (attachedEuler P c x),
      W (attachedEuler P c x)]=
    F (F.symm (nativeTensor P c x hx hθ (fun i =>
      F (![F.symm (U (attachedEuler P c x)),F.symm (V (attachedEuler P c x)),
        F.symm (W (attachedEuler P c x))] i))))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply congrArg (nativeTensor P c x hx hθ)
  funext i
  fin_cases i <;> exact (F.apply_symm_apply _).symm

/-- Lowering uses the LITERAL native metric, after actual tangent tensor
packaging. This is a genuine native four-linear form at the central point. -/
noncomputable def nativeLoweredTensor (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) :
    MultilinearMap ℝ (fun _ : Fin 4 => GlobalNative P (attachedEuler P c x)) ℝ :=
  MultilinearMap.mk'
    (fun v => metric P (attachedEuler P c x)
      (nativeTensor P c x hx hθ ![v 2,v 3,v 1]) (v 0))
    (by
      intro v i u w
      fin_cases i
      · change metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![v 2,v 3,v 1]) (u+w)=_
        exact metric_add_right P _ _ u w
      · change metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![v 2,v 3,u+w]) (v 0)=
          metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![v 2,v 3,u]) (v 0)+
          metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![v 2,v 3,w]) (v 0)
        have he (q : GlobalNative P (attachedEuler P c x)) :
            ![v 2,v 3,q]=Function.update ![v 2,v 3,v 1] 2 q := by
          ext j
          fin_cases j <;> simp (config := {congrConsts := false})
        rw [he,MultilinearMap.map_update_add,metric_add_left,←he,←he]
      · change metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![u+w,v 3,v 1]) (v 0)=
          metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![u,v 3,v 1]) (v 0)+
          metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![w,v 3,v 1]) (v 0)
        have he (q : GlobalNative P (attachedEuler P c x)) :
            ![q,v 3,v 1]=Function.update ![v 2,v 3,v 1] 0 q := by
          ext j
          fin_cases j <;> simp (config := {congrConsts := false})
        rw [he,MultilinearMap.map_update_add,metric_add_left,←he,←he]
      · change metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![v 2,u+w,v 1]) (v 0)=
          metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![v 2,u,v 1]) (v 0)+
          metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![v 2,w,v 1]) (v 0)
        have he (q : GlobalNative P (attachedEuler P c x)) :
            ![v 2,q,v 1]=Function.update ![v 2,v 3,v 1] 1 q := by
          ext j
          fin_cases j <;> simp (config := {congrConsts := false})
        rw [he,MultilinearMap.map_update_add,metric_add_left,←he,←he])
    (by
      intro v i a u
      fin_cases i
      · change metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![v 2,v 3,v 1]) (a • u)=_
        exact metric_smul_right P _ a _ u
      · change metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![v 2,v 3,a • u]) (v 0)=
          a • metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![v 2,v 3,u]) (v 0)
        have he (q : GlobalNative P (attachedEuler P c x)) :
            ![v 2,v 3,q]=Function.update ![v 2,v 3,v 1] 2 q := by
          ext j
          fin_cases j <;> simp (config := {congrConsts := false})
        rw [he,MultilinearMap.map_update_smul,metric_smul_left,←he]
        rfl
      · change metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![a • u,v 3,v 1]) (v 0)=
          a • metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![u,v 3,v 1]) (v 0)
        have he (q : GlobalNative P (attachedEuler P c x)) :
            ![q,v 3,v 1]=Function.update ![v 2,v 3,v 1] 0 q := by
          ext j
          fin_cases j <;> simp (config := {congrConsts := false})
        rw [he,MultilinearMap.map_update_smul,metric_smul_left,←he]
        rfl
      · change metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![v 2,a • u,v 1]) (v 0)=
          a • metric P (attachedEuler P c x) (nativeTensor P c x hx hθ ![v 2,u,v 1]) (v 0)
        have he (q : GlobalNative P (attachedEuler P c x)) :
            ![v 2,q,v 1]=Function.update ![v 2,v 3,v 1] 1 q := by
          ext j
          fin_cases j <;> simp (config := {congrConsts := false})
        rw [he,MultilinearMap.map_update_smul,metric_smul_left,←he]
        rfl)

theorem nativeLoweredTensor_frame_return (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (i b k l : Fin 4) :
    nativeLoweredTensor P c x hx hθ
      ![nativeFrame P c x hθ i (attachedEuler P c x),
        nativeFrame P c x hθ b (attachedEuler P c x),
        nativeFrame P c x hθ k (attachedEuler P c x),
        nativeFrame P c x hθ l (attachedEuler P c x)]=
      nativeFrameLowered P c x hθ i b k l := by
  change metric P (attachedEuler P c x)
    (nativeTensor P c x hx hθ
      ![nativeFrame P c x hθ k (attachedEuler P c x),
        nativeFrame P c x hθ l (attachedEuler P c x),
        nativeFrame P c x hθ b (attachedEuler P c x)])
    (nativeFrame P c x hθ i (attachedEuler P c x))=_
  rw [←nativeTensor_field_return P c x hx hθ _ _ _
    (nativeFrame_C1 P c x hx hθ k) (nativeFrame_C1 P c x hx hθ l)
    (nativeFrame_contMDiffAt P c x hx hθ b 2)]
  rfl

/-- Accepted genuine 2jet return is now the frame return of a native
multilinear tensor, rather than only of three chosen smooth fields. -/
theorem nativeLoweredTensor_at_equator (c : Chart) (t r phi : ℝ) (hr : r≠0)
    (i b k l : Fin 4) :
    nativeLoweredTensor P c (equatorPoint t r phi) (equator_regular P t r phi hr)
      (equator_nonpolar t r phi)
      ![nativeFrame P c (equatorPoint t r phi) (equator_nonpolar t r phi) i
          (attachedEuler P c (equatorPoint t r phi)),
        nativeFrame P c (equatorPoint t r phi) (equator_nonpolar t r phi) b
          (attachedEuler P c (equatorPoint t r phi)),
        nativeFrame P c (equatorPoint t r phi) (equator_nonpolar t r phi) k
          (attachedEuler P c (equatorPoint t r phi)),
        nativeFrame P c (equatorPoint t r phi) (equator_nonpolar t r phi) l
          (attachedEuler P c (equatorPoint t r phi))]=
      jetRiemann (chartSign c) P.M P.a r i b k l := by
  rw [nativeLoweredTensor_frame_return P c _ (equator_regular P t r phi hr),
    nativeFrameLowered_eq_jetRiemann P c t r phi hr]

/-- Every lower slot is transformed through the ACTUAL native frame.
Multilinearity is inherited from the proved native four-linear form. -/
noncomputable def loweredInFrame (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) :
    MultilinearMap ℝ (fun _ : Fin 4 => E4) ℝ :=
  (nativeLoweredTensor P c x hx hθ).compLinearMap (fun _ => F.toLinearEquiv.toLinearMap)

theorem loweredInFrame_change (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (F H : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) (v : Fin 4 → E4) :
    loweredInFrame P c x hx hθ H v=
      loweredInFrame P c x hx hθ F (fun i => F.symm (H (v i))) := by
  simp (config := {congrConsts := false}) [loweredInFrame,MultilinearMap.compLinearMap_apply]

/-- The actual native metric inverse written in an arbitrary frame. Its
input is an arbitrary real coordinate covector, never a positive metric. -/
noncomputable def raiseInFrame (c : Chart) (x : E4)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) (omega : Module.Dual ℝ E4) : E4 :=
  F.symm (nativeSharp P (attachedEuler P c x) (omega.comp F.symm.toLinearEquiv.toLinearMap))

theorem raiseInFrame_pairing (c : Chart) (x : E4)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x))
    (omega : Module.Dual ℝ E4) (u : E4) :
    metric P (attachedEuler P c x) (F (raiseInFrame P c x F omega)) (F u)=omega u := by
  unfold raiseInFrame
  rw [ContinuousLinearEquiv.apply_symm_apply,nativeSharp_pairing]
  change omega (F.symm (F u))=omega u
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Actual inverse-metric frame change, earned from nativeSharp and the
actual transition equivalences, not supplied as a contraction premise. -/
theorem raiseInFrame_change (c : Chart) (x : E4)
    (F H : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x))
    (omega : Module.Dual ℝ E4) :
    raiseInFrame P c x H omega=
      H.symm (F (raiseInFrame P c x F
        (omega.comp (H.symm.toLinearEquiv.toLinearMap.comp F.toLinearEquiv.toLinearMap)))) := by
  have he :
      (omega.comp (H.symm.toLinearEquiv.toLinearMap.comp F.toLinearEquiv.toLinearMap)).comp
          F.symm.toLinearEquiv.toLinearMap=omega.comp H.symm.toLinearEquiv.toLinearMap := by
    ext Z
    change omega (H.symm (F (F.symm Z)))=omega (H.symm Z)
    rw [ContinuousLinearEquiv.apply_symm_apply]
  unfold raiseInFrame
  rw [ContinuousLinearEquiv.apply_symm_apply,he]

end SixBirdsQGGR.Continuum.C2KerrNativeCurvatureTensoriality
end
