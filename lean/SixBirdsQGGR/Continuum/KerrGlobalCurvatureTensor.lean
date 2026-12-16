import SixBirdsQGGR.Continuum.KerrGlobalNativeCurvature
import SixBirdsQGGR.Continuum.KerrNativeCurvatureTensoriality

/-! P5237 SOURCE ONLY, original V2.C2.FAMILY. Actual all-point native
curvature tensor. The generic real cancellation theorem is applied only
after actual all-chart coefficient regularity, C2 pullback applicability,
and a genuine neighborhood return of the actual global connection.
No compiler/checker/generator was run; root owns qualification.
The prospective global-native-curvature parent remains separately qualified.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped BigOperators Topology Manifold ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrGlobalCurvatureTensor
open C2GlobalSphere C2KerrCornerAttachment C2CarterRegularEF.Patches
open C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric C2KerrNativeEulerCoordinates
open C2KerrNativeMusicalChristoffel C2KerrNativeLocalConnection
open C2KerrAllChartLocalConnection C2KerrGlobalConnectionGluing
open C2KerrNativeCurvatureTensoriality C2KerrGlobalNativeCurvature
variable (P : C2KerrCornerAttachment.Parameters)

/-- Actual all-chart coefficients, assembled as continuous bilinear maps. -/
noncomputable def chartGamma (a : Piece) (p : Sphere) (u : E4) : BilinearOperator :=
  ∑ b,∑ d,(ContinuousLinearMap.proj (R := ℝ) b).smulRight
    ((ContinuousLinearMap.proj (R := ℝ) d).smulRight
      (coefficientCoordinates P a p u b d))

theorem chartGamma_apply (a : Piece) (p : Sphere) (u v w : E4) :
    chartGamma P a p u v w=
      ∑ b,∑ d,(v b*w d) • coefficientCoordinates P a p u b d := by
  simp (config := {congrConsts := false}) only [chartGamma,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply,ContinuousLinearMap.smul_apply,smul_smul]

theorem chartGamma_contDiffAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) :
    ContDiffAt ℝ ω (chartGamma P a p) u := by
  apply ContDiffAt.sum
  intro b hb
  apply ContDiffAt.sum
  intro d hd
  exact contDiffAt_const.smulRight
    (contDiffAt_const.smulRight (coefficientCoordinates_contDiffAt P a p u hu b d))

theorem outputCoordinates_eq_covariant (a : Piece) (p : Sphere) (U V : Field P) :
    C2KerrGlobalConnectionGluing.outputCoordinates P a p U V=
      covariant (chartGamma P a p) (C2KerrAllChartLocalConnection.pulled P a p U)
        (C2KerrAllChartLocalConnection.pulled P a p V) := by
  funext u
  dsimp only [C2KerrGlobalConnectionGluing.outputCoordinates,covariant]
  rw [chartGamma_apply]

theorem pulled_eq_inverse (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (V : Field P) :
    C2KerrAllChartLocalConnection.pulled P a p V u=
      (allDerivativeEquiv P a p u hu).symm (V (allParameter P a p u)) := by
  apply (allDerivativeEquiv P a p u hu).injective
  rw [C2KerrAllChartLocalConnection.pushed_pulled,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Actual global-to-coordinate return at a point; only the second field
needs native C1. The genuine neighborhood strengthening follows below. -/
theorem globalCovariant_chart_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U V : Field P)
    (hV : FieldC1At P V (allParameter P a p u)) :
    globalCovariant P U V (allParameter P a p u)=
      allDerivativeEquiv P a p u hu
        (covariant (chartGamma P a p) (C2KerrAllChartLocalConnection.pulled P a p U)
          (C2KerrAllChartLocalConnection.pulled P a p V) u) := by
  rw [globalCovariant_local_return P a p u hu U V hV,
    C2KerrGlobalConnectionGluing.localCovariant_coordinate_return,
    outputCoordinates_eq_covariant]

/-- The actual GLOBAL inner section pulls back to the coordinate
connection on a whole neighborhood. This germ, not center equality, is
used before differentiating it. No extension-independence premise occurs. -/
theorem pulled_globalCovariant_eventuallyEq (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U V : Field P)
    (hV : FieldC1At P V (allParameter P a p u)) :
    C2KerrAllChartLocalConnection.pulled P a p (globalCovariant P U V)=ᶠ[𝓝 u]
      covariant (chartGamma P a p) (C2KerrAllChartLocalConnection.pulled P a p U)
        (C2KerrAllChartLocalConnection.pulled P a p V) := by
  have hVn : ∀ᶠ z in 𝓝 (allParameter P a p u),FieldC1At P V z :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hV
  have hn := (allParameter_analyticAt P a p u hu).continuousAt.tendsto.eventually hVn
  filter_upwards [(allChart P a p).open_target.mem_nhds hu,hn] with v hv hvV
  rw [pulled_eq_inverse P a p v hv,
    globalCovariant_chart_return P a p v hv U V hvV,
    ContinuousLinearEquiv.symm_apply_apply]

theorem pulled_native_bracket (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U V : Field P)
    (hU : FieldC1At P U (allParameter P a p u))
    (hV : FieldC1At P V (allParameter P a p u)) :
    C2KerrAllChartLocalConnection.pulled P a p (VectorField.mlieBracket ProductModel U V) u=
      VectorField.lieBracket ℝ (C2KerrAllChartLocalConnection.pulled P a p U)
        (C2KerrAllChartLocalConnection.pulled P a p V) u := by
  have hnu : MDifferentiableAt ProductModel ProductModel.tangent
      (fun z => (U z : TangentBundle ProductModel (Attached P))) (allParameter P a p u) :=
    hU.mdifferentiableAt (by norm_num)
  have hnv : MDifferentiableAt ProductModel ProductModel.tangent
      (fun z => (V z : TangentBundle ProductModel (Attached P))) (allParameter P a p u) :=
    hV.mdifferentiableAt (by norm_num)
  have hb := VectorField.mpullback_mlieBracket hnu hnv
    (allParameter_analyticAt P a p u hu) (by simp)
  calc
    _=VectorField.mlieBracket CoordinateModel
        (C2KerrAllChartLocalConnection.pulled P a p U)
        (C2KerrAllChartLocalConnection.pulled P a p V) u := hb
    _=_ := by
      change VectorField.mlieBracketWithin CoordinateModel
        (C2KerrAllChartLocalConnection.pulled P a p U)
        (C2KerrAllChartLocalConnection.pulled P a p V) univ u=_
      rw [VectorField.mlieBracketWithin_eq_lieBracketWithin,
        VectorField.lieBracketWithin_univ]

/-- The literal actual global curvature returns to generic iterated
curvature in EVERY actual chart, with earned inner native C1. -/
theorem globalRiemann_chart_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U V W : Field P)
    (hU : FieldC1At P U (allParameter P a p u))
    (hV : FieldC1At P V (allParameter P a p u))
    (hW : ContMDiffAt ProductModel ProductModel.tangent 2
      (fun z => (W z : TangentBundle ProductModel (Attached P))) (allParameter P a p u)) :
    globalRiemann P U V W (allParameter P a p u)=
      allDerivativeEquiv P a p u hu
        (iteratedCurvature (chartGamma P a p) (C2KerrAllChartLocalConnection.pulled P a p U)
          (C2KerrAllChartLocalConnection.pulled P a p V)
          (C2KerrAllChartLocalConnection.pulled P a p W) u) := by
  have hW₁ : FieldC1At P W (allParameter P a p u) := hW.of_le (by norm_num)
  have hVW := inner_global_section_C1 P (allParameter P a p u) V W hV hW
  have hUW := inner_global_section_C1 P (allParameter P a p u) U W hU hW
  have hvw := pulled_globalCovariant_eventuallyEq P a p u hu V W hW₁
  have huw := pulled_globalCovariant_eventuallyEq P a p u hu U W hW₁
  have hb := pulled_native_bracket P a p u hu U V hU hV
  unfold globalRiemann
  rw [globalCovariant_chart_return P a p u hu U (globalCovariant P V W) hVW,
    globalCovariant_chart_return P a p u hu V (globalCovariant P U W) hUW,
    globalCovariant_chart_return P a p u hu (VectorField.mlieBracket ProductModel U V) W hW₁,
    ←map_sub,←map_sub]
  congr 1
  simp (config := {congrConsts := false}) only [iteratedCurvature,covariant,
    hvw.eq_of_nhds,hvw.fderiv_eq,huw.eq_of_nhds,huw.fderiv_eq,hb]

/-- Earned all-point C2 and actual analytic G discharge the GENERIC real
Hessian cancellation theorem. No EF or angular nonpolarity restriction. -/
theorem globalRiemann_chart_central_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U V W : Field P)
    (hU : FieldC1At P U (allParameter P a p u))
    (hV : FieldC1At P V (allParameter P a p u))
    (hW : ContMDiffAt ProductModel ProductModel.tangent 2
      (fun z => (W z : TangentBundle ProductModel (Attached P))) (allParameter P a p u)) :
    globalRiemann P U V W (allParameter P a p u)=
      allDerivativeEquiv P a p u hu
        (curvatureValue (chartGamma P a p) u
          (C2KerrAllChartLocalConnection.pulled P a p U u)
          (C2KerrAllChartLocalConnection.pulled P a p V u)
          (C2KerrAllChartLocalConnection.pulled P a p W u)) := by
  rw [globalRiemann_chart_return P a p u hu U V W hU hV hW]
  rw [iteratedCurvature_eq_value _ _ _ _ u
    ((chartGamma_contDiffAt P a p u hu).differentiableAt (by simp))
    (C2KerrAllChartLocalConnection.pulled_differentiableAt P a p u hu U hU)
    (C2KerrAllChartLocalConnection.pulled_differentiableAt P a p u hu V hV)
    (C2KerrGlobalConnectionGluing.pulled_contDiffAt_order P a p u hu 2 (by simp) W hW)]

/-- Push the accepted generic coordinateTensor into the entire native
fiber. Its multilinearity is supplied by proved linear-map composition. -/
noncomputable def chartTensor (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) :
    MultilinearMap ℝ (fun _ : Fin 3 => GlobalNative P (allParameter P a p u))
      (GlobalNative P (allParameter P a p u)) :=
  (allDerivativeEquiv P a p u hu).toLinearEquiv.toLinearMap.compMultilinearMap
    ((coordinateTensor (chartGamma P a p) u).compLinearMap
      (fun _ => (allDerivativeEquiv P a p u hu).symm.toLinearEquiv.toLinearMap))

theorem chartTensor_apply (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target)
    (v : Fin 3 → GlobalNative P (allParameter P a p u)) :
    chartTensor P a p u hu v=allDerivativeEquiv P a p u hu
      (curvatureValue (chartGamma P a p) u
        ((allDerivativeEquiv P a p u hu).symm (v 0))
        ((allDerivativeEquiv P a p u hu).symm (v 1))
        ((allDerivativeEquiv P a p u hu).symm (v 2))) := rfl

theorem chartTensor_field_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U V W : Field P)
    (hU : FieldC1At P U (allParameter P a p u))
    (hV : FieldC1At P V (allParameter P a p u))
    (hW : ContMDiffAt ProductModel ProductModel.tangent 2
      (fun z => (W z : TangentBundle ProductModel (Attached P))) (allParameter P a p u)) :
    globalRiemann P U V W (allParameter P a p u)=
      chartTensor P a p u hu ![U (allParameter P a p u),V (allParameter P a p u),
        W (allParameter P a p u)] := by
  rw [globalRiemann_chart_central_return P a p u hu U V W hU hV hW,chartTensor_apply]
  simp (config := {congrConsts := false}) only
    [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      pulled_eq_inverse P a p u hu] <;> rfl

/-- Choose only independently earned chart data. No curvature return or
descent endpoint is a field in the chosen object. -/
noncomputable def globalTensor (z : Attached P) :
    MultilinearMap ℝ (fun _ : Fin 3 => GlobalNative P z) (GlobalNative P z) :=
  let R := representation P z
  chartTensor P R.1 R.2.1 R.2.2.1 R.2.2.2.1

/-- Actual field-evaluation return at EVERY native point. -/
theorem globalTensor_field_return (z : Attached P) (U V W : Field P)
    (hU : FieldC1At P U z) (hV : FieldC1At P V z)
    (hW : ContMDiffAt ProductModel ProductModel.tangent 2
      (fun q => (W q : TangentBundle ProductModel (Attached P))) z) :
    globalRiemann P U V W z=globalTensor P z ![U z,V z,W z] := by
  let R := representation P z
  have hz : allParameter P R.1 R.2.1 R.2.2.1=z := R.2.2.2.2
  have hU' : FieldC1At P U (allParameter P R.1 R.2.1 R.2.2.1) := by rw [hz]; exact hU
  have hV' : FieldC1At P V (allParameter P R.1 R.2.1 R.2.2.1) := by rw [hz]; exact hV
  have hW' : ContMDiffAt ProductModel ProductModel.tangent 2
      (fun q => (W q : TangentBundle ProductModel (Attached P)))
      (allParameter P R.1 R.2.1 R.2.2.1) := by rw [hz]; exact hW
  let T0 : MultilinearMap ℝ (fun _ : Fin 3 => E2 × E2) (E2 × E2) :=
    chartTensor P R.1 R.2.1 R.2.2.1 R.2.2.2.1
  have h : (globalRiemann P U V W (allParameter P R.1 R.2.1 R.2.2.1) : E2 × E2)=
      T0 ![(U (allParameter P R.1 R.2.1 R.2.2.1) : E2 × E2),
        (V (allParameter P R.1 R.2.1 R.2.2.1) : E2 × E2),
        (W (allParameter P R.1 R.2.1 R.2.2.1) : E2 × E2)] :=
    chartTensor_field_return P R.1 R.2.1 R.2.2.1 R.2.2.2.1 U V W hU' hV' hW'
  have hleft := congrArg (fun q : Attached P => (globalRiemann P U V W q : E2 × E2)) hz
  have hright := congrArg (fun q : Attached P =>
    T0 ![(U q : E2 × E2),(V q : E2 × E2),(W q : E2 × E2)]) hz
  change (globalRiemann P U V W z : E2 × E2)=
    T0 ![(U z : E2 × E2),(V z : E2 × E2),(W z : E2 × E2)]
  exact hleft.symm.trans (h.trans hright)

theorem globalRiemann_depends_only_on_values (z : Attached P) (U V W U' V' W' : Field P)
    (hU : FieldC1At P U z) (hV : FieldC1At P V z)
    (hW : ContMDiffAt ProductModel ProductModel.tangent 2
      (fun q => (W q : TangentBundle ProductModel (Attached P))) z)
    (hU' : FieldC1At P U' z) (hV' : FieldC1At P V' z)
    (hW' : ContMDiffAt ProductModel ProductModel.tangent 2
      (fun q => (W' q : TangentBundle ProductModel (Attached P))) z)
    (eU : U z=U' z) (eV : V z=V' z) (eW : W z=W' z) :
    globalRiemann P U V W z=globalRiemann P U' V' W' z := by
  rw [globalTensor_field_return P z U V W hU hV hW,
    globalTensor_field_return P z U' V' W' hU' hV' hW',eU,eV,eW]

/-- Uniqueness uses earned smooth representatives for EVERY native vector,
so the characterization does not lose any corner/pole tangent directions. -/
theorem globalTensor_unique (z : Attached P)
    (T : MultilinearMap ℝ (fun _ : Fin 3 => GlobalNative P z) (GlobalNative P z))
    (hT : ∀ U V W : Field P,FieldC1At P U z → FieldC1At P V z →
      ContMDiffAt ProductModel ProductModel.tangent 2
        (fun q => (W q : TangentBundle ProductModel (Attached P))) z →
      globalRiemann P U V W z=T ![U z,V z,W z]) :
    T=globalTensor P z := by
  apply MultilinearMap.ext
  intro v
  obtain ⟨U,hUX,hU⟩ := exists_native_smooth_test P z (v 0)
  obtain ⟨V,hVY,hV⟩ := exists_native_smooth_test P z (v 1)
  obtain ⟨W,hWZ,hW⟩ := exists_native_smooth_test P z (v 2)
  have hv : ![U z,V z,W z]=v := by
    funext i
    fin_cases i <;> simp (config := {congrConsts := false}) [hUX,hVY,hWZ]
  have hU₁ : FieldC1At P U z := hU.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)
  have hV₁ : FieldC1At P V z := hV.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)
  have hW₂ : ContMDiffAt ProductModel ProductModel.tangent 2
      (fun q => (W q : TangentBundle ProductModel (Attached P))) z := hW.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have he := (hT U V W hU₁ hV₁ hW₂).symm.trans
    (globalTensor_field_return P z U V W hU₁ hV₁ hW₂)
  simpa (config := {congrConsts := false}) only [hv] using he

/-- Every admissible all-chart representation produces the same actual
native multilinear map, independently of the chosen representation. -/
theorem chartTensor_eq_globalTensor (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) :
    chartTensor P a p u hu=globalTensor P (allParameter P a p u) := by
  apply globalTensor_unique P
  intro U V W hU hV hW
  exact chartTensor_field_return P a p u hu U V W hU hV hW

theorem chartTensor_representation_independent (a b : Piece) (p q : Sphere) (u v : E4)
    (hu : u∈(allChart P a p).target) (hv : v∈(allChart P b q).target)
    (hsame : allParameter P a p u=allParameter P b q v) :
    chartTensor P a p u hu=chartTensor P b q v hv := by
  rw [chartTensor_eq_globalTensor,chartTensor_eq_globalTensor,hsame]

/-- Every native triple is evaluated by actual smooth sections and the
literal actual global iterated curvature. No test-extension premise. -/
theorem globalTensor_every_tangent_realized (z : Attached P) (X Y Z : GlobalNative P z) :
    ∃ U V W : Field P,U z=X ∧ V z=Y ∧ W z=Z ∧
      ContMDiffAt ProductModel ProductModel.tangent ∞
        (fun q => (U q : TangentBundle ProductModel (Attached P))) z ∧
      ContMDiffAt ProductModel ProductModel.tangent ∞
        (fun q => (V q : TangentBundle ProductModel (Attached P))) z ∧
      ContMDiffAt ProductModel ProductModel.tangent ∞
        (fun q => (W q : TangentBundle ProductModel (Attached P))) z ∧
      globalTensor P z ![X,Y,Z]=globalRiemann P U V W z := by
  obtain ⟨U,hUX,hU⟩ := exists_native_smooth_test P z X
  obtain ⟨V,hVY,hV⟩ := exists_native_smooth_test P z Y
  obtain ⟨W,hWZ,hW⟩ := exists_native_smooth_test P z Z
  refine ⟨U,V,W,hUX,hVY,hWZ,hU,hV,hW,?_⟩
  rw [globalTensor_field_return P z U V W
    (hU.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)) (hV.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)) (hW.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)),hUX,hVY,hWZ]

/-- Actual EF identification, using the genuine accepted global/local
native curvature return and the already accepted local tensor. This is
an identity in the FULL native fiber, at every regular/nonpolar EF point. -/
theorem globalTensor_EF_identification (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) :
    globalTensor P (attachedEuler P c x)=nativeTensor P c x hx hθ := by
  symm
  apply globalTensor_unique P
  intro U V W hU hV hW
  rw [globalRiemann_EF_return P c x hx hθ U V W hU hV hW,
    nativeTensor_field_return P c x hx hθ U V W hU hV hW]

end SixBirdsQGGR.Continuum.C2KerrGlobalCurvatureTensor
end
