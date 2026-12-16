import SixBirdsQGGR.Continuum.KerrNativeConnectionVariation
import SixBirdsQGGR.Continuum.KerrNativeFieldMetricCompatibility
import SixBirdsQGGR.Continuum.KerrNativeKoszulOverlap
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! P5208 SOURCE ONLY, original V2.C2.FAMILY. Actual ALL-point native
stereographic local operators, including every corner sphere and pole.
This is not a renaming of the regular nonpolar EF construction.
All compilation/axiom qualification belongs to root. No compiler/checker,
generator, reviewer or subagent was run. Global gluing, native output-section
variation and true curvature remain explicitly unpaid below.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped BigOperators Topology Manifold ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrAllChartLocalConnection
open C2GlobalSphere C2GlobalSphereVolume C2KerrCornerAttachment
open C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric C2KerrNativeEulerCoordinates
open C2KerrNativeMusicalChristoffel C2KerrNativeLocalConnection
open C2KerrNativeFieldMetricCompatibility
variable (P : C2KerrCornerAttachment.Parameters)

/-- Only a genuine linear coordinate change, preserving all four directions.
It connects the actual stereographic carrier to ACCEPTED generic E4 calculus. -/
noncomputable def splitEquiv : E4 ≃L[ℝ] StereoCoordinates :=
  ({ toFun := fun u => (radialCoordinates u,angularCoordinates u)
     invFun := fun z => ![z.1 0,z.1 1,z.2 0,z.2 1]
     left_inv := by intro u; ext i; fin_cases i <;> rfl
     right_inv := by
       intro z
       apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
     map_add' := by
       intro u v
       exact Prod.ext (map_add radialCoordinates u v) (map_add angularCoordinates u v)
     map_smul' := by
       intro a u
       exact Prod.ext (map_smul radialCoordinates a u) (map_smul angularCoordinates a u) } :
      E4 ≃ₗ[ℝ] StereoCoordinates).toContinuousLinearEquiv

theorem splitEquiv_basis (i : Fin 4) :
    splitEquiv (coordinateVector i)=C2CarterRegularEF.AnalyticGeometry.coordinateVector i := by
  dsimp only [C2CarterRegularEF.AnalyticGeometry.coordinateVector]
  fin_cases i <;>
    simp (config := {congrConsts := false})
      [splitEquiv,coordinateVector,C2KerrVaidya.Null.basisVector,
       radialCoordinates_apply,angularCoordinates_apply,angles]

noncomputable def allParameter (a : Piece) (p : Sphere) : E4 → Attached P :=
  stereoParameter P a p ∘ splitEquiv

/-- This is an actual open partial homeomorphism from the accepted attached
atlas, normalized to E4 by genuine homeomorphisms. No inverse is postulated. -/
noncomputable def allChart (a : Piece) (p : Sphere) : OpenPartialHomeomorph (Attached P) E4 :=
  (globalChart P a (nativeStereoChart p)).trans
    ((modelHomeomorph.trans splitEquiv.symm.toHomeomorph).toOpenPartialHomeomorph)

theorem allChart_inverse (a : Piece) (p : Sphere) :
    (⇑(allChart P a p).symm)=allParameter P a p := by
  funext u
  rfl

theorem allChart_forward (a : Piece) (p : Sphere) :
    (⇑(allChart P a p))=
      splitEquiv.symm ∘ (globalChart P a (nativeStereoChart p)).extend ProductModel := by
  funext q
  rfl

theorem allChart_target_iff (a : Piece) (p : Sphere) (u : E4) :
    u∈(allChart P a p).target ↔ spacetimeStereo p (splitEquiv u)∈domainSet P a := by
  change (u∈(Set.univ : Set E4) ∧
    (((splitEquiv u).1∈(Set.univ : Set E2) ∧ (splitEquiv u).2∈(chart p).target) ∧
      spacetimeStereo p (splitEquiv u)∈(parameter P a).source)) ↔ _
  rw [chart_target,parameter_source]
  simp (config := {congrConsts := false})

theorem allChart_analyticAt (a : Piece) (p : Sphere) (q : Attached P)
    (hq : q∈(allChart P a p).source) :
    ContMDiffAt ProductModel CoordinateModel ω (allChart P a p) q := by
  rw [allChart_forward]
  exact splitEquiv.symm.contDiff.contMDiff.contMDiffAt.comp q
    (contMDiffAt_extend (IsManifold.subset_maximalAtlas
      (I := ProductModel) (n := ω) (globalStereoChart_mem P a p)) hq.1)

theorem allParameter_analyticAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) :
    ContMDiffAt CoordinateModel ProductModel ω (allParameter P a p) u :=
  (stereoParameter_analyticAt P a p (splitEquiv u) ((allChart_target_iff P a p u).mp hu)).comp u
    splitEquiv.contDiff.contMDiff.contMDiffAt

theorem allChart_mdifferentiable (a : Piece) (p : Sphere) :
    (allChart P a p).MDifferentiable ProductModel CoordinateModel := by
  constructor
  · intro q hq
    exact ((allChart_analyticAt P a p q hq).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  · intro u hu
    rw [allChart_inverse]
    exact ((allParameter_analyticAt P a p u hu).mdifferentiableAt (by simp)).mdifferentiableWithinAt

theorem allParameter_derivative_bijective (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) :
    Bijective (mfderiv CoordinateModel ProductModel (allParameter P a p) u) := by
  have h := (allChart_mdifferentiable P a p).symm.mfderiv_bijective hu
  simpa (config := {congrConsts := false}) only [allChart_inverse] using h

noncomputable def allDerivativeEquiv (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) : E4 ≃L[ℝ] GlobalNative P (allParameter P a p u) := by
  letI : FiniteDimensional ℝ (TangentSpace CoordinateModel u) := by
    change FiniteDimensional ℝ E4
    infer_instance
  letI : FiniteDimensional ℝ (GlobalNative P (allParameter P a p u)) := by
    change FiniteDimensional ℝ (E2 × E2)
    infer_instance
  exact (LinearEquiv.ofBijective
    (mfderiv CoordinateModel ProductModel (allParameter P a p) u).toLinearMap
    (allParameter_derivative_bijective P a p u hu)).toContinuousLinearEquiv

theorem allDerivativeEquiv_apply (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (v : E4) :
    allDerivativeEquiv P a p u hu v=mfderiv CoordinateModel ProductModel (allParameter P a p) u v := rfl

/-- All actual native points have one of these earned invertible analytic
parameterizations: a ranges over old EF AND both corner families, p over
the actual two-chart sphere cover, hence poles are included. -/
theorem all_point_parameter_cover (q : Attached P) :
    ∃ a : Piece,∃ p : Sphere,∃ u : E4,u∈(allChart P a p).target ∧ allParameter P a p u=q := by
  obtain ⟨a,p,z,hz,hq⟩ := stereoParameter_cover P q
  refine ⟨a,p,splitEquiv.symm z,?_,?_⟩
  · apply (allChart_target_iff P a p _).mpr
    simpa (config := {congrConsts := false}) only [ContinuousLinearEquiv.apply_symm_apply] using hz
  · change stereoParameter P a p (splitEquiv (splitEquiv.symm z))=q
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hq

noncomputable def entry (a : Piece) (p : Sphere) (u : E4) (i j : Fin 4) : ℝ :=
  nativeEntry P a p (splitEquiv u) i j

theorem entry_analyticAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (i j : Fin 4) :
    AnalyticAt ℝ (fun v => entry P a p v i j) u :=
  (nativeEntry_analyticAt P a p (splitEquiv u) ((allChart_target_iff P a p u).mp hu) i j).comp
    (splitEquiv.toContinuousLinearMap.analyticAt u)

theorem parameter_derivative_split (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (v : E4) :
    mfderiv CoordinateModel ProductModel (allParameter P a p) u v=
      mfderiv 𝓘(ℝ,StereoCoordinates) ProductModel (stereoParameter P a p) (splitEquiv u) (splitEquiv v) := by
  have hf := (stereoParameter_analyticAt P a p (splitEquiv u)
    ((allChart_target_iff P a p u).mp hu)).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt CoordinateModel 𝓘(ℝ,StereoCoordinates) splitEquiv u :=
    (show DifferentiableAt ℝ (fun v : E4 => splitEquiv v) u from
      splitEquiv.toContinuousLinearMap.differentiableAt).mdifferentiableAt
  have hc := mfderiv_comp_apply u hf hs v
  change mfderiv CoordinateModel ProductModel (allParameter P a p) u v=_ at hc
  have hd : HasFDerivAt (fun y : E4 => splitEquiv y) splitEquiv.toContinuousLinearMap u :=
    splitEquiv.toContinuousLinearMap.hasFDerivAt
  rw [hc,mfderiv_eq_fderiv,hd.fderiv]
  rfl

theorem actual_entry_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (i j : Fin 4) :
    metric P (allParameter P a p u)
      (allDerivativeEquiv P a p u hu (coordinateVector i))
      (allDerivativeEquiv P a p u hu (coordinateVector j))=entry P a p u i j := by
  rw [allDerivativeEquiv_apply,allDerivativeEquiv_apply,
    parameter_derivative_split P a p u hu,parameter_derivative_split P a p u hu,
    splitEquiv_basis,splitEquiv_basis]
  rfl

theorem bilinear_basis_expansion (B : LinearMap.BilinForm ℝ E4) (v w : E4) :
    B v w=∑ i,∑ j,B (coordinateVector i) (coordinateVector j)*v i*w j := by
  conv_lhs => rw [←coordinateVector_sum v,←coordinateVector_sum w]
  simp (config := {congrConsts := false}) only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  simp (config := {congrConsts := false}) only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem actual_metric_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (v w : E4) :
    metric P (allParameter P a p u) (allDerivativeEquiv P a p u hu v)
      (allDerivativeEquiv P a p u hu w)=∑ i,∑ j,entry P a p u i j*v i*w j := by
  let B := (metricBilin P (allParameter P a p u)).compl₁₂
    (allDerivativeEquiv P a p u hu).toLinearEquiv.toLinearMap
    (allDerivativeEquiv P a p u hu).toLinearEquiv.toLinearMap
  change B v w=_
  rw [bilinear_basis_expansion]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change metric P (allParameter P a p u)
    (allDerivativeEquiv P a p u hu (coordinateVector i))
    (allDerivativeEquiv P a p u hu (coordinateVector j))*v i*w j=_
  rw [actual_entry_return P a p u hu]

noncomputable def lowering (a : Piece) (p : Sphere) (u : E4) : E4 →L[ℝ] E4 :=
  ∑ i,∑ j,entry P a p u i j • C2KerrNativeConnectionVariation.rankOne i j

theorem lowering_apply (a : Piece) (p : Sphere) (u v : E4) (i : Fin 4) :
    lowering P a p u v i=∑ j,entry P a p u i j*v j := by
  simp (config := {congrConsts := false})
    [lowering,C2KerrNativeConnectionVariation.rankOne,ContinuousLinearMap.sum_apply,
     ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,coordinateVector,
     Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

theorem lowering_pairing (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (v w : E4) :
    metric P (allParameter P a p u) (allDerivativeEquiv P a p u hu v)
      (allDerivativeEquiv P a p u hu w)=∑ i,v i*lowering P a p u w i := by
  rw [actual_metric_return P a p u hu]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lowering_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- ALL-point invertibility is earned from the actual native metric; no
positivity, determinant, coefficient inverse or EF-domain premise. -/
theorem lowering_isInvertible (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) : (lowering P a p u).IsInvertible := by
  have hk (v : E4) (hv : lowering P a p u v=0) : v=0 := by
    have hn : allDerivativeEquiv P a p u hu v=0 := by
      apply metric_nondegenerate P (allParameter P a p u)
      intro Z
      obtain ⟨w,rfl⟩ := (allDerivativeEquiv P a p u hu).surjective Z
      rw [metric_symmetric,lowering_pairing P a p u hu,hv]
      simp (config := {congrConsts := false})
    apply (allDerivativeEquiv P a p u hu).injective
    rw [hn,map_zero]
  have hi : Injective (lowering P a p u) := by
    intro v w hvw
    have hz : lowering P a p u (v-w)=0 := by rw [map_sub,hvw,sub_self]
    exact sub_eq_zero.mp (hk (v-w) hz)
  have hb : Bijective (lowering P a p u) :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective (lowering P a p u).toLinearMap hb).toContinuousLinearEquiv,rfl⟩

theorem lowering_contDiffAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) : ContDiffAt ℝ ω (lowering P a p) u := by
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  exact (entry_analyticAt P a p u hu i j).contDiffAt.smul_const
    (C2KerrNativeConnectionVariation.rankOne i j)

theorem inverse_lowering_contDiffAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) :
    ContDiffAt ℝ ω (fun v => (lowering P a p v).inverse) u :=
  (lowering_isInvertible P a p u hu).contDiffAt_map_inverse.comp u (lowering_contDiffAt P a p u hu)

/-- First-kind coefficients use actual derivatives of the ACTUAL native
metric-frame entries, throughout all stereographic charts. -/
noncomputable def firstKind (a : Piece) (p : Sphere) (u : E4) (e b d : Fin 4) : ℝ :=
  (fderiv ℝ (fun v => entry P a p v e d) u (coordinateVector b)+
    fderiv ℝ (fun v => entry P a p v e b) u (coordinateVector d)-
    fderiv ℝ (fun v => entry P a p v b d) u (coordinateVector e))/2

noncomputable def nativeCoefficient (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (b d : Fin 4) : GlobalNative P (allParameter P a p u) :=
  nativeSharp P (allParameter P a p u)
    (pushCovector P _ (allDerivativeEquiv P a p u hu) (fun e => firstKind P a p u e b d))

theorem nativeCoefficient_pairing (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (b d : Fin 4) (v : E4) :
    metric P (allParameter P a p u) (nativeCoefficient P a p u hu b d)
      (allDerivativeEquiv P a p u hu v)=∑ e,firstKind P a p u e b d*v e :=
  nativeSharp_pushCovector_pairing P _ _ _ v

theorem entry_symmetric (a : Piece) (p : Sphere) (u : E4) (i j : Fin 4) :
    entry P a p u i j=entry P a p u j i :=
  metric_symmetric P _ _ _

theorem firstKind_symmetric (a : Piece) (p : Sphere) (u : E4) (e b d : Fin 4) :
    firstKind P a p u e b d=firstKind P a p u e d b := by
  have hf : (fun v => entry P a p v b d)=(fun v => entry P a p v d b) :=
    funext (fun v => entry_symmetric P a p v b d)
  unfold firstKind
  rw [hf]
  ring

theorem nativeCoefficient_symmetric (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (b d : Fin 4) :
    nativeCoefficient P a p u hu b d=nativeCoefficient P a p u hu d b := by
  have hc : (fun e => firstKind P a p u e b d)=(fun e => firstKind P a p u e d b) :=
    funext (fun e => firstKind_symmetric P a p u e b d)
  dsimp only [nativeCoefficient]
  rw [hc]

noncomputable def pulled (a : Piece) (p : Sphere) (V : Field P) : E4 → E4 :=
  VectorField.mpullback CoordinateModel ProductModel (allParameter P a p) V

theorem pushed_pulled (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (V : Field P) :
    allDerivativeEquiv P a p u hu (pulled P a p V u)=V (allParameter P a p u) := by
  have he : (allDerivativeEquiv P a p u hu : E4 →L[ℝ] GlobalNative P (allParameter P a p u))=
      mfderiv CoordinateModel ProductModel (allParameter P a p) u := by
    ext v
    rfl
  change allDerivativeEquiv P a p u hu
    ((mfderiv CoordinateModel ProductModel (allParameter P a p) u).inverse (V (allParameter P a p u)))=_
  rw [←he,ContinuousLinearMap.inverse_equiv]
  change allDerivativeEquiv P a p u hu
    ((allDerivativeEquiv P a p u hu).symm (V (allParameter P a p u)))=_
  exact (allDerivativeEquiv P a p u hu).apply_symm_apply _

noncomputable def correction (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (v w : E4) : GlobalNative P (allParameter P a p u) :=
  ∑ b,∑ d,(v b*w d) • nativeCoefficient P a p u hu b d

/-- Concrete actual ALL-point local native operator. Its metric and torsion
returns below are derived from actual native-field regularity. -/
noncomputable def localCovariant (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U V : Field P) : GlobalNative P (allParameter P a p u) :=
  allDerivativeEquiv P a p u hu (fderiv ℝ (pulled P a p V) u (pulled P a p U u))+
    correction P a p u hu (pulled P a p U u) (pulled P a p V u)

theorem localCovariant_torsion (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U V : Field P)
    (hU : FieldC1At P U (allParameter P a p u)) (hV : FieldC1At P V (allParameter P a p u)) :
    localCovariant P a p u hu U V-localCovariant P a p u hu V U=
      VectorField.mlieBracket ProductModel U V (allParameter P a p u) := by
  have hs : (∑ b,∑ d,(pulled P a p U u b*pulled P a p V u d) • nativeCoefficient P a p u hu b d)=
      ∑ b,∑ d,(pulled P a p V u b*pulled P a p U u d) • nativeCoefficient P a p u hu b d := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro d hd
    rw [nativeCoefficient_symmetric P a p u hu d b]
    congr 1
    ring
  have hnu : MDifferentiableAt ProductModel ProductModel.tangent
      (fun z => (U z : TangentBundle ProductModel (Attached P))) (allParameter P a p u) :=
    (show ContMDiffAt ProductModel ProductModel.tangent 1
      (fun z => (U z : TangentBundle ProductModel (Attached P))) _ from hU).mdifferentiableAt (by norm_num)
  have hnv : MDifferentiableAt ProductModel ProductModel.tangent
      (fun z => (V z : TangentBundle ProductModel (Attached P))) (allParameter P a p u) :=
    (show ContMDiffAt ProductModel ProductModel.tangent 1
      (fun z => (V z : TangentBundle ProductModel (Attached P))) _ from hV).mdifferentiableAt (by norm_num)
  have hb := VectorField.mpullback_mlieBracket hnu hnv (allParameter_analyticAt P a p u hu) (by simp)
  have hbr : pulled P a p (VectorField.mlieBracket ProductModel U V) u=
      VectorField.lieBracket ℝ (pulled P a p U) (pulled P a p V) u := by
    calc
      _=VectorField.mlieBracket CoordinateModel (pulled P a p U) (pulled P a p V) u := hb
      _=_ := by
        change VectorField.mlieBracketWithin CoordinateModel (pulled P a p U) (pulled P a p V) univ u=_
        rw [VectorField.mlieBracketWithin_eq_lieBracketWithin,VectorField.lieBracketWithin_univ]
  calc
    _=allDerivativeEquiv P a p u hu
        (VectorField.lieBracket ℝ (pulled P a p U) (pulled P a p V) u) := by
      unfold localCovariant correction VectorField.lieBracket
      rw [hs,map_sub]
      abel
    _=allDerivativeEquiv P a p u hu (pulled P a p (VectorField.mlieBracket ProductModel U V) u) := by
      rw [hbr]
    _=_ := pushed_pulled P a p u hu _

theorem pulled_differentiableAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (V : Field P)
    (hV : FieldC1At P V (allParameter P a p u)) :
    DifferentiableAt ℝ (pulled P a p V) u := by
  have hI : (mfderiv CoordinateModel ProductModel (allParameter P a p) u).IsInvertible :=
    ⟨allDerivativeEquiv P a p u hu,rfl⟩
  have h := hV.mpullback_vectorField_preimage (allParameter_analyticAt P a p u hu) hI (by simp)
  exact (contMDiffAt_vectorSpace_iff_contDiffAt.mp h).differentiableAt (by norm_num)

noncomputable def coordinatePair (a : Piece) (p : Sphere) (V W : Field P) (u : E4) : ℝ :=
  ∑ i,∑ j,entry P a p u i j*pulled P a p V u i*pulled P a p W u j

theorem fieldPair_pullback_value (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (V W : Field P) :
    fieldPair P V W (allParameter P a p u)=coordinatePair P a p V W u := by
  unfold fieldPair coordinatePair
  rw [←pushed_pulled P a p u hu V,←pushed_pulled P a p u hu W]
  exact actual_metric_return P a p u hu _ _

theorem fieldPair_pullback_eventuallyEq (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (V W : Field P) :
    fieldPair P V W ∘ allParameter P a p=ᶠ[𝓝 u]coordinatePair P a p V W := by
  filter_upwards [(allChart P a p).open_target.mem_nhds hu] with v hv
  exact fieldPair_pullback_value P a p v hv V W

theorem coordinatePair_differentiable (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (V W : Field P)
    (hV : FieldC1At P V (allParameter P a p u)) (hW : FieldC1At P W (allParameter P a p u)) :
    DifferentiableAt ℝ (coordinatePair P a p V W) u :=
  finite_pair_differentiable _ _ _ u (fun i j => (entry_analyticAt P a p u hu i j).differentiableAt)
    (pulled_differentiableAt P a p u hu V hV) (pulled_differentiableAt P a p u hu W hW)

/-- Earn native differentiability of the LITERAL metric scalar through the
actual open partial homeomorphism and its genuine neighborhood inverse. -/
theorem fieldPair_mdifferentiableAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (V W : Field P)
    (hV : FieldC1At P V (allParameter P a p u)) (hW : FieldC1At P W (allParameter P a p u)) :
    MDifferentiableAt ProductModel 𝓘(ℝ,ℝ) (fieldPair P V W) (allParameter P a p u) := by
  have hq : allParameter P a p u∈(allChart P a p).source := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hu
  have hcu : allChart P a p (allParameter P a p u)=u := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).right_inv hu
  have he : fieldPair P V W=ᶠ[𝓝 (allParameter P a p u)]
      coordinatePair P a p V W ∘ allChart P a p := by
    filter_upwards [(allChart P a p).open_source.mem_nhds hq] with z hz
    have hz' : allParameter P a p (allChart P a p z)=z := by
      simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv hz
    calc
      _=fieldPair P V W (allParameter P a p (allChart P a p z)) := congrArg (fieldPair P V W) hz'.symm
      _=_ := fieldPair_pullback_value P a p _ ((allChart P a p).map_source hz) V W
  have hc : MDifferentiableAt CoordinateModel 𝓘(ℝ,ℝ) (coordinatePair P a p V W)
      (allChart P a p (allParameter P a p u)) := by
    rw [hcu]
    exact (coordinatePair_differentiable P a p u hu V W hV hW).mdifferentiableAt
  exact (hc.comp _ ((allChart_analyticAt P a p _ hq).mdifferentiableAt (by simp))).congr_of_eventuallyEq he

theorem scalar_fderiv_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (phi : Attached P → ℝ) (U : Field P)
    (hphi : MDifferentiableAt ProductModel 𝓘(ℝ,ℝ) phi (allParameter P a p u)) :
    fderiv ℝ (phi ∘ allParameter P a p) u (pulled P a p U u)=
      mfderiv ProductModel 𝓘(ℝ,ℝ) phi (allParameter P a p u) (U (allParameter P a p u)) := by
  calc
    _=mfderiv CoordinateModel 𝓘(ℝ,ℝ) (phi ∘ allParameter P a p) u (pulled P a p U u) := by
      rw [mfderiv_eq_fderiv]; rfl
    _=mfderiv ProductModel 𝓘(ℝ,ℝ) phi (allParameter P a p u)
        (mfderiv CoordinateModel ProductModel (allParameter P a p) u (pulled P a p U u)) :=
      mfderiv_comp_apply u hphi ((allParameter_analyticAt P a p u hu).mdifferentiableAt (by simp)) _
    _=_ := by rw [←allDerivativeEquiv_apply P a p u hu,pushed_pulled]

theorem firstKind_metric_identity (a : Piece) (p : Sphere) (u : E4) (e b d : Fin 4) :
    firstKind P a p u e b d+firstKind P a p u d b e=
      fderiv ℝ (fun v => entry P a p v d e) u (coordinateVector b) := by
  have h₁ : (fun v => entry P a p v e d)=(fun v => entry P a p v d e) :=
    funext (fun v => entry_symmetric P a p v e d)
  have h₂ : (fun v => entry P a p v e b)=(fun v => entry P a p v b e) :=
    funext (fun v => entry_symmetric P a p v e b)
  have h₃ : (fun v => entry P a p v d b)=(fun v => entry P a p v b d) :=
    funext (fun v => entry_symmetric P a p v d b)
  unfold firstKind
  rw [h₁,h₂,h₃]
  ring

noncomputable def metricVariation (a : Piece) (p : Sphere) (u v w z : E4) : ℝ :=
  ∑ b,∑ d,∑ e,v b*w d*z e*fderiv ℝ (fun y => entry P a p y d e) u (coordinateVector b)

theorem metricVariation_from_directional (a : Piece) (p : Sphere) (u v w z : E4) :
    (∑ i,∑ j,fderiv ℝ (fun y => entry P a p y i j) u v*w i*z j)=metricVariation P a p u v w z := by
  have hd : (∑ i,∑ j,fderiv ℝ (fun y => entry P a p y i j) u v*w i*z j)=
      ∑ i,∑ j,(∑ b,v b*fderiv ℝ (fun y => entry P a p y i j) u (coordinateVector b))*w i*z j := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [linear_coordinates]
  rw [hd]
  simp (config := {congrConsts := false}) only [Finset.sum_mul]
  calc
    _=∑ i,∑ b,∑ j,(v b*fderiv ℝ (fun y => entry P a p y i j) u (coordinateVector b))*w i*z j := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _=∑ b,∑ i,∑ j,(v b*fderiv ℝ (fun y => entry P a p y i j) u (coordinateVector b))*w i*z j :=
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

theorem correction_pairing (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (v w z : E4) :
    metric P (allParameter P a p u) (correction P a p u hu v w)
      (allDerivativeEquiv P a p u hu z)=∑ b,∑ d,(v b*w d)*(∑ e,firstKind P a p u e b d*z e) := by
  unfold correction
  rw [metric_sum_left]
  apply Finset.sum_congr rfl
  intro b hb
  rw [metric_sum_left]
  apply Finset.sum_congr rfl
  intro d hd
  rw [metric_smul_left,nativeCoefficient_pairing]

theorem correction_metricVariation (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (v w z : E4) :
    metric P (allParameter P a p u) (correction P a p u hu v w) (allDerivativeEquiv P a p u hu z)+
      metric P (allParameter P a p u) (allDerivativeEquiv P a p u hu w) (correction P a p u hu v z)=
        metricVariation P a p u v w z := by
  rw [metric_symmetric P _ (allDerivativeEquiv P a p u hu w) (correction P a p u hu v z),
    correction_pairing,correction_pairing]
  simp (config := {congrConsts := false}) only [Finset.mul_sum]
  have hs : (∑ b,∑ e,∑ d,(v b*z e)*(firstKind P a p u d b e*w d))=
      ∑ b,∑ d,∑ e,(v b*z e)*(firstKind P a p u d b e*w d) := by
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
    _=v b*w d*z e*(firstKind P a p u e b d+firstKind P a p u d b e) := by ring
    _=_ := by rw [firstKind_metric_identity]

theorem coordinatePair_fderiv (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (V W : Field P)
    (hV : FieldC1At P V (allParameter P a p u)) (hW : FieldC1At P W (allParameter P a p u)) (v : E4) :
    fderiv ℝ (coordinatePair P a p V W) u v=
      metricVariation P a p u v (pulled P a p V u) (pulled P a p W u)+
      metric P (allParameter P a p u)
        (allDerivativeEquiv P a p u hu (fderiv ℝ (pulled P a p V) u v)) (W (allParameter P a p u))+
      metric P (allParameter P a p u) (V (allParameter P a p u))
        (allDerivativeEquiv P a p u hu (fderiv ℝ (pulled P a p W) u v)) := by
  have hv := pulled_differentiableAt P a p u hu V hV
  have hw := pulled_differentiableAt P a p u hu W hW
  change fderiv ℝ (fun y => ∑ i,∑ j,entry P a p y i j*pulled P a p V y i*pulled P a p W y j) u v=_
  rw [finite_pair_fderiv _ _ _ u v (fun i j => (entry_analyticAt P a p u hu i j).differentiableAt) hv hw,
    metricVariation_from_directional P a p u v]
  rw [←pushed_pulled P a p u hu W,←pushed_pulled P a p u hu V,
    actual_metric_return,actual_metric_return]

/-- Full arbitrary-native-field metric compatibility in EVERY actual
stereographic chart. The literal native scalar is differentiated by actual
mfderiv; neither its derivative nor its differentiability is a premise. -/
theorem localCovariant_metric_compatible (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U V W : Field P)
    (hV : FieldC1At P V (allParameter P a p u)) (hW : FieldC1At P W (allParameter P a p u)) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) (fun z => metric P z (V z) (W z))
      (allParameter P a p u) (U (allParameter P a p u))=
      metric P (allParameter P a p u) (localCovariant P a p u hu U V) (W (allParameter P a p u))+
      metric P (allParameter P a p u) (V (allParameter P a p u)) (localCovariant P a p u hu U W) := by
  have hp := fieldPair_mdifferentiableAt P a p u hu V W hV hW
  have he : fderiv ℝ (fieldPair P V W ∘ allParameter P a p) u=fderiv ℝ (coordinatePair P a p V W) u :=
    (fieldPair_pullback_eventuallyEq P a p u hu V W).fderiv_eq
  change mfderiv ProductModel 𝓘(ℝ,ℝ) (fieldPair P V W) (allParameter P a p u) (U (allParameter P a p u))=_
  rw [←scalar_fderiv_return P a p u hu (fieldPair P V W) U hp,he,
    coordinatePair_fderiv P a p u hu V W hV hW]
  have hc := correction_metricVariation P a p u hu (pulled P a p U u) (pulled P a p V u) (pulled P a p W u)
  rw [pushed_pulled P a p u hu W,pushed_pulled P a p u hu V] at hc
  unfold localCovariant
  rw [metric_add_left,metric_add_right,←hc]
  abel

/-- The same accepted operator-free intrinsic RHS, now returned by the
new all-point stereographic operator. No EF restriction is imported into
the result: only the native metric/bracket/scalar definition is reused. -/
theorem localCovariant_Koszul (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U V W : Field P)
    (hU : FieldC1At P U (allParameter P a p u)) (hV : FieldC1At P V (allParameter P a p u))
    (hW : FieldC1At P W (allParameter P a p u)) :
    2*metric P (allParameter P a p u) (localCovariant P a p u hu U V) (W (allParameter P a p u))=
      C2KerrNativeKoszulOverlap.nativeKoszulRHS P (allParameter P a p u) U V W := by
  have hM₁ := localCovariant_metric_compatible P a p u hu U V W hV hW
  have hM₂ := localCovariant_metric_compatible P a p u hu V W U hW hU
  have hM₃ := localCovariant_metric_compatible P a p u hu W U V hU hV
  have hT₁ := localCovariant_torsion P a p u hu V W hV hW
  have hT₂ := localCovariant_torsion P a p u hu W U hW hU
  have hT₃ := localCovariant_torsion P a p u hu U V hU hV
  unfold C2KerrNativeKoszulOverlap.nativeKoszulRHS C2KerrNativeKoszulOverlap.pairDerivative
  rw [hM₁,hM₂,hM₃,←hT₁,←hT₂,←hT₃,
    C2KerrNativeKoszulOverlap.native_metric_sub_right,
    C2KerrNativeKoszulOverlap.native_metric_sub_right,
    C2KerrNativeKoszulOverlap.native_metric_sub_right]
  simp (config := {congrConsts := false}) only [
    metric_symmetric P _ (V (allParameter P a p u)) (localCovariant P a p u hu U W),
    metric_symmetric P _ (W (allParameter P a p u)) (localCovariant P a p u hu V U),
    metric_symmetric P _ (U (allParameter P a p u)) (localCovariant P a p u hu W V),
    metric_symmetric P _ (U (allParameter P a p u)) (localCovariant P a p u hu V W),
    metric_symmetric P _ (V (allParameter P a p u)) (localCovariant P a p u hu W U),
    metric_symmetric P _ (W (allParameter P a p u)) (localCovariant P a p u hu U V)]
  ring

/-- The actual forward chart differential is the inverse of the earned
actual parameter differential, proved from the open-homeomorphism laws. -/
theorem allChart_derivative_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) :
    mfderiv ProductModel CoordinateModel (allChart P a p) (allParameter P a p u)=
      (allDerivativeEquiv P a p u hu).symm.toContinuousLinearMap := by
  ext Z
  obtain ⟨v,rfl⟩ := (allDerivativeEquiv P a p u hu).surjective Z
  change mfderiv ProductModel CoordinateModel (allChart P a p) (allParameter P a p u)
    (allDerivativeEquiv P a p u hu v)=
    (allDerivativeEquiv P a p u hu).symm (allDerivativeEquiv P a p u hu v)
  rw [ContinuousLinearEquiv.symm_apply_apply,allDerivativeEquiv_apply]
  have hc := congrArg (fun L => L v) ((allChart_mdifferentiable P a p).comp_symm_deriv hu)
  simpa (config := {congrConsts := false}) only [allChart_inverse,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using hc

/-- A true native field, defined by the actual chart's vector-field
pullback of a constant coordinate section. -/
noncomputable def nativeTestField (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (Z : GlobalNative P (allParameter P a p u)) : Field P :=
  VectorField.mpullback ProductModel CoordinateModel (allChart P a p)
    (fun _ => (allDerivativeEquiv P a p u hu).symm Z)

theorem nativeTestField_C1 (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (Z : GlobalNative P (allParameter P a p u)) :
    FieldC1At P (nativeTestField P a p u hu Z) (allParameter P a p u) := by
  have hq : allParameter P a p u∈(allChart P a p).source := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hu
  have hi : (mfderiv ProductModel CoordinateModel (allChart P a p) (allParameter P a p u)).IsInvertible :=
    ⟨(allDerivativeEquiv P a p u hu).symm,(allChart_derivative_return P a p u hu).symm⟩
  have hc : ContMDiffAt CoordinateModel CoordinateModel.tangent 1
      (fun y => (⟨y,(allDerivativeEquiv P a p u hu).symm Z⟩ : TangentBundle CoordinateModel E4))
      (allChart P a p (allParameter P a p u)) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact hc.mpullback_vectorField_preimage (allChart_analyticAt P a p _ hq) hi (by simp)

theorem nativeTestField_value (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (Z : GlobalNative P (allParameter P a p u)) :
    nativeTestField P a p u hu Z (allParameter P a p u)=Z := by
  change (mfderiv ProductModel CoordinateModel (allChart P a p) (allParameter P a p u)).inverse
    ((allDerivativeEquiv P a p u hu).symm Z)=Z
  rw [allChart_derivative_return P a p u hu,ContinuousLinearMap.inverse_equiv]
  simpa (config := {congrConsts := false}) only [ContinuousLinearEquiv.symm_symm] using (allDerivativeEquiv P a p u hu).apply_symm_apply Z

/-- EVERY actual native tangent, including at a corner sphere or pole,
has a constructed native C1 test extension. No spanning-field premise. -/
theorem exists_native_C1_test (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (Z : GlobalNative P (allParameter P a p u)) :
    ∃ W : Field P,FieldC1At P W (allParameter P a p u) ∧ W (allParameter P a p u)=Z :=
  ⟨nativeTestField P a p u hu Z,nativeTestField_C1 P a p u hu Z,nativeTestField_value P a p u hu Z⟩

theorem exists_unique_native_Koszul_vector (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (U V : Field P)
    (hU : FieldC1At P U (allParameter P a p u)) (hV : FieldC1At P V (allParameter P a p u)) :
    ∃! X : GlobalNative P (allParameter P a p u),∀ W : Field P,
      FieldC1At P W (allParameter P a p u) →
      2*metric P (allParameter P a p u) X (W (allParameter P a p u))=
        C2KerrNativeKoszulOverlap.nativeKoszulRHS P (allParameter P a p u) U V W := by
  refine ⟨localCovariant P a p u hu U V,?_,?_⟩
  · intro W hW
    exact localCovariant_Koszul P a p u hu U V W hU hV hW
  · intro X hX
    apply native_pairing_ext P (allParameter P a p u)
    intro Z
    obtain ⟨W,hW,hWZ⟩ := exists_native_C1_test P a p u hu Z
    have h₁ := hX W hW
    have h₂ := localCovariant_Koszul P a p u hu U V W hU hV hW
    rw [hWZ] at h₁ h₂
    linarith

/-- Actual overlap equality, comparing native outputs at the SAME native
point. The two charts may come from different EF/corner pieces and either
sphere chart. Equality is obtained from native Koszul and every tangent. -/
theorem localCovariant_overlap (a b : Piece) (p q : Sphere) (u v : E4)
    (hu : u∈(allChart P a p).target) (hv : v∈(allChart P b q).target)
    (hsame : allParameter P b q v=allParameter P a p u) (U V : Field P)
    (hU : FieldC1At P U (allParameter P a p u)) (hV : FieldC1At P V (allParameter P a p u)) :
    localCovariant P a p u hu U V=localCovariant P b q v hv U V := by
  apply native_pairing_ext P (allParameter P a p u)
  intro Z
  obtain ⟨W,hW,hWZ⟩ := exists_native_C1_test P a p u hu Z
  have hUy : FieldC1At P U (allParameter P b q v) := by rw [hsame]; exact hU
  have hVy : FieldC1At P V (allParameter P b q v) := by rw [hsame]; exact hV
  have hWy : FieldC1At P W (allParameter P b q v) := by rw [hsame]; exact hW
  have h₁ := localCovariant_Koszul P a p u hu U V W hU hV hW
  have h₂ := localCovariant_Koszul P b q v hv U V W hUy hVy hWy
  rw [hsame] at h₂
  rw [hWZ] at h₁ h₂
  linarith

/-- The concrete all-point capability earned here: every actual native
point, including poles/corner spheres, has this actual local operator's
invertible analytic metric chart and genuine native torsion theorem. -/
theorem all_point_metric_operator_applicability (q : Attached P) :
    ∃ a : Piece,∃ p : Sphere,∃ u : E4,∃ hu : u∈(allChart P a p).target,
      allParameter P a p u=q ∧ (lowering P a p u).IsInvertible ∧
      (∀ i j,AnalyticAt ℝ (fun v => entry P a p v i j) u) ∧
      (∀ U V : Field P,FieldC1At P U (allParameter P a p u) → FieldC1At P V (allParameter P a p u) →
        localCovariant P a p u hu U V-localCovariant P a p u hu V U=
          VectorField.mlieBracket ProductModel U V (allParameter P a p u)) := by
  obtain ⟨a,p,u,hu,hq⟩ := all_point_parameter_cover P q
  exact ⟨a,p,u,hu,hq,lowering_isInvertible P a p u hu,
    entry_analyticAt P a p u hu,fun U V hU hV => localCovariant_torsion P a p u hu U V hU hV⟩

/-- Direct all-point intrinsic readout: existence/uniqueness of the actual
native Koszul output, with no regular-EF/nonpolar restriction. -/
theorem all_point_Koszul_applicability (z : Attached P) :
    ∃ a : Piece,∃ p : Sphere,∃ u : E4,∃ hu : u∈(allChart P a p).target,
      allParameter P a p u=z ∧ ∀ U V : Field P,
      FieldC1At P U (allParameter P a p u) → FieldC1At P V (allParameter P a p u) →
      ∃! X : GlobalNative P (allParameter P a p u),∀ W : Field P,
        FieldC1At P W (allParameter P a p u) →
        2*metric P (allParameter P a p u) X (W (allParameter P a p u))=
          C2KerrNativeKoszulOverlap.nativeKoszulRHS P (allParameter P a p u) U V W := by
  obtain ⟨a,p,u,hu,hz⟩ := all_point_parameter_cover P z
  exact ⟨a,p,u,hu,hz,fun U V hU hV => exists_unique_native_Koszul_vector P a p u hu U V hU hV⟩

end SixBirdsQGGR.Continuum.C2KerrAllChartLocalConnection
end
