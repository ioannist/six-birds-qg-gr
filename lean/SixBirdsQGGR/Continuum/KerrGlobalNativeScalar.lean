import SixBirdsQGGR.Continuum.KerrGlobalCurvatureTensor
import SixBirdsQGGR.Continuum.KerrNativeScalarInvariance

/-! P5247 SOURCE ONLY, original V2.C2.FAMILY. Actual all-point native
four-linear lowering and actual native musical contraction. Its all-chart
readout is earned on entire chart targets, and hence on native neighborhoods.
No frame-selection regularity, scalar/gluing/continuity endpoint, or desired
numerical value is assumed. Root owns compiler, axiom and acceptance checks.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Module IsManifold
open scoped BigOperators Topology Manifold ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrGlobalNativeScalar
open C2GlobalSphere C2KerrCornerAttachment C2CarterRegularEF.Patches
open C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric C2KerrNativeEulerCoordinates
open C2KerrRingCurvature C2KerrNativeMusicalChristoffel C2KerrNativeLocalConnection
open C2KerrAllChartLocalConnection C2KerrGlobalConnectionGluing
open C2KerrNativeCurvatureTensoriality C2KerrGlobalCurvatureTensor
open C2KerrNativeScalarInvariance
variable (P : C2KerrCornerAttachment.Parameters)

/-- Slot convention is exactly the accepted local lowering convention:
R_{i j k l}=g(R(e_k,e_l)e_j,e_i). All native vectors are retained. -/
noncomputable def globalLoweredTensor (z : Attached P) :
    MultilinearMap ℝ (fun _ : Fin 4 => GlobalNative P z) ℝ :=
  MultilinearMap.mk'
    (fun v => metric P z (globalTensor P z ![v 2,v 3,v 1]) (v 0))
    (by
      intro v i u w
      fin_cases i
      · change metric P z (globalTensor P z ![v 2,v 3,v 1]) (u+w)=_
        exact metric_add_right P _ _ u w
      · change metric P z (globalTensor P z ![v 2,v 3,u+w]) (v 0)=
          metric P z (globalTensor P z ![v 2,v 3,u]) (v 0)+
          metric P z (globalTensor P z ![v 2,v 3,w]) (v 0)
        have he (q : GlobalNative P z) :
            ![v 2,v 3,q]=Function.update ![v 2,v 3,v 1] 2 q := by
          ext j
          fin_cases j <;> simp (config := {congrConsts := false})
        rw [he,MultilinearMap.map_update_add,metric_add_left,←he,←he]
      · change metric P z (globalTensor P z ![u+w,v 3,v 1]) (v 0)=
          metric P z (globalTensor P z ![u,v 3,v 1]) (v 0)+
          metric P z (globalTensor P z ![w,v 3,v 1]) (v 0)
        have he (q : GlobalNative P z) :
            ![q,v 3,v 1]=Function.update ![v 2,v 3,v 1] 0 q := by
          ext j
          fin_cases j <;> simp (config := {congrConsts := false})
        rw [he,MultilinearMap.map_update_add,metric_add_left,←he,←he]
      · change metric P z (globalTensor P z ![v 2,u+w,v 1]) (v 0)=
          metric P z (globalTensor P z ![v 2,u,v 1]) (v 0)+
          metric P z (globalTensor P z ![v 2,w,v 1]) (v 0)
        have he (q : GlobalNative P z) :
            ![v 2,q,v 1]=Function.update ![v 2,v 3,v 1] 1 q := by
          ext j
          fin_cases j <;> simp (config := {congrConsts := false})
        rw [he,MultilinearMap.map_update_add,metric_add_left,←he,←he])
    (by
      intro v i a u
      fin_cases i
      · change metric P z (globalTensor P z ![v 2,v 3,v 1]) (a • u)=_
        exact metric_smul_right P _ a _ u
      · change metric P z (globalTensor P z ![v 2,v 3,a • u]) (v 0)=
          a • metric P z (globalTensor P z ![v 2,v 3,u]) (v 0)
        have he (q : GlobalNative P z) :
            ![v 2,v 3,q]=Function.update ![v 2,v 3,v 1] 2 q := by
          ext j
          fin_cases j <;> simp (config := {congrConsts := false})
        rw [he,MultilinearMap.map_update_smul,metric_smul_left,←he]
        rfl
      · change metric P z (globalTensor P z ![a • u,v 3,v 1]) (v 0)=
          a • metric P z (globalTensor P z ![u,v 3,v 1]) (v 0)
        have he (q : GlobalNative P z) :
            ![q,v 3,v 1]=Function.update ![v 2,v 3,v 1] 0 q := by
          ext j
          fin_cases j <;> simp (config := {congrConsts := false})
        rw [he,MultilinearMap.map_update_smul,metric_smul_left,←he]
        rfl
      · change metric P z (globalTensor P z ![v 2,a • u,v 1]) (v 0)=
          a • metric P z (globalTensor P z ![v 2,u,v 1]) (v 0)
        have he (q : GlobalNative P z) :
            ![v 2,q,v 1]=Function.update ![v 2,v 3,v 1] 1 q := by
          ext j
          fin_cases j <;> simp (config := {congrConsts := false})
        rw [he,MultilinearMap.map_update_smul,metric_smul_left,←he]
        rfl)

theorem globalLoweredTensor_apply (z : Attached P)
    (v : Fin 4 → GlobalNative P z) :
    globalLoweredTensor P z v=metric P z (globalTensor P z ![v 2,v 3,v 1]) (v 0) := rfl

/-- Actual curvature and actual Lorentz musical inverse define this scalar.
The algebraically selected finite basis need not vary continuously. -/
noncomputable def globalScalar (z : Attached P) : ℝ :=
  contractionInBasis (globalLoweredTensor P z) (nativeSharp P z).toLinearMap
    (canonicalNativeBasis P z)

theorem globalScalar_eq_contractionInBasis (z : Attached P) {ι : Type*}
    [Fintype ι] (b : Basis ι ℝ (GlobalNative P z)) :
    globalScalar P z=contractionInBasis (globalLoweredTensor P z)
      (nativeSharp P z).toLinearMap b :=
  contractionInBasis_eq _ _ _ _

theorem global_contraction_basis_independent (z : Attached P) {ι κ : Type*}
    [Fintype ι] [Fintype κ] (b : Basis ι ℝ (GlobalNative P z))
    (d : Basis κ ℝ (GlobalNative P z)) :
    contractionInBasis (globalLoweredTensor P z) (nativeSharp P z).toLinearMap b=
      contractionInBasis (globalLoweredTensor P z) (nativeSharp P z).toLinearMap d :=
  contractionInBasis_eq _ _ _ _

noncomputable def globalFrameBasis (z : Attached P)
    (F : E4 ≃L[ℝ] GlobalNative P z) : Basis (Fin 4) ℝ (GlobalNative P z) :=
  Basis.ofEquivFun F.symm.toLinearEquiv

theorem globalFrameBasis_apply (z : Attached P)
    (F : E4 ≃L[ℝ] GlobalNative P z) (i : Fin 4) :
    globalFrameBasis P z F i=F (coordinateVector i) := by
  have he : Pi.single i (1:ℝ)=coordinateVector i := by
    ext j
    dsimp only [coordinateVector]
    by_cases hj : j=i <;> simp (config := {congrConsts := false}) [Pi.single_apply,hj]
  change Basis.ofEquivFun F.symm.toLinearEquiv i=_
  rw [Basis.coe_ofEquivFun]
  change F (Pi.single i (1:ℝ))=_
  rw [he]

theorem globalFrameBasis_coord (z : Attached P)
    (F : E4 ≃L[ℝ] GlobalNative P z) (i : Fin 4) (v : GlobalNative P z) :
    (globalFrameBasis P z F).coord i v=F.symm v i := rfl

/-- Full independent four-index contraction in EVERY full native frame.
The four raised legs are literal actual nativeSharp applications to the
frame's dual covectors. No orthogonality or restricted frame is imposed. -/
noncomputable def globalFullContractionInFrame (z : Attached P)
    (F : E4 ≃L[ℝ] GlobalNative P z) : ℝ :=
  ∑ i,∑ j,∑ k,∑ l,
    globalLoweredTensor P z
      ![F (coordinateVector i),F (coordinateVector j),F (coordinateVector k),F (coordinateVector l)]*
    globalLoweredTensor P z
      ![nativeSharp P z ((globalFrameBasis P z F).coord i),
        nativeSharp P z ((globalFrameBasis P z F).coord j),
        nativeSharp P z ((globalFrameBasis P z F).coord k),
        nativeSharp P z ((globalFrameBasis P z F).coord l)]

theorem globalFullContractionInFrame_eq_globalScalar (z : Attached P)
    (F : E4 ≃L[ℝ] GlobalNative P z) :
    globalFullContractionInFrame P z F=globalScalar P z := by
  rw [globalScalar_eq_contractionInBasis P z (globalFrameBasis P z F)]
  dsimp only [contractionInBasis,globalFullContractionInFrame]
  rw [sum_four_indices]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  rw [map_four (globalFrameBasis P z F) i j k l]
  change globalLoweredTensor P z
      ![F (coordinateVector i),F (coordinateVector j),F (coordinateVector k),F (coordinateVector l)]*
      globalLoweredTensor P z
        ![nativeSharp P z ((globalFrameBasis P z F).coord i),
          nativeSharp P z ((globalFrameBasis P z F).coord j),
          nativeSharp P z ((globalFrameBasis P z F).coord k),
          nativeSharp P z ((globalFrameBasis P z F).coord l)]=
    globalLoweredTensor P z
      ![globalFrameBasis P z F i,globalFrameBasis P z F j,
        globalFrameBasis P z F k,globalFrameBasis P z F l]*
      globalLoweredTensor P z (fun n : Fin 4 => nativeSharp P z
        ((globalFrameBasis P z F).coord (![i,j,k,l] n)))
  rw [map_four (fun q : Fin 4 => nativeSharp P z ((globalFrameBasis P z F).coord q)) i j k l]
  simp (config := {congrConsts := false}) only [globalFrameBasis_apply]

theorem global_full_native_frame_independence (z : Attached P)
    (F H : E4 ≃L[ℝ] GlobalNative P z) :
    globalFullContractionInFrame P z F=globalFullContractionInFrame P z H := by
  rw [globalFullContractionInFrame_eq_globalScalar,
    globalFullContractionInFrame_eq_globalScalar]

theorem globalLoweredTensor_EF_identification (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) :
    globalLoweredTensor P (attachedEuler P c x)=nativeLoweredTensor P c x hx hθ := by
  ext v
  rw [globalLoweredTensor_apply,globalTensor_EF_identification P c x hx hθ]
  rfl

theorem globalScalar_EF_identification (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) :
    globalScalar P (attachedEuler P c x)=nativeScalar P c x hx hθ := by
  dsimp only [globalScalar,nativeScalar]
  rw [globalLoweredTensor_EF_identification P c x hx hθ]

theorem globalFullContractionInFrame_EF_identification (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) :
    globalFullContractionInFrame P (attachedEuler P c x) F=
      fullContractionInFrame P c x hx hθ F := by
  rw [globalFullContractionInFrame_eq_globalScalar,fullContractionInFrame_eq_nativeScalar,
    globalScalar_EF_identification P c x hx hθ]

/-- The inherited exact value holds for all REAL nonzero radii, including
negative radii, and both EF signs. No arbitrary-angle blowup is claimed. -/
theorem globalScalar_equatorial_eq (c : Chart) (t r phi : ℝ) (hr : r≠0) :
    globalScalar P (attachedEuler P c (equatorPoint t r phi))=48*P.M^2/r^6 := by
  rw [globalScalar_EF_identification P c _ (equator_regular P t r phi hr)
    (equator_nonpolar t r phi)]
  exact nativeScalar_equatorial_eq P c t r phi hr

theorem every_global_native_frame_equatorial_eq (c : Chart) (t r phi : ℝ) (hr : r≠0)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c (equatorPoint t r phi))) :
    globalFullContractionInFrame P (attachedEuler P c (equatorPoint t r phi)) F=
      48*P.M^2/r^6 := by
  rw [globalFullContractionInFrame_eq_globalScalar,globalScalar_equatorial_eq P c t r phi hr]

/-! All-chart regularity. These coordinate expressions are defined without
a target-membership argument, so they are genuine neighborhood functions.
Their identity with the global scalar is proved separately at EVERY target
point. In particular no continuity is inferred from one center equality. -/

noncomputable def chartLoweredValue (a : Piece) (p : Sphere) (u : E4)
    (v : Fin 4 → E4) : ℝ :=
  ∑ i,∑ j,entry P a p u i j*
    curvatureValue (chartGamma P a p) u (v 2) (v 3) (v 1) i*v 0 j

theorem globalLoweredTensor_chart_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (v : Fin 4 → E4) :
    globalLoweredTensor P (allParameter P a p u)
      (fun k => allDerivativeEquiv P a p u hu (v k))=chartLoweredValue P a p u v := by
  rw [globalLoweredTensor_apply,←chartTensor_eq_globalTensor P a p u hu,chartTensor_apply]
  simp (config := {congrConsts := false}) only [ContinuousLinearEquiv.symm_apply_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  change metric P (allParameter P a p u)
    (allDerivativeEquiv P a p u hu (curvatureValue (chartGamma P a p) u (v 2) (v 3) (v 1)))
    (allDerivativeEquiv P a p u hu (v 0))=chartLoweredValue P a p u v
  dsimp only [chartLoweredValue]
  exact actual_metric_return P a p u hu _ _

/-- The actual native inverse on each full chart dual covector is the
earned coordinate lowering inverse, pushed by the actual derivative. -/
theorem chart_nativeSharp_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (i : Fin 4) :
    nativeSharp P (allParameter P a p u)
      ((globalFrameBasis P (allParameter P a p u) (allDerivativeEquiv P a p u hu)).coord i)=
    allDerivativeEquiv P a p u hu ((lowering P a p u).inverse (coordinateVector i)) := by
  symm
  apply nativeSharp_unique P (allParameter P a p u)
  intro Y
  obtain ⟨w,rfl⟩ := (allDerivativeEquiv P a p u hu).surjective Y
  rw [metric_symmetric,lowering_pairing P a p u hu,
    (lowering_isInvertible P a p u hu).self_apply_inverse,globalFrameBasis_coord,
    ContinuousLinearEquiv.symm_apply_apply]
  simp (config := {congrConsts := false}) [coordinateVector]

/-- This is a finite coordinate readout of the SAME contraction. Each of
the four coordinate indices varies independently. No desired value enters. -/
noncomputable def chartScalar (a : Piece) (p : Sphere) (u : E4) : ℝ :=
  ∑ q : Fin 4 → Fin 4,
    chartLoweredValue P a p u (fun k => coordinateVector (q k))*
    chartLoweredValue P a p u (fun k =>
      (lowering P a p u).inverse (coordinateVector (q k)))

/-- Whole-target equality, valid at every pole/corner representation and
every actual native tangent fiber. This pays the global scalar gluing. -/
theorem globalScalar_chart_return (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) :
    globalScalar P (allParameter P a p u)=chartScalar P a p u := by
  rw [globalScalar_eq_contractionInBasis P (allParameter P a p u)
    (globalFrameBasis P (allParameter P a p u) (allDerivativeEquiv P a p u hu))]
  dsimp only [contractionInBasis,chartScalar]
  apply Finset.sum_congr rfl
  intro q hq
  have hleft : (fun k : Fin 4 => globalFrameBasis P (allParameter P a p u)
      (allDerivativeEquiv P a p u hu) (q k))=
      (fun k => allDerivativeEquiv P a p u hu (coordinateVector (q k))) := by
    funext k
    exact globalFrameBasis_apply P _ _ _
  have hright : (fun k : Fin 4 => (nativeSharp P (allParameter P a p u)).toLinearMap
      ((globalFrameBasis P (allParameter P a p u) (allDerivativeEquiv P a p u hu)).coord (q k)))=
      (fun k => allDerivativeEquiv P a p u hu
        ((lowering P a p u).inverse (coordinateVector (q k)))) := by
    funext k
    exact chart_nativeSharp_return P a p u hu (q k)
  rw [hleft,hright,globalLoweredTensor_chart_return,globalLoweredTensor_chart_return]

theorem chartScalar_representation_independent (a b : Piece) (p q : Sphere) (u v : E4)
    (hu : u∈(allChart P a p).target) (hv : v∈(allChart P b q).target)
    (hsame : allParameter P a p u=allParameter P b q v) :
    chartScalar P a p u=chartScalar P b q v := by
  rw [←globalScalar_chart_return P a p u hu,←globalScalar_chart_return P b q v hv,hsame]

/-- Ordinary calculus for arbitrary smoothly varying actual vector
arguments; differentiating G loses no finite order since G is analytic. -/
theorem chartCurvatureValue_contDiffAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (A B C : E4 → E4)
    (hA : ContDiffAt ℝ ω A u) (hB : ContDiffAt ℝ ω B u) (hC : ContDiffAt ℝ ω C u) :
    ContDiffAt ℝ ω (fun v =>
      curvatureValue (chartGamma P a p) v (A v) (B v) (C v)) u := by
  have hG := chartGamma_contDiffAt P a p u hu
  have hD := hG.fderiv_right (m := ω) (by simp)
  have h₁ := ((hD.clm_apply hA).clm_apply hB).clm_apply hC
  have h₂ := ((hD.clm_apply hB).clm_apply hA).clm_apply hC
  have h₃ := (hG.clm_apply hA).clm_apply ((hG.clm_apply hB).clm_apply hC)
  have h₄ := (hG.clm_apply hB).clm_apply ((hG.clm_apply hA).clm_apply hC)
  exact ((h₁.sub h₂).add h₃).sub h₄

theorem chartLoweredValue_contDiffAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) (A : Fin 4 → E4 → E4)
    (hA : ∀ k,ContDiffAt ℝ ω (A k) u) :
    ContDiffAt ℝ ω (fun v => chartLoweredValue P a p v (fun k => A k v)) u := by
  have hR := chartCurvatureValue_contDiffAt P a p u hu (A 2) (A 3) (A 1)
    (hA 2) (hA 3) (hA 1)
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  exact (((entry_analyticAt P a p u hu i j).contDiffAt.mul
    (contDiffAt_pi.mp hR i)).mul (contDiffAt_pi.mp (hA 0) j))

theorem chartScalar_contDiffAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) : ContDiffAt ℝ ω (chartScalar P a p) u := by
  apply ContDiffAt.sum
  intro q hq
  apply ContDiffAt.mul
  · exact chartLoweredValue_contDiffAt P a p u hu
      (fun k _ => coordinateVector (q k)) (fun _ => contDiffAt_const)
  · exact chartLoweredValue_contDiffAt P a p u hu
      (fun k v => (lowering P a p v).inverse (coordinateVector (q k)))
      (fun _ => (inverse_lowering_contDiffAt P a p u hu).clm_apply contDiffAt_const)

/-- Actual native neighborhood equality: the SAME global scalar is the
smooth all-chart readout throughout a neighborhood, before regularity is
transported. The choice of canonicalNativeBasis never gets differentiated. -/
theorem globalScalar_chart_eventuallyEq (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) :
    globalScalar P=ᶠ[𝓝 (allParameter P a p u)] chartScalar P a p ∘ allChart P a p := by
  have hq : allParameter P a p u∈(allChart P a p).source := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using
      (allChart P a p).map_target hu
  filter_upwards [(allChart P a p).open_source.mem_nhds hq] with z hz
  have hz' : allParameter P a p (allChart P a p z)=z := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using
      (allChart P a p).left_inv hz
  calc
    _=globalScalar P (allParameter P a p (allChart P a p z)) :=
      congrArg (globalScalar P) hz'.symm
    _=_ := globalScalar_chart_return P a p _ ((allChart P a p).map_source hz)

theorem globalScalar_contMDiffAt_parameter (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(allChart P a p).target) :
    ContMDiffAt ProductModel 𝓘(ℝ,ℝ) ω (globalScalar P) (allParameter P a p u) := by
  have hq : allParameter P a p u∈(allChart P a p).source := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using
      (allChart P a p).map_target hu
  have hcu : allChart P a p (allParameter P a p u)=u := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using
      (allChart P a p).right_inv hu
  have hc : ContMDiffAt CoordinateModel 𝓘(ℝ,ℝ) ω (chartScalar P a p)
      (allChart P a p (allParameter P a p u)) := by
    rw [hcu]
    exact (chartScalar_contDiffAt P a p u hu).contMDiffAt
  exact (hc.comp _ (allChart_analyticAt P a p _ hq)).congr_of_eventuallyEq
    (globalScalar_chart_eventuallyEq P a p u hu)

/-- EVERY point of the actual manifold, including both corner families
and every sphere pole. Ring exclusion is exactly the existing carrier. -/
theorem globalScalar_contMDiffAt (z : Attached P) :
    ContMDiffAt ProductModel 𝓘(ℝ,ℝ) ω (globalScalar P) z := by
  obtain ⟨a,p,u,hu,hz⟩ := all_point_parameter_cover P z
  rw [←hz]
  exact globalScalar_contMDiffAt_parameter P a p u hu

theorem globalScalar_continuous : Continuous (globalScalar P) := by
  exact continuous_iff_continuousAt.mpr (fun z => (globalScalar_contMDiffAt P z).continuousAt)

end SixBirdsQGGR.Continuum.C2KerrGlobalNativeScalar
end
