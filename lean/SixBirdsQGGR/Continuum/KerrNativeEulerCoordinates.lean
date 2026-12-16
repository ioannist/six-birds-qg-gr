import SixBirdsQGGR.Continuum.KerrRingCurvature
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! P5174 SOURCE ONLY, original V2.C2.FAMILY. Actual native Euler
coordinates and their full4D attached metric pullback. No compiler,
checker, generator or review was run by this construction lane.
No coordinate/differential/isometry endpoint is an assumed record field.
Root owns qualification of this source and of the P5167 parent import. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology IsManifold
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace BigOperators
namespace SixBirdsQGGR.Continuum.C2KerrNativeEulerCoordinates
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric

abbrev Coord := C2KerrRingCurvature.Coord
abbrev CoordinateModel := 𝓘(ℝ,Coord)
abbrev NativeModel := C2GlobalSphere.ProductModel
abbrev NativeModelSpace := E2 × E2

/-! Actual trigonometric analyticity strengthens the accepted smooth
Euler map to order omega. The accepted ambient derivative is reused. -/
theorem eulerAmbient_analytic : ContDiff ℝ ω eulerAmbient := by
  unfold eulerAmbient vec3
  apply C2GlobalSphere.toE3.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (angleProj 0).contDiff.sin.mul (angleProj 1).contDiff.cos
  · exact (angleProj 0).contDiff.sin.mul (angleProj 1).contDiff.sin
  · exact (angleProj 0).contDiff.cos
theorem eulerMap_analytic : ContMDiff 𝓘(ℝ,E2) (𝓡 2) ω eulerMap :=
  eulerAmbient_analytic.contMDiff.codRestrict_sphere
    (fun x => by rw [mem_sphere_zero_iff_norm]; exact eulerAmbient_norm x)
theorem EulerPoint_analytic : ContMDiff CoordinateModel NativeModel ω EulerPoint := by
  have h := radialCoordinates.contMDiff.prodMk (eulerMap_analytic.comp angularCoordinates.contMDiff)
  simpa (config := {congrConsts := false}) only [radialCoordinates_apply,angularCoordinates_apply,EulerPoint] using h

/-- The accepted actual ambient Euler derivative is returned through the
genuine native inclusion mfderiv, against EVERY actual coordinate vector. -/
theorem EulerPoint_actual_tangent (x u : Coord) :
    actualProductTangentEquiv (EulerPoint x)
      (mfderiv CoordinateModel NativeModel EulerPoint x u)=EulerTangent x u := by
  have hE : MDifferentiableAt CoordinateModel NativeModel EulerPoint x :=
    EulerPoint_analytic.contMDiffAt.mdifferentiableAt (by simp)
  have he : nativeEmbed ∘ EulerPoint=oldAmbientMap := by
    funext y
    exact oldToProduct_actual_ambient y
  apply fiberEmbed_injective (EulerPoint x)
  calc
    _=mfderiv NativeModel 𝓘(ℝ,Ambient) nativeEmbed (EulerPoint x)
        (mfderiv CoordinateModel NativeModel EulerPoint x u) :=
      (nativeEmbed_actual_derivative _ _).symm
    _=mfderiv CoordinateModel 𝓘(ℝ,Ambient) (nativeEmbed ∘ EulerPoint) x u :=
      (mfderiv_comp_apply x (nativeEmbed_hasMFDerivAt _).mdifferentiableAt hE u).symm
    _=mfderiv CoordinateModel 𝓘(ℝ,Ambient) oldAmbientMap x u := by rw [he]
    _=fderiv ℝ oldAmbientMap x u := by rw [mfderiv_eq_fderiv]; rfl
    _=_ := oldTangent_actual_ambient x u
theorem EulerPoint_native_derivative (x u : Coord) :
    mfderiv CoordinateModel NativeModel EulerPoint x u=
      (actualProductTangentEquiv (EulerPoint x)).symm (EulerTangent x u) := by
  apply (actualProductTangentEquiv (EulerPoint x)).injective
  rw [LinearEquiv.apply_symm_apply]
  exact EulerPoint_actual_tangent x u

/-- No longitude restriction occurs in the actual angular differential.
Only the precise nonpolar condition sin(theta)!=0 is needed. -/
theorem eulerTangent_injective_nonpolar (z : E2) (hz : Real.sin (z 0)≠0) :
    Injective (eulerTangentMap z) := by
  intro u v huv
  have h0 : eulerTangentMap z (u-v)=0 := by rw [map_sub,huv,sub_self]
  have hm := intrinsic_Euler_return z (u-v) (u-v)
  rw [h0] at hm
  simp (config := {congrConsts := false}) only [C2GlobalSphere.round,Submodule.coe_zero,inner_zero_left] at hm
  have hu0 : (u-v) 0=0 := by nlinarith [sq_nonneg (Real.sin (z 0)*(u-v) 1)]
  have hs : (Real.sin (z 0))^2*((u-v) 1)^2=0 := by nlinarith
  have hu1 : (u-v) 1=0 := by
    have hsq := (mul_eq_zero.mp hs).resolve_left (pow_ne_zero 2 hz)
    nlinarith
  ext i
  fin_cases i
  · exact sub_eq_zero.mp hu0
  · exact sub_eq_zero.mp hu1
theorem EulerTangent_injective (x : Coord) (hx : Real.sin (x 2)≠0) :
    Injective (EulerTangent x) := by
  intro u v h
  have hr := congrArg (fun w : Fiber (EulerPoint x) => w.1) h
  have ha := congrArg (fun w : Fiber (EulerPoint x) => w.2) h
  have he := eulerTangent_injective_nonpolar (angles (x 2) (x 3)) hx ha
  have h0 := congrArg (fun w : E2 => w 0) hr
  have h1 := congrArg (fun w : E2 => w 1) hr
  have h2 := congrArg (fun w : E2 => w 0) he
  have h3 := congrArg (fun w : E2 => w 1) he
  ext i
  fin_cases i <;> assumption
theorem EulerPoint_derivative_injective (x : Coord) (hx : Real.sin (x 2)≠0) :
    Injective (mfderiv CoordinateModel NativeModel EulerPoint x) := by
  intro u v h
  apply EulerTangent_injective x hx
  simpa (config := {congrConsts := false}) only [EulerPoint_actual_tangent] using congrArg (actualProductTangentEquiv (EulerPoint x)) h
theorem coordinate_native_dimensions (x : Coord) :
    Module.finrank ℝ Coord=Module.finrank ℝ (TangentSpace NativeModel (EulerPoint x)) := by
  rw [actual_product_dimension]
  simp (config := {congrConsts := false}) [Coord,C2KerrRingCurvature.Coord]
theorem EulerPoint_derivative_bijective (x : Coord) (hx : Real.sin (x 2)≠0) :
    Bijective (mfderiv CoordinateModel NativeModel EulerPoint x) := by
  letI : FiniteDimensional ℝ (TangentSpace CoordinateModel x) := by
    change FiniteDimensional ℝ Coord
    infer_instance
  letI : FiniteDimensional ℝ (TangentSpace NativeModel (EulerPoint x)) := by
    change FiniteDimensional ℝ NativeModelSpace
    infer_instance
  have hi := EulerPoint_derivative_injective x hx
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (coordinate_native_dimensions x)).mp hi⟩
def EulerDerivativeEquiv (x : Coord) (hx : Real.sin (x 2)≠0) :
    Coord ≃L[ℝ] TangentSpace NativeModel (EulerPoint x) := by
  letI : FiniteDimensional ℝ (TangentSpace CoordinateModel x) := by
    change FiniteDimensional ℝ Coord
    infer_instance
  letI : FiniteDimensional ℝ (TangentSpace NativeModel (EulerPoint x)) := by
    change FiniteDimensional ℝ NativeModelSpace
    infer_instance
  exact (LinearEquiv.ofBijective (mfderiv CoordinateModel NativeModel EulerPoint x).toLinearMap
    (EulerPoint_derivative_bijective x hx)).toContinuousLinearEquiv
theorem EulerDerivativeEquiv_return (x : Coord) (hx : Real.sin (x 2)≠0) (u : Coord) :
    EulerDerivativeEquiv x hx u=mfderiv CoordinateModel NativeModel EulerPoint x u := rfl

/-- Open windows retain all four coordinates and unrestricted central
longitude. The derivative theorem also applies outside this conventional
theta window wherever sin(theta)!=0. -/
def eulerWindow (phi : ℝ) : Set Coord :=
  {x | 0< x 2 ∧ x 2< Real.pi ∧ phi-Real.pi< x 3 ∧ x 3< phi+Real.pi}
theorem eulerWindow_open (phi : ℝ) : IsOpen (eulerWindow phi) := by
  exact (isOpen_lt continuous_const (continuous_apply 2)).inter
    ((isOpen_lt (continuous_apply 2) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_apply 3)).inter
        (isOpen_lt (continuous_apply 3) continuous_const)))
theorem eulerWindow_nonpolar (phi : ℝ) (x : Coord) (hx : x∈eulerWindow phi) :
    Real.sin (x 2)≠0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2.1)
theorem equator_mem_own_window (t r phi : ℝ) :
    C2KerrRingCurvature.equatorPoint t r phi∈eulerWindow phi := by
  change 0< Real.pi/2 ∧ Real.pi/2< Real.pi ∧ phi-Real.pi< phi ∧ phi< phi+Real.pi
  have hp := Real.pi_pos
  constructor
  · linarith
  · constructor
    · linarith
    · constructor <;> linarith

/-! Mathlib's direct native inverse-function wrapper is a TODO in
LocalDiffeomorph. The genuine Euclidean order-omega IFT is available.
Apply it to the actual chart-written Euler map, then construct the native
local inverse and prove BOTH inverse laws on neighborhoods. -/
def writtenEuler (x : Coord) : Coord → NativeModelSpace :=
  extChartAt NativeModel (EulerPoint x) ∘ EulerPoint
theorem writtenEuler_analyticAt (x : Coord) : ContDiffAt ℝ ω (writtenEuler x) x :=
  (contMDiffAt_extChartAt.comp x EulerPoint_analytic.contMDiffAt).contDiffAt
theorem chart_derivative_bijective (x : Coord) : Bijective
    (mfderiv NativeModel 𝓘(ℝ,NativeModelSpace) (extChartAt NativeModel (EulerPoint x)) (EulerPoint x)) := by
  obtain ⟨e,he⟩ := isInvertible_mfderiv_extChartAt (mem_extChartAt_source (I := NativeModel) (EulerPoint x))
  rw [←he]
  exact e.bijective
theorem writtenEuler_derivative_bijective (x : Coord) (hx : Real.sin (x 2)≠0) :
    Bijective (fderiv ℝ (writtenEuler x) x) := by
  have hc : MDifferentiableAt NativeModel 𝓘(ℝ,NativeModelSpace)
      (extChartAt NativeModel (EulerPoint x)) (EulerPoint x) :=
    (contMDiffAt_extChartAt (n := ω)).mdifferentiableAt (by simp)
  have hE : MDifferentiableAt CoordinateModel NativeModel EulerPoint x :=
    EulerPoint_analytic.contMDiffAt.mdifferentiableAt (by simp)
  have he := mfderiv_comp x hc hE
  rw [mfderiv_eq_fderiv] at he
  change fderiv ℝ (writtenEuler x) x=_ at he
  rw [he]
  exact (chart_derivative_bijective x).comp (EulerPoint_derivative_bijective x hx)
def writtenDerivativeEquiv (x : Coord) (hx : Real.sin (x 2)≠0) : Coord ≃L[ℝ] NativeModelSpace :=
  (LinearEquiv.ofBijective (fderiv ℝ (writtenEuler x) x).toLinearMap
    (writtenEuler_derivative_bijective x hx)).toContinuousLinearEquiv
theorem writtenEuler_hasFDerivAt (x : Coord) (hx : Real.sin (x 2)≠0) :
    HasFDerivAt (writtenEuler x) (writtenDerivativeEquiv x hx : Coord →L[ℝ] NativeModelSpace) x := by
  change HasFDerivAt (writtenEuler x) (fderiv ℝ (writtenEuler x) x) x
  exact ((writtenEuler_analyticAt x).differentiableAt (by simp)).hasFDerivAt
def writtenEulerIFT (x : Coord) (hx : Real.sin (x 2)≠0) : OpenPartialHomeomorph Coord NativeModelSpace :=
  (writtenEuler_analyticAt x).toOpenPartialHomeomorph (writtenEuler x) (writtenEuler_hasFDerivAt x hx) (by simp)
theorem writtenEulerIFT_apply (x : Coord) (hx : Real.sin (x 2)≠0) (y : Coord) :
    writtenEulerIFT x hx y=writtenEuler x y := rfl
theorem writtenEulerIFT_mem_source (x : Coord) (hx : Real.sin (x 2)≠0) : x∈(writtenEulerIFT x hx).source :=
  (writtenEuler_analyticAt x).mem_toOpenPartialHomeomorph_source (writtenEuler_hasFDerivAt x hx) (by simp)
theorem writtenEulerIFT_inverse_analytic (x : Coord) (hx : Real.sin (x 2)≠0) :
    ContDiffAt ℝ ω (writtenEulerIFT x hx).symm (writtenEuler x x) :=
  (writtenEuler_analyticAt x).to_localInverse (writtenEuler_hasFDerivAt x hx) (by simp)
def nativeEulerInverse (x : Coord) (hx : Real.sin (x 2)≠0) : Space → Coord :=
  (writtenEulerIFT x hx).symm ∘ extChartAt NativeModel (EulerPoint x)
theorem nativeEulerInverse_value (x : Coord) (hx : Real.sin (x 2)≠0) :
    nativeEulerInverse x hx (EulerPoint x)=x :=
  (writtenEulerIFT x hx).left_inv (writtenEulerIFT_mem_source x hx)
theorem nativeEulerInverse_analyticAt (x : Coord) (hx : Real.sin (x 2)≠0) :
    ContMDiffAt NativeModel CoordinateModel ω (nativeEulerInverse x hx) (EulerPoint x) :=
  (writtenEulerIFT_inverse_analytic x hx).contMDiffAt.comp (EulerPoint x) contMDiffAt_extChartAt
theorem nativeEulerInverse_left (x : Coord) (hx : Real.sin (x 2)≠0) :
    nativeEulerInverse x hx ∘ EulerPoint=ᶠ[𝓝 x]id := by
  filter_upwards [(writtenEulerIFT x hx).open_source.mem_nhds (writtenEulerIFT_mem_source x hx)] with y hy
  exact (writtenEulerIFT x hx).left_inv hy
theorem nativeEulerInverse_right (x : Coord) (hx : Real.sin (x 2)≠0) :
    EulerPoint ∘ nativeEulerInverse x hx=ᶠ[𝓝 (EulerPoint x)]id := by
  let e := extChartAt NativeModel (EulerPoint x)
  let h := writtenEulerIFT x hx
  have hm : writtenEuler x x∈h.target := h.map_source (writtenEulerIFT_mem_source x hx)
  have hc : ContinuousAt e (EulerPoint x) := (contMDiffAt_extChartAt (n := ω)).continuousAt
  have hi : ContinuousAt (nativeEulerInverse x hx) (EulerPoint x) :=
    (nativeEulerInverse_analyticAt x hx).continuousAt
  have hE : ContinuousAt (EulerPoint ∘ nativeEulerInverse x hx) (EulerPoint x) := by
    have hv := nativeEulerInverse_value x hx
    exact EulerPoint_analytic.continuous.continuousAt.comp hi
  have hn0 : ∀ᶠ z in 𝓝 (EulerPoint x),e z∈h.target := hc.eventually (h.open_target.mem_nhds hm)
  have hn1 : ∀ᶠ z in 𝓝 (EulerPoint x),z∈e.source := extChartAt_source_mem_nhds (EulerPoint x)
  have hn2 : ∀ᶠ z in 𝓝 (EulerPoint x),EulerPoint (nativeEulerInverse x hx z)∈e.source := by
    have hv := nativeEulerInverse_value x hx
    have hbase : EulerPoint (nativeEulerInverse x hx (EulerPoint x))=EulerPoint x := congrArg EulerPoint hv
    apply hE.eventually
    dsimp only [Function.comp_apply]
    rw [hbase]
    exact extChartAt_source_mem_nhds (EulerPoint x)
  filter_upwards [hn0,hn1,hn2] with z hz0 hz1 hz2
  apply e.injOn hz2 hz1
  exact h.right_inv hz0
/-- Actual native local analytic coordinates at each nonpolar point,
constructed by IFT, with no globally injective longitude assertion. -/
theorem EulerPoint_local_analytic_coordinates (x : Coord) (hx : Real.sin (x 2)≠0) :
    ∃ inverse : Space → Coord,
      ContMDiffAt NativeModel CoordinateModel ω inverse (EulerPoint x) ∧
      inverse (EulerPoint x)=x ∧
      inverse ∘ EulerPoint=ᶠ[𝓝 x]id ∧
      EulerPoint ∘ inverse=ᶠ[𝓝 (EulerPoint x)]id :=
  ⟨nativeEulerInverse x hx,nativeEulerInverse_analyticAt x hx,nativeEulerInverse_value x hx,
    nativeEulerInverse_left x hx,nativeEulerInverse_right x hx⟩

variable (P : C2KerrCornerAttachment.Parameters)
abbrev RP := C2KerrPuncturedCollarEmbeddings.regularParameters
def eulerRegularSet : Set Coord := {x | EulerPoint x∈regularSet (RP P)}
theorem eulerRegularSet_open : IsOpen (eulerRegularSet P) :=
  (regularSet_open (RP P)).preimage EulerPoint_analytic.continuous
theorem eulerRegularSet_formula (x : Coord) : x∈eulerRegularSet P ↔
    0<(x 1)^2+P.a^2*(Real.cos (x 2))^2 := Iff.rfl
theorem eulerRegular_of_radius_ne_zero (x : Coord) (hx : x 1≠0) : x∈eulerRegularSet P :=
  regular_of_radius_ne_zero (RP P) (EulerPoint x) hx

/-- The actual old parameter map from the accepted attached atlas. -/
def attachedEuler (c : Chart) : Coord → Attached P := parameter P (.ef c) ∘ EulerPoint
theorem attachedEuler_analyticAt (c : Chart) (x : Coord) (hx : x∈eulerRegularSet P) :
    ContMDiffAt CoordinateModel NativeModel ω (attachedEuler P c) x := by
  have hp : EulerPoint x∈(parameter P (.ef c)).source := by
    rw [parameter_source]
    exact hx
  exact (parameter_analyticAt P (.ef c) (EulerPoint x) hp).comp x EulerPoint_analytic.contMDiffAt
theorem attachedEuler_native_derivative (c : Chart) (x u : Coord) (hx : x∈eulerRegularSet P) :
    mfderiv CoordinateModel NativeModel (attachedEuler P c) x u=
      mfderiv NativeModel NativeModel (parameter P (.ef c)) (EulerPoint x)
        ((actualProductTangentEquiv (EulerPoint x)).symm (EulerTangent x u)) := by
  have hp : EulerPoint x∈(parameter P (.ef c)).source := by rw [parameter_source]; exact hx
  have he := mfderiv_comp_apply x ((parameter_analyticAt P (.ef c) _ hp).mdifferentiableAt (by simp))
    (EulerPoint_analytic.contMDiffAt.mdifferentiableAt (by simp)) u
  change mfderiv CoordinateModel NativeModel (attachedEuler P c) x u=_ at he
  exact he.trans (congrArg
    (fun V : TangentSpace NativeModel (EulerPoint x) =>
      mfderiv NativeModel NativeModel (parameter P (.ef c)) (EulerPoint x) V)
    (EulerPoint_native_derivative x u))
theorem attachedEuler_derivative_bijective (c : Chart) (x : Coord)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) :
    Bijective (mfderiv CoordinateModel NativeModel (attachedEuler P c) x) := by
  have hp : EulerPoint x∈(parameter P (.ef c)).source := by rw [parameter_source]; exact hx
  have he := mfderiv_comp x ((parameter_analyticAt P (.ef c) _ hp).mdifferentiableAt (by simp))
    (EulerPoint_analytic.contMDiffAt.mdifferentiableAt (by simp))
  change mfderiv CoordinateModel NativeModel (attachedEuler P c) x=_ at he
  rw [he]
  exact (parameter_derivative_bijective P (.ef c) (EulerPoint x) hp).comp
    (EulerPoint_derivative_bijective x hθ)

/-- Full genuine native tangent-pair pullback, with no equatorial restriction,
no Delta restriction, and no r>0 substitution for rhoSq>0. -/
theorem attachedEuler_metric_return (c : Chart) (x u v : Coord) (hx : x∈eulerRegularSet P) :
    metric P (attachedEuler P c x)
      (mfderiv CoordinateModel NativeModel (attachedEuler P c) x u)
      (mfderiv CoordinateModel NativeModel (attachedEuler P c) x v)=
        C2KerrRingCurvature.coordinatePairing (chartSign c) P.M P.a x u v := by
  have hu := attachedEuler_native_derivative P c x u hx
  have hv := attachedEuler_native_derivative P c x v hx
  calc
    _=metric P (attachedEuler P c x)
        (mfderiv NativeModel NativeModel (parameter P (.ef c)) (EulerPoint x)
          ((actualProductTangentEquiv (EulerPoint x)).symm (EulerTangent x u)))
        (mfderiv NativeModel NativeModel (parameter P (.ef c)) (EulerPoint x)
          ((actualProductTangentEquiv (EulerPoint x)).symm (EulerTangent x v))) := by
      rw [hu,hv]
    _=signedKerr (chartSign c) P.M P.a (EulerPoint x) (EulerTangent x u) (EulerTangent x v) := by
      change metric P (parameter P (.ef c) (EulerPoint x)) _ _=_
      rw [oldEF_metric_return P c (EulerPoint x) hx]
      simp (config := {congrConsts := false}) only [LinearEquiv.apply_symm_apply]
    _=_ := C2KerrRingCurvature.actual_Euler_metric_return _ _ _ x u v
theorem attachedEuler_fullMetric_return (c : Chart) (x u v : Coord) (hx : x∈eulerRegularSet P) :
    metric P (attachedEuler P c x)
      (mfderiv CoordinateModel NativeModel (attachedEuler P c) x u)
      (mfderiv CoordinateModel NativeModel (attachedEuler P c) x v)=
        ∑ i,∑ j,C2KerrRingCurvature.fullMetric (chartSign c) P.M P.a x i j*u i*v j := by
  rw [C2KerrRingCurvature.fullMetric_pairing]
  exact attachedEuler_metric_return P c x u v hx
def coordinateVector (i : Fin 4) : Coord := fun j => if j=i then 1 else 0
theorem attachedEuler_fullMetric_entry (c : Chart) (x : Coord) (hx : x∈eulerRegularSet P) (i j : Fin 4) :
    metric P (attachedEuler P c x)
      (mfderiv CoordinateModel NativeModel (attachedEuler P c) x (coordinateVector i))
      (mfderiv CoordinateModel NativeModel (attachedEuler P c) x (coordinateVector j))=
        C2KerrRingCurvature.fullMetric (chartSign c) P.M P.a x i j := by
  rw [attachedEuler_fullMetric_return P c x _ _ hx]
  simp (config := {congrConsts := false}) [coordinateVector,mul_ite,ite_mul]

/-- Native local coordinates also return to the actual attached manifold,
by composing the EARNED local inverse with the accepted parameter inverse. -/
def attachedEulerInverse (c : Chart) (x : Coord) (hθ : Real.sin (x 2)≠0) : Attached P → Coord :=
  nativeEulerInverse x hθ ∘ (parameter P (.ef c)).symm
theorem attachedEulerInverse_value (c : Chart) (x : Coord) (hx : x∈eulerRegularSet P)
    (hθ : Real.sin (x 2)≠0) : attachedEulerInverse P c x hθ (attachedEuler P c x)=x := by
  have hp : EulerPoint x∈(parameter P (.ef c)).source := by rw [parameter_source]; exact hx
  change nativeEulerInverse x hθ ((parameter P (.ef c)).symm (parameter P (.ef c) (EulerPoint x)))=x
  rw [(parameter P (.ef c)).left_inv hp]
  exact nativeEulerInverse_value x hθ
theorem attachedEulerInverse_analyticAt (c : Chart) (x : Coord) (hx : x∈eulerRegularSet P)
    (hθ : Real.sin (x 2)≠0) :
    ContMDiffAt NativeModel CoordinateModel ω (attachedEulerInverse P c x hθ) (attachedEuler P c x) := by
  have hp : EulerPoint x∈(parameter P (.ef c)).source := by rw [parameter_source]; exact hx
  have ht := (parameter P (.ef c)).map_source hp
  have hi := parameter_inverse_analyticAt P (.ef c) (parameter P (.ef c) (EulerPoint x)) ht
  apply (nativeEulerInverse_analyticAt x hθ).comp_of_eq hi
  exact (parameter P (.ef c)).left_inv hp
theorem attachedEulerInverse_left (c : Chart) (x : Coord) (hx : x∈eulerRegularSet P)
    (hθ : Real.sin (x 2)≠0) :
    attachedEulerInverse P c x hθ ∘ attachedEuler P c=ᶠ[𝓝 x]id := by
  have hr : ∀ᶠ y in 𝓝 x,y∈eulerRegularSet P := (eulerRegularSet_open P).mem_nhds hx
  filter_upwards [hr,nativeEulerInverse_left x hθ] with y hy he
  have hp : EulerPoint y∈(parameter P (.ef c)).source := by rw [parameter_source]; exact hy
  change nativeEulerInverse x hθ ((parameter P (.ef c)).symm (parameter P (.ef c) (EulerPoint y)))=y
  rw [(parameter P (.ef c)).left_inv hp]
  exact he
theorem attachedEulerInverse_right (c : Chart) (x : Coord) (hx : x∈eulerRegularSet P)
    (hθ : Real.sin (x 2)≠0) :
    attachedEuler P c ∘ attachedEulerInverse P c x hθ=ᶠ[𝓝 (attachedEuler P c x)]id := by
  have hp : EulerPoint x∈(parameter P (.ef c)).source := by rw [parameter_source]; exact hx
  have ht := (parameter P (.ef c)).map_source hp
  have hi := (parameter_inverse_analyticAt P (.ef c) (attachedEuler P c x) ht).continuousAt
  have hf : Tendsto (parameter P (.ef c)).symm (𝓝 (attachedEuler P c x)) (𝓝 (EulerPoint x)) := by
    simpa (config := {congrConsts := false}) only [attachedEuler,Function.comp_apply,(parameter P (.ef c)).left_inv hp] using hi.tendsto
  have hn := hf.eventually (nativeEulerInverse_right x hθ)
  have hn' : ∀ᶠ z in 𝓝 (attachedEuler P c x),z∈(parameter P (.ef c)).target :=
    (parameter P (.ef c)).open_target.mem_nhds ht
  filter_upwards [hn,hn'] with z hz he
  change parameter P (.ef c) (EulerPoint (nativeEulerInverse x hθ ((parameter P (.ef c)).symm z)))=z
  change EulerPoint (nativeEulerInverse x hθ ((parameter P (.ef c)).symm z))=
    (parameter P (.ef c)).symm z at hz
  rw [hz]
  exact (parameter P (.ef c)).right_inv he
theorem attachedEuler_local_analytic_coordinates (c : Chart) (x : Coord) (hx : x∈eulerRegularSet P)
    (hθ : Real.sin (x 2)≠0) :
    ∃ inverse : Attached P → Coord,
      ContMDiffAt NativeModel CoordinateModel ω inverse (attachedEuler P c x) ∧
      inverse (attachedEuler P c x)=x ∧
      inverse ∘ attachedEuler P c=ᶠ[𝓝 x]id ∧
      attachedEuler P c ∘ inverse=ᶠ[𝓝 (attachedEuler P c x)]id :=
  ⟨attachedEulerInverse P c x hθ,attachedEulerInverse_analyticAt P c x hx hθ,
    attachedEulerInverse_value P c x hx hθ,attachedEulerInverse_left P c x hx hθ,
    attachedEulerInverse_right P c x hx hθ⟩

/-- Each conventional longitude window contains a genuine open full4D
injectivity neighborhood, earned from the constructed local inverse. -/
theorem exists_injective_euler_window (c : Chart) (phi : ℝ) (x : Coord)
    (hw : x∈eulerWindow phi) (hx : x∈eulerRegularSet P) :
    ∃ W : Set Coord,IsOpen W ∧ x∈W ∧ W⊆eulerWindow phi ∩ eulerRegularSet P ∧
      Set.InjOn (attachedEuler P c) W := by
  let hθ := eulerWindow_nonpolar phi x hw
  have hn : {y : Coord | attachedEulerInverse P c x hθ (attachedEuler P c y)=y}∈𝓝 x :=
    attachedEulerInverse_left P c x hx hθ
  rcases mem_nhds_iff.mp hn with ⟨U,hU,hUo,hUx⟩
  let W := U ∩ (eulerWindow phi ∩ eulerRegularSet P)
  refine ⟨W,hUo.inter ((eulerWindow_open phi).inter (eulerRegularSet_open P)),
    ⟨hUx,hw,hx⟩,fun y hy => hy.2,?_⟩
  intro y hy z hz he
  have hyl : attachedEulerInverse P c x hθ (attachedEuler P c y)=y := hU hy.1
  have hzl : attachedEulerInverse P c x hθ (attachedEuler P c z)=z := hU hz.1
  exact hyl.symm.trans ((congrArg (attachedEulerInverse P c x hθ) he).trans hzl)

/-- Every real longitude has a genuine full4D local coordinate neighborhood
at every nonzero-radius equator point, including negative radius. -/
theorem equator_native_applicability (c : Chart) (t r phi : ℝ) (hr : r≠0) :
    Bijective (mfderiv CoordinateModel NativeModel (attachedEuler P c)
      (C2KerrRingCurvature.equatorPoint t r phi)) ∧
    ∃ inverse : Attached P → Coord,
      ContMDiffAt NativeModel CoordinateModel ω inverse
        (attachedEuler P c (C2KerrRingCurvature.equatorPoint t r phi)) ∧
      inverse (attachedEuler P c (C2KerrRingCurvature.equatorPoint t r phi))=
        C2KerrRingCurvature.equatorPoint t r phi ∧
      inverse ∘ attachedEuler P c=ᶠ[𝓝 (C2KerrRingCurvature.equatorPoint t r phi)]id ∧
      attachedEuler P c ∘ inverse=ᶠ[𝓝 (attachedEuler P c (C2KerrRingCurvature.equatorPoint t r phi))]id := by
  have hx : C2KerrRingCurvature.equatorPoint t r phi∈eulerRegularSet P :=
    eulerRegular_of_radius_ne_zero P _ hr
  have hθ : Real.sin ((C2KerrRingCurvature.equatorPoint t r phi) 2)≠0 := by
    simp (config := {congrConsts := false}) [C2KerrRingCurvature.equatorPoint]
  exact ⟨attachedEuler_derivative_bijective P c _ hx hθ,
    attachedEuler_local_analytic_coordinates P c _ hx hθ⟩
theorem equator_native_fullMetric (c : Chart) (t r phi : ℝ) (hr : r≠0) (u v : Coord) :
    metric P (attachedEuler P c (C2KerrRingCurvature.equatorPoint t r phi))
      (mfderiv CoordinateModel NativeModel (attachedEuler P c) (C2KerrRingCurvature.equatorPoint t r phi) u)
      (mfderiv CoordinateModel NativeModel (attachedEuler P c) (C2KerrRingCurvature.equatorPoint t r phi) v)=
        ∑ i,∑ j,C2KerrRingCurvature.fullMetric (chartSign c) P.M P.a
          (C2KerrRingCurvature.equatorPoint t r phi) i j*u i*v j :=
  attachedEuler_fullMetric_return P c _ u v (eulerRegular_of_radius_ne_zero P _ hr)
theorem equator_native_metric_return (c : Chart) (t r phi : ℝ) (hr : r≠0) (u v : Coord) :
    metric P (attachedEuler P c (C2KerrRingCurvature.equatorPoint t r phi))
      (mfderiv CoordinateModel NativeModel (attachedEuler P c) (C2KerrRingCurvature.equatorPoint t r phi) u)
      (mfderiv CoordinateModel NativeModel (attachedEuler P c) (C2KerrRingCurvature.equatorPoint t r phi) v)=
        ∑ i,∑ j,C2KerrRingCurvature.equatorMetric (chartSign c) P.M P.a r i j*u i*v j := by
  rw [equator_native_fullMetric P c t r phi hr u v,
    C2KerrRingCurvature.fullMetric_at_equator _ _ _ t r phi hr]

end SixBirdsQGGR.Continuum.C2KerrNativeEulerCoordinates
end

