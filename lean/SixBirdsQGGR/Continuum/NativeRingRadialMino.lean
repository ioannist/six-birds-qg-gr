import SixBirdsQGGR.Continuum.NativeRadialAcceleration
import SixBirdsQGGR.Continuum.NativeRingEndpointConstants
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Monotone

/-! P5405 / ORIGINAL V2.C2.FAMILY. SOURCE ONLY, UNCOMPILED, UNCREDITED.
Pending P5396/P5391/P5393 owner imports. Actual native weighted radial
acceleration at every sufficiently small nonpolar point, including dr=0;
actual ring-tail positive/decreasing radius and finite actual Mino integral.
No supplied native acceleration/separation/nonstuck/finite-Mino certificate.
Root alone owns compilation and exported-axiom qualification.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped Classical Topology Manifold ContDiff BigOperators

namespace SixBirdsQGGR.Continuum.C2NativeRingRadialMino
open C2GlobalSphere C2KerrVaidya C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrNativeEulerCoordinates C2KerrAllChartLocalConnection C2KerrGlobalCurvatureTensor
open C2KerrAttachedHausdorff (attachedRadius)
open C2NativeNoetherConstants (nativeVelocity)
open C2GlobalNativeRadialBounds (globalSigma latitude radiusDifferential)
open C2GlobalCarterQuadraticIntegral (nativeQReadout)
open C2NativeRadialAcceleration (radialHalfDerivative)
open C2KerrSeparatedPotentials (radialPotential)
open C2NativeEulerGeodesicFirstIntegrals (LocalEulerFirstIntegrals eulerReadout localTime)

variable (P : C2KerrCornerAttachment.Parameters)

def radialReadout (δ : ℝ → Attached P) (t : ℝ) : ℝ := attachedRadius P (δ t)
def radialVelocity (δ : ℝ → Attached P) (t : ℝ) : ℝ :=
  radiusDifferential P (δ t) (nativeVelocity P δ t)
def weightedRadialVelocity (δ : ℝ → Attached P) (t : ℝ) : ℝ :=
  globalSigma P (δ t)*radialVelocity P δ t
def minCornerRadius : ℝ := min (rootRadius P false) (rootRadius P true)
def minoTime (δ : ℝ → Attached P) (b t : ℝ) : ℝ :=
  ∫ u in b..t, (globalSigma P (δ u))⁻¹

private theorem minCornerRadius_pos : 0< minCornerRadius P := by
  exact lt_min (C2KerrOuterBifurcation.radii_positive P).2
    (C2KerrInnerBifurcation.radii_positive P).2

private theorem radius_derivative (δ : ℝ → Attached P) (t : ℝ)
    (hδ : MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel δ t) :
    HasDerivAt (radialReadout P δ) (radialVelocity P δ t) t := by
  have hr : MDifferentiableAt ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) (δ t) :=
    (C2KerrAttachedRadius.attachedRadius_analytic P).contMDiffAt.mdifferentiableAt (by norm_num)
  have hd := (hr.hasMFDerivAt.comp t hδ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  dsimp only [radialReadout,radialVelocity,radiusDifferential,nativeVelocity] at hd ⊢
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply] using hd

private theorem sphere_Euler (p : Sphere) (hz : -1<(p:E3) 2 ∧ (p:E3) 2<1) :
    ∃ θ φ : ℝ, Real.sin θ≠0 ∧ eulerMap (angles θ φ)=p := by
  let θ := Real.arccos ((p:E3) 2)
  let z : ℂ := ((p:E3) 0 : ℂ)+((p:E3) 1 : ℂ)*Complex.I
  let φ := Complex.arg z
  have hsin : 0<Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
    (Real.arccos_pos.mpr hz.2) (Real.arccos_lt_pi.mpr hz.1)
  have hcos : Real.cos θ=(p:E3) 2 := Real.cos_arccos hz.1.le hz.2.le
  have hu := pole_inner p
  rw [C2KerrHorizonTransition.inner_coordinates] at hu
  have hnorm2 : ‖z‖^2=((p:E3) 0)^2+((p:E3) 1)^2 := by
    rw [←Complex.normSq_eq_norm_sq]
    exact Complex.normSq_add_mul_I _ _
  have hnorm : ‖z‖=Real.sin θ := by
    have ht := Real.sin_sq_add_cos_sq θ
    rw [hcos] at ht
    nlinarith [norm_nonneg z]
  have hX : Real.sin θ*Real.cos φ=(p:E3) 0 := by
    have h := Complex.norm_mul_cos_arg z
    rw [hnorm] at h
    dsimp only [z,φ] at h
    simpa (config := {congrConsts := false}) using h
  have hY : Real.sin θ*Real.sin φ=(p:E3) 1 := by
    have h := Complex.norm_mul_sin_arg z
    rw [hnorm] at h
    dsimp only [z,φ] at h
    simpa (config := {congrConsts := false}) using h
  refine ⟨θ,φ,ne_of_gt hsin,?_⟩
  apply Subtype.ext
  ext i
  fin_cases i
  · dsimp only [eulerMap,eulerAmbient,angles,vec3]
    simpa (config := {congrConsts := false}) using hX
  · dsimp only [eulerMap,eulerAmbient,angles,vec3]
    simpa (config := {congrConsts := false}) using hY
  · dsimp only [eulerMap,eulerAmbient,angles,vec3]
    simpa (config := {congrConsts := false}) using hcos

private theorem small_nonpolar_Euler (z : Attached P)
    (hr : |attachedRadius P z|< minCornerRadius P) (hz : |latitude P z|<1) :
    ∃ c : Chart, ∃ x : Coord, x∈eulerRegularSet P ∧ Real.sin (x 2)≠0 ∧
      z=attachedEuler P c x := by
  cases z with
  | inr tp =>
    rcases tp with ⟨t,p⟩
    rw [C2KerrAttachedHausdorff.attachedRadius_corner] at hr
    have hroot : 0<rootRadius P t.1 := by
      cases t.1
      · exact (C2KerrOuterBifurcation.radii_positive P).2
      · exact (C2KerrInnerBifurcation.radii_positive P).2
    rw [abs_of_pos hroot] at hr
    have hmin : minCornerRadius P≤rootRadius P t.1 := by
      cases t.1
      · exact min_le_left _ _
      · exact min_le_right _ _
    exact False.elim ((not_lt_of_ge hmin) hr)
  | inl q =>
    obtain ⟨c,y,hy⟩ := chartInto_cover (C2KerrPuncturedCollarEmbeddings.regularParameters P) q
    have hp : parameter P (.ef c) y.val=Sum.inl q :=
      (parameter_apply P (.ef c) y).trans (congrArg (old P) hy)
    have hs : y.val∈(parameter P (.ef c)).source := by rw [parameter_source]; exact y.property
    have hlat := (C2GlobalNativeAngularPotential.actual_latitude_analytic_differential P).2.1 (.ef c) y.val hs
    rw [hp] at hlat
    rw [hlat] at hz
    obtain ⟨θ,φ,hθ,hpθ⟩ := sphere_Euler y.val.2 (abs_lt.mp hz)
    let x : Coord := ![y.val.1 0,y.val.1 1,θ,φ]
    have hE : EulerPoint x=y.val := by
      apply Prod.ext
      · ext i
        fin_cases i <;> dsimp only [EulerPoint,x,angles] <;> simp (config := {congrConsts := false})
      · dsimp only [EulerPoint,x]
        simpa (config := {congrConsts := false}) using hpθ
    refine ⟨c,x,?_,?_,?_⟩
    · change EulerPoint x∈regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P)
      rw [hE]
      exact y.property
    · simpa (config := {congrConsts := false}) only [x,Matrix.cons_val_two] using hθ
    · change Sum.inl q=parameter P (.ef c) (EulerPoint x)
      rw [hE,hp]

private theorem radius_Euler (c : Chart) (x : Coord) (hx : x∈eulerRegularSet P) :
    attachedRadius P (attachedEuler P c x)=x 1 := by
  have hs : EulerPoint x∈(parameter P (.ef c)).source := by rwa [parameter_source]
  exact C2KerrAttachedRadius.radius_parameter_return P (.ef c) (EulerPoint x) hs

private theorem sigma_Euler (c : Chart) (x : Coord) (hx : x∈eulerRegularSet P) :
    globalSigma P (attachedEuler P c x)=C2KerrEquatorialDerivativeBridges.Sigma P.a x := by
  have hs : EulerPoint x∈(parameter P (.ef c)).source := by rwa [parameter_source]
  have h := (C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).1 (.ef c) (EulerPoint x) hs
  dsimp only [C2GlobalCarterQuadraticIntegral.localSigma,C2GlobalCarterQuadraticIntegral.localRadius,
    EulerPoint,eulerMap,eulerAmbient,vec3,C2KerrEquatorialDerivativeBridges.Sigma,angles] at h ⊢
  simpa (config := {congrConsts := false}) using h

private theorem Euler_time_vector (x : Coord) :
    EulerTangent x (coordinateVector 0)=(angles 1 0,0) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> dsimp only [EulerTangent,coordinateVector,angles] <;> simp (config := {congrConsts := false})
  · have hz : angles ((coordinateVector 0) 2) ((coordinateVector 0) 3)=0 := by
      ext i
      fin_cases i <;> dsimp only [coordinateVector,angles] <;> simp (config := {congrConsts := false})
    change eulerTangentMap _ (angles ((coordinateVector 0) 2) ((coordinateVector 0) 3))=0
    rw [hz,map_zero]

private theorem metric_Euler (c : Chart) (x v w : Coord) (hx : x∈eulerRegularSet P) :
    metric P (attachedEuler P c x)
      (mfderiv CoordinateModel ProductModel (attachedEuler P c) x v)
      (mfderiv CoordinateModel ProductModel (attachedEuler P c) x w)=
      C2KerrCyclicFirstIntegrals.kerrMetric (chartSign c) P.M P.a x v w := by
  rw [attachedEuler_metric_return P c x v w hx]
  have he : C2KerrCyclicFirstIntegrals.kerrMetric (chartSign c) P.M P.a x v w =
      ∑ i, ∑ j, C2KerrRingCurvature.fullMetric (chartSign c) P.M P.a x i j*v i*w j := by
    dsimp only [C2KerrCyclicFirstIntegrals.kerrMetric]
    simp (config := {congrConsts := false}) only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  exact ((C2KerrRingCurvature.fullMetric_pairing (chartSign c) P.M P.a x v w).symm.trans he.symm)

private theorem Euler_readouts (c : Chart) (x v : Coord) (hx : x∈eulerRegularSet P)
    (hθ : Real.sin (x 2)≠0) :
    let V := mfderiv CoordinateModel ProductModel (attachedEuler P c) x v
    C2GlobalNativeRadialBounds.nativeMass P (attachedEuler P c x) V=
      C2KerrCarterQuadraticIntegral.massSquared (chartSign c) P.M P.a x v ∧
    C2GlobalCarterQuadraticIntegral.nativeEnergy P (attachedEuler P c x) V=
      C2KerrCyclicFirstIntegrals.energy (chartSign c) P.M P.a x v ∧
    C2GlobalCarterQuadraticIntegral.nativePhi P (attachedEuler P c x) V=
      C2KerrCyclicFirstIntegrals.angularMomentum (chartSign c) P.M P.a x v ∧
    C2GlobalCarterQuadraticIntegral.globalQ P (attachedEuler P c x) V V=
      C2KerrCarterQuadraticIntegral.carterQ (chartSign c) P.M P.a x v := by
  dsimp only
  have ht : C2KerrAttachedTimeFlow.generator P (attachedEuler P c x)=
      mfderiv CoordinateModel ProductModel (attachedEuler P c) x (coordinateVector 0) := by
    change C2KerrAttachedTimeFlow.generator P (parameter P (.ef c) (EulerPoint x))=_
    rw [C2KerrAttachedTimeFlow.generator_oldEF P c (EulerPoint x) hx,
      attachedEuler_native_derivative P c x (coordinateVector 0) hx,Euler_time_vector]
  have ha := (C2KerrAttachedAxialRotation.rotation_generator_return P).2.1 c x hx
  refine ⟨?_,?_,?_,((C2GlobalCarterQuadraticIntegral.actual_global_carter_return P).2.2.1 c x v hx hθ).2⟩
  · dsimp only [C2GlobalNativeRadialBounds.nativeMass,C2KerrCarterQuadraticIntegral.massSquared]
    rw [metric_Euler P c x v v hx]
  · dsimp only [C2GlobalCarterQuadraticIntegral.nativeEnergy,C2KerrCyclicFirstIntegrals.energy]
    rw [ht,metric_Euler P c x v (coordinateVector 0) hx]
  · dsimp only [C2GlobalCarterQuadraticIntegral.nativePhi,C2KerrCyclicFirstIntegrals.angularMomentum]
    rw [ha,metric_Euler P c x v (coordinateVector 3) hx]

private theorem local_velocity (c : Chart) (x : Coord) (hθ : Real.sin (x 2)≠0)
    (δ : ℝ → Attached P) (J : Set ℝ) (t₀ : ℝ)
    (L : LocalEulerFirstIntegrals P c x hθ δ J t₀)
    (t : ℝ) (ht : t∈localTime P δ J L.nativeNeighborhood) :
    nativeVelocity P δ t=mfderiv CoordinateModel ProductModel (attachedEuler P c)
      (eulerReadout P c x hθ δ t) (deriv (eulerReadout P c x hθ δ) t) := by
  let q := eulerReadout P c x hθ δ
  have he : attachedEuler P c ∘ q=ᶠ[𝓝 t]δ := by
    filter_upwards [L.time_open.mem_nhds ht] with s hs
    exact L.point_return s hs
  have hc := mfderiv_comp_apply t
    ((attachedEuler_analyticAt P c (q t) (L.readout_regular ht).1).mdifferentiableAt (by simp))
    (L.affine t ht).1.differentiableAt.mdifferentiableAt (1:ℝ)
  rw [mfderiv_eq_fderiv,(L.affine t ht).1.hasFDerivAt.fderiv] at hc
  have hd := congrArg (fun T => T (1:ℝ)) (he.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := ProductModel))
  dsimp only [nativeVelocity]
  have hspan : (ContinuousLinearMap.toSpanSingleton ℝ
      (deriv (eulerReadout P c x hθ δ) t)) (1 : ℝ)=
      deriv (eulerReadout P c x hθ δ) t := by
    simp (config := {congrConsts := false})
  replace hc := hc.trans (congrArg
    (fun v : Coord => mfderiv CoordinateModel ProductModel (attachedEuler P c) (q t) v) hspan)
  exact hd.symm.trans hc

/-- Public target 1. Literal GLOBAL beta derivative at every actual native
point sufficiently close to the ring. Both positive corner roots are
excluded geometrically; Euler representation is earned afresh at EACH point.
No nonzero r/dr, separation, constants or fixed-chart premise is supplied. -/
theorem actual_native_weighted_radial_acceleration
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (t : ℝ) (ht : t∈J) (hr : |radialReadout P δ t|< minCornerRadius P)
    (hz : |latitude P (δ t)|<1) :
    HasDerivAt (weightedRadialVelocity P δ)
      (radialHalfDerivative P.M P.a (C2NativeNoetherConstants.massSquared P δ t)
        (C2NativeNoetherConstants.energy P δ t) (C2NativeNoetherConstants.axialMomentum P δ t)
        (nativeQReadout P δ t) (radialReadout P δ t) / globalSigma P (δ t)) t := by
  obtain ⟨c,x,hx,hθ,hcenter⟩ := small_nonpolar_Euler P (δ t) hr hz
  obtain ⟨L,hacc⟩ := C2NativeRadialAcceleration.actual_native_local_radial_acceleration
    P c x hx hθ δ J hJ hδ haff t ht hcenter
  let q := eulerReadout P c x hθ δ
  have htW := L.center_retained
  have hv := local_velocity P c x hθ δ J t L t htW
  have hpoint := L.point_return t htW
  have hreg := (L.readout_regular htW).1
  have hnonpolar := (L.readout_regular htW).2
  have hreads := Euler_readouts P c (q t) (deriv q t) hreg hnonpolar
  have hqrad : (fun s => q s 1)=ᶠ[𝓝 t]radialReadout P δ := by
    filter_upwards [L.time_open.mem_nhds htW] with s hs
    dsimp only [radialReadout]
    rw [←L.point_return s hs,radius_Euler P c (q s) (L.readout_regular hs).1]
  have hbeta : (fun s => C2KerrEquatorialDerivativeBridges.Sigma P.a (q s)*deriv q s 1)
      =ᶠ[𝓝 t]weightedRadialVelocity P δ := by
    filter_upwards [L.time_open.mem_nhds htW] with s hs
    have he : (fun u => q u 1)=ᶠ[𝓝 s]radialReadout P δ := by
      filter_upwards [L.time_open.mem_nhds hs] with u hu
      dsimp only [radialReadout]
      rw [←L.point_return u hu,radius_Euler P c (q u) (L.readout_regular hu).1]
    have hqd : HasDerivAt (fun u => q u 1) (deriv q s 1) s := by
      simpa (config := {congrConsts := false}) only [Function.comp_apply,ContinuousLinearMap.proj_apply] using
        ((ContinuousLinearMap.proj (R:=ℝ) (1:Fin 4) : Coord →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (L.affine s hs).1)
    have hrd := radius_derivative P δ s
      ((hδ.contMDiffAt (hJ.mem_nhds hs.1)).mdifferentiableAt (by norm_num))
    have hv' := hqd.unique (hrd.congr_of_eventuallyEq he)
    dsimp only [weightedRadialVelocity]
    rw [hv',←L.point_return s hs,sigma_Euler P c (q s) (L.readout_regular hs).1]
  have h := (hacc t htW).congr_of_eventuallyEq hbeta.symm
  have hm : C2NativeNoetherConstants.massSquared P δ t=
      C2KerrCarterQuadraticIntegral.massSquared (chartSign c) P.M P.a (q t) (deriv q t) := by
    change C2GlobalNativeRadialBounds.nativeMass P (δ t) (nativeVelocity P δ t)=_
    rw [hv,←hpoint]
    exact hreads.1
  have hE : C2NativeNoetherConstants.energy P δ t=
      C2KerrCyclicFirstIntegrals.energy (chartSign c) P.M P.a (q t) (deriv q t) := by
    change C2GlobalCarterQuadraticIntegral.nativeEnergy P (δ t) (nativeVelocity P δ t)=_
    rw [hv,←hpoint]
    exact hreads.2.1
  have hΦ : C2NativeNoetherConstants.axialMomentum P δ t=
      C2KerrCyclicFirstIntegrals.angularMomentum (chartSign c) P.M P.a (q t) (deriv q t) := by
    change C2GlobalCarterQuadraticIntegral.nativePhi P (δ t) (nativeVelocity P δ t)=_
    rw [hv,←hpoint]
    exact hreads.2.2.1
  have hQ : nativeQReadout P δ t=
      C2KerrCarterQuadraticIntegral.carterQ (chartSign c) P.M P.a (q t) (deriv q t) := by
    dsimp only [nativeQReadout]
    rw [hv,←hpoint]
    exact hreads.2.2.2
  rw [←hm,←hE,←hΦ,←hQ,←sigma_Euler P c (q t) hreg,hpoint] at h
  have hr' : eulerReadout P c x hθ δ t 1=radialReadout P δ t := hqrad.eq_of_nhds
  rw [hr'] at h
  exact h

private def radialFactor (M a μ E Φ r : ℝ) : ℝ :=
  let L := Φ-a*E
  (E^2-μ)*r^3+2*M*μ*r^2+(-2*a*E*L-a^2*μ-L^2)*r+2*M*L^2

private theorem radial_factor (M a μ E Φ r : ℝ) :
    radialPotential M a μ E Φ 0 r=r*radialFactor M a μ E Φ r := by
  dsimp only [radialPotential,C2KerrHorizonTransition.Delta,radialFactor]
  ring

private theorem scalar_turning (r β S d : ℝ → ℝ) (b τ : ℝ)
    (hS : ∀ t∈Ioo b τ,0<S t)
    (hr : ∀ t∈Ioo b τ,HasDerivAt r (β t/S t) t)
    (hβ : ∀ t∈Ioo b τ,HasDerivAt β (d t) t)
    (hd : ∀ t∈Ioo b τ,0<d t)
    (hn : ∀ t∈Ioo b τ,0≤r t)
    (hsq : ∀ t∈Ioo b τ,r t=0 → β t=0)
    (hlim : Tendsto r (𝓝[<] τ) (𝓝 (0:ℝ))) :
    ∀ t∈Ioo b τ,β t<0 ∧ 0<r t ∧ deriv r t<0 := by
  have hβmono : StrictMonoOn β (Ioo b τ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo b τ)
    · exact fun t ht => (hβ t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t∈Ioo b τ := interior_subset ht
      rw [(hβ t ht').deriv]
      exact hd t ht'
  have hnegative : ∀ t∈Ioo b τ,β t<0 := by
    intro t ht
    by_contra h
    have hβt : 0≤β t := le_of_not_gt h
    have hpos : ∀ s∈Ioo t τ,0<β s := by
      intro s hs
      exact lt_of_le_of_lt hβt (hβmono ht ⟨ht.1.trans hs.1,hs.2⟩ hs.1)
    have hrmono : StrictMonoOn r (Ioo t τ) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo t τ)
      · exact fun s hs => (hr s ⟨ht.1.trans hs.1,hs.2⟩).continuousAt.continuousWithinAt
      · intro s hs
        have hs' : s∈Ioo t τ := interior_subset hs
        rw [(hr s ⟨ht.1.trans hs'.1,hs'.2⟩).deriv]
        exact div_pos (hpos s hs') (hS s ⟨ht.1.trans hs'.1,hs'.2⟩)
    obtain ⟨u,htu,huτ⟩ := exists_between ht.2
    obtain ⟨w,huw,hwτ⟩ := exists_between huτ
    have hrw : 0<r w := lt_of_le_of_lt (hn u ⟨ht.1.trans htu,huτ⟩)
      (hrmono ⟨htu,huτ⟩ ⟨htu.trans huw,hwτ⟩ huw)
    have hlower : ∀ᶠ s in 𝓝[<] τ,r w≤r s := by
      filter_upwards [Ioo_mem_nhdsLT hwτ] with s hs
      exact (hrmono ⟨htu.trans huw,hwτ⟩ ⟨(htu.trans huw).trans hs.1,hs.2⟩ hs.1).le
    have hzero : r w≤0 := ge_of_tendsto hlim hlower
    exact (not_lt_of_ge hzero) hrw
  intro t ht
  have hβt := hnegative t ht
  have hrt : 0<r t := lt_of_le_of_ne (hn t ht) (by
    intro hzero
    exact hβt.ne (hsq t ht hzero.symm))
  refine ⟨hβt,hrt,?_⟩
  rw [(hr t ht).deriv]
  exact div_neg_of_neg_of_pos hβt (hS t ht)

private theorem actual_base_radial_square
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base τ : ℝ) (hpre : Ico base τ⊆J) (t : ℝ) (ht : t∈Ico base τ) :
    (weightedRadialVelocity P δ t)^2=
      radialPotential P.M P.a (C2NativeNoetherConstants.massSquared P δ base)
        (C2NativeNoetherConstants.energy P δ base) (C2NativeNoetherConstants.axialMomentum P δ base)
        (nativeQReadout P δ base) (radialReadout P δ t) := by
  have hclosed : Icc base t⊆J := fun s hs => hpre ⟨hs.1,hs.2.trans_lt ht.2⟩
  have hn := (C2NativeNoetherConstants.actual_native_constants_conserved P δ J hJ hδ haff).2
    base t base (left_mem_Icc.mpr ht.1) hclosed t (right_mem_Icc.mpr ht.1)
  have hc := C2GlobalCarterQuadraticIntegral.actual_native_carter_closed_conservation
    P δ J hJ hδ haff base t base (left_mem_Icc.mpr ht.1) hclosed t (right_mem_Icc.mpr ht.1)
  have h := (C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).2.2 (δ t) (nativeVelocity P δ t)
  change (globalSigma P (δ t))^2*(radialVelocity P δ t)^2=
    radialPotential P.M P.a (C2NativeNoetherConstants.massSquared P δ t)
      (C2NativeNoetherConstants.energy P δ t) (C2NativeNoetherConstants.axialMomentum P δ t)
      (nativeQReadout P δ t) (radialReadout P δ t) at h
  rw [hn.1,hn.2.1,hn.2.2,hc.2] at h
  dsimp only [weightedRadialVelocity]
  simpa (config := {congrConsts := false}) only [mul_pow] using h

/-- Public target 2. The actual timelike ring CASE earns an eventual
strictly positive radius, strictly NEGATIVE actual radial velocity and
derivative, and a positive linear lower bound on beta squared. No turning,
nonstuck, sign, constants, force or separation premise is supplied. -/
theorem actual_ring_eventual_radial_turning
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base τ : ℝ) (hbase : base<τ) (hpre : Ico base τ⊆J)
    (hr : Tendsto (radialReadout P δ) (𝓝[<] τ) (𝓝 (0:ℝ)))
    (hz : Tendsto (fun t => latitude P (δ t)) (𝓝[<] τ) (𝓝 (0:ℝ)))
    (hμ : 0<C2NativeNoetherConstants.massSquared P δ base) :
    ∃ b c : ℝ,base≤b ∧ b<τ ∧ 0<c ∧
      ∀ t∈Ioo b τ,0<radialReadout P δ t ∧ weightedRadialVelocity P δ t<0 ∧
        radialVelocity P δ t<0 ∧ deriv (radialReadout P δ) t<0 ∧
        c*radialReadout P δ t≤(weightedRadialVelocity P δ t)^2 := by
  let μ := C2NativeNoetherConstants.massSquared P δ base
  let E := C2NativeNoetherConstants.energy P δ base
  let Φ := C2NativeNoetherConstants.axialMomentum P δ base
  let c := P.M*(Φ-P.a*E)^2
  have hQ := C2NativeRingEndpointConstants.actual_ring_limit_base_Q_zero
    P δ J hJ hδ haff base τ hbase hpre hr hz
  have hL := C2NativeRingEndpointConstants.actual_timelike_ring_limit_base_L_ne_zero
    P δ J hJ hδ haff base τ hbase hpre hr hz hμ
  have hc : 0<c := mul_pos P.hM (sq_pos_of_ne_zero hL)
  have hFcont : Continuous (radialFactor P.M P.a μ E Φ) := by
    change Continuous (fun r : ℝ => radialFactor P.M P.a μ E Φ r)
    dsimp only [radialFactor]
    fun_prop
  have hHcont : Continuous (radialHalfDerivative P.M P.a μ E Φ 0) := by
    change Continuous (fun r : ℝ => radialHalfDerivative P.M P.a μ E Φ 0 r)
    dsimp only [radialHalfDerivative,C2KerrHorizonTransition.Delta]
    fun_prop
  have hF0 : radialFactor P.M P.a μ E Φ 0=2*c := by
    dsimp only [radialFactor,c]
    ring
  have hH0 : radialHalfDerivative P.M P.a μ E Φ 0 0=c := by
    dsimp only [radialHalfDerivative,C2KerrHorizonTransition.Delta,c]
    ring
  have hF : ∀ᶠ t in 𝓝[<] τ,c<radialFactor P.M P.a μ E Φ (radialReadout P δ t) := by
    have hf := hFcont.continuousAt.tendsto.comp hr
    rw [hF0] at hf
    exact Filter.Tendsto.eventually_const_lt (by linarith) hf
  have hH : ∀ᶠ t in 𝓝[<] τ,0<radialHalfDerivative P.M P.a μ E Φ 0 (radialReadout P δ t) := by
    have hh := hHcont.continuousAt.tendsto.comp hr
    rw [hH0] at hh
    exact Filter.Tendsto.eventually_const_lt hc hh
  have hsmallr : ∀ᶠ t in 𝓝[<] τ,|radialReadout P δ t|< minCornerRadius P :=
    Filter.Tendsto.eventually_lt_const (by simpa (config := {congrConsts := false}) using minCornerRadius_pos P) hr.abs
  have hsmallz : ∀ᶠ t in 𝓝[<] τ,|latitude P (δ t)|<1 :=
    Filter.Tendsto.eventually_lt_const (by norm_num) hz.abs
  have hall : ∀ᶠ t in 𝓝[<] τ,base<t ∧ t<τ ∧
      c<radialFactor P.M P.a μ E Φ (radialReadout P δ t) ∧
      0<radialHalfDerivative P.M P.a μ E Φ 0 (radialReadout P δ t) ∧
      |radialReadout P δ t|< minCornerRadius P ∧ |latitude P (δ t)|<1 := by
    filter_upwards [Ioo_mem_nhdsLT hbase,hF,hH,hsmallr,hsmallz] with t ht hft hht hrt hzt
    exact ⟨ht.1,ht.2,hft,hht,hrt,hzt⟩
  obtain ⟨b,hb,hallb⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hall
  let b' := max base b
  have hb' : b'<τ := max_lt hbase hb
  have hdata : ∀ t∈Ioo b' τ,
      t∈Ico base τ ∧ c<radialFactor P.M P.a μ E Φ (radialReadout P δ t) ∧
      0<radialHalfDerivative P.M P.a μ E Φ 0 (radialReadout P δ t) ∧
      |radialReadout P δ t|< minCornerRadius P ∧ |latitude P (δ t)|<1 := by
    intro t ht
    have h := hallb ⟨lt_of_le_of_lt (le_max_right base b) ht.1,ht.2⟩
    exact ⟨⟨h.1.le,h.2.1⟩,h.2.2⟩
  let S : ℝ → ℝ := fun t => globalSigma P (δ t)
  let β := weightedRadialVelocity P δ
  let r := radialReadout P δ
  let d : ℝ → ℝ := fun t => radialHalfDerivative P.M P.a μ E Φ 0 (r t)/S t
  have hS : ∀ t∈Ioo b' τ,0<S t := fun t ht =>
    C2NativeRingEndpointConstants.actual_globalSigma_positive P (δ t)
  have hdr : ∀ t∈Ioo b' τ,HasDerivAt r (β t/S t) t := by
    intro t ht
    have hd := radius_derivative P δ t
      ((hδ.contMDiffAt (hJ.mem_nhds (hpre (hdata t ht).1))).mdifferentiableAt (by norm_num))
    convert hd using 1
    dsimp only [β,S,weightedRadialVelocity]
    exact mul_div_cancel_left₀ _ (ne_of_gt (hS t ht))
  have hdβ : ∀ t∈Ioo b' τ,HasDerivAt β (d t) t := by
    intro t ht
    have hdt := hdata t ht
    have h := actual_native_weighted_radial_acceleration P δ J hJ hδ haff t
      (hpre hdt.1) hdt.2.2.2.1 hdt.2.2.2.2
    have hclosed : Icc base t⊆J := fun s hs => hpre ⟨hs.1,hs.2.trans_lt ht.2⟩
    have hn := (C2NativeNoetherConstants.actual_native_constants_conserved P δ J hJ hδ haff).2
      base t base (left_mem_Icc.mpr hdt.1.1) hclosed t (right_mem_Icc.mpr hdt.1.1)
    have hct := C2GlobalCarterQuadraticIntegral.actual_native_carter_closed_conservation
      P δ J hJ hδ haff base t base (left_mem_Icc.mpr hdt.1.1) hclosed t (right_mem_Icc.mpr hdt.1.1)
    rw [hn.1,hn.2.1,hn.2.2,hct.2,hQ] at h
    exact h
  have hsq : ∀ t∈Ioo b' τ,(β t)^2=r t*radialFactor P.M P.a μ E Φ (r t) := by
    intro t ht
    have h := actual_base_radial_square P δ J hJ hδ haff base τ hpre t (hdata t ht).1
    rw [hQ,radial_factor] at h
    exact h
  have hrnonneg : ∀ t∈Ioo b' τ,0≤r t := by
    intro t ht
    have hf : 0<radialFactor P.M P.a μ E Φ (r t) := hc.trans (hdata t ht).2.1
    exact (nonneg_of_mul_nonneg_left (by rw [←hsq t ht]; exact sq_nonneg _) hf)
  have hturn := scalar_turning r β S d b' τ hS hdr hdβ
    (fun t ht => div_pos (hdata t ht).2.2.1 (hS t ht)) hrnonneg
    (fun t ht hzero => by
      have h := hsq t ht
      rw [hzero,zero_mul] at h
      exact sq_eq_zero_iff.mp h) hr
  refine ⟨b',c,le_max_left _ _,hb',hc,?_⟩
  intro t ht
  have h := hturn t ht
  have hvneg : radialVelocity P δ t<0 := by
    have hbneg := h.1
    dsimp only [β,weightedRadialVelocity] at hbneg
    exact neg_of_mul_neg_right hbneg (hS t ht).le
  refine ⟨h.2.1,h.1,hvneg,h.2.2,?_⟩
  rw [hsq t ht]
  calc
    c*r t=r t*c := mul_comm _ _
    _≤r t*radialFactor P.M P.a μ E Φ (r t) :=
      mul_le_mul_of_nonneg_left (hdata t ht).2.1.le h.2.1.le

private theorem sigma_continuousAt (δ : ℝ → Attached P) (t : ℝ)
    (hδ : ContinuousAt δ t) : ContinuousAt (fun s => globalSigma P (δ s)) t := by
  have hr := (C2KerrAttachedRadius.attachedRadius_analytic P).continuous.continuousAt.comp hδ
  have hz := (C2GlobalNativeAngularPotential.actual_latitude_analytic_differential P).1.continuous.continuousAt.comp hδ
  dsimp only [globalSigma]
  exact (hr.pow 2).add ((hz.pow 2).const_mul (P.a^2))

private theorem scalar_finite_mino (r β S : ℝ → ℝ) (a τ c : ℝ) (ha : a<τ) (hc : 0<c)
    (hS : ∀ t∈Ioo a τ,0<S t)
    (hSc : ∀ t∈Ioo a τ,ContinuousAt S t)
    (hr : ∀ t∈Ioo a τ,HasDerivAt r (β t/S t) t)
    (hrpos : ∀ t∈Ioo a τ,0<r t)
    (hβneg : ∀ t∈Ioo a τ,β t<0)
    (hsq : ∀ t∈Ioo a τ,c*r t≤(β t)^2) :
    ∃ b L : ℝ,a<b ∧ b<τ ∧
      Tendsto (fun t => ∫ u in b..t,(S u)⁻¹) (𝓝[<] τ) (𝓝 L) ∧
      StrictMonoOn (fun t => ∫ u in b..t,(S u)⁻¹) (Ioo b τ) ∧
      ∀ t∈Ico b τ,
        HasDerivAt (fun s => ∫ u in b..s,(S u)⁻¹) ((S t)⁻¹) t ∧
        0≤(∫ u in b..t,(S u)⁻¹) ∧
        (∫ u in b..t,(S u)⁻¹)≤2*Real.sqrt (r b)/Real.sqrt c := by
  obtain ⟨b,hab,hbτ⟩ := exists_between ha
  let f : ℝ → ℝ := fun t => (S t)⁻¹
  let g : ℝ → ℝ := fun t => ∫ u in b..t,f u
  have hfc : ∀ t∈Ioo a τ,ContinuousAt f t := fun t ht =>
    (hSc t ht).inv₀ (ne_of_gt (hS t ht))
  have hmeas := ContinuousOn.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) isOpen_Ioo
    (fun t ht => (hfc t ht).continuousWithinAt)
  have hgi : ∀ t∈Ico b τ,IntervalIntegrable f MeasureTheory.volume b t := by
    intro t ht
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact fun s hs => (hfc s ⟨hab.trans_le hs.1,hs.2.trans_lt ht.2⟩).continuousWithinAt
  have hgd : ∀ t∈Ico b τ,HasDerivAt g (f t) t := by
    intro t ht
    exact intervalIntegral.integral_hasDerivAt_right (hgi t ht)
      (hmeas t ⟨hab.trans_le ht.1,ht.2⟩) (hfc t ⟨hab.trans_le ht.1,ht.2⟩)
  have hrootc : 0<Real.sqrt c := Real.sqrt_pos.mpr hc
  have hroot : ∀ t∈Ioo a τ,β t+Real.sqrt c*Real.sqrt (r t)≤0 := by
    intro t ht
    have hc2 := Real.sq_sqrt hc.le
    have hr2 := Real.sq_sqrt (hrpos t ht).le
    have hn : 0≤Real.sqrt c*Real.sqrt (r t) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hmul : (Real.sqrt c*Real.sqrt (r t))^2=c*r t := by
      rw [mul_pow,hc2,hr2]
    have hb := hβneg t ht
    have hsq' := hsq t ht
    have hle : Real.sqrt c*Real.sqrt (r t)≤ -β t :=
      (sq_le_sq₀ hn (neg_nonneg.mpr hb.le)).mp (by nlinarith only [hmul,hsq'])
    linarith only [hle]
  let F : ℝ → ℝ := fun t => Real.sqrt (r t)+(Real.sqrt c/2)*g t
  have hFd : ∀ t∈Ico b τ,
      HasDerivAt F (β t/S t/(2*Real.sqrt (r t))+(Real.sqrt c/2)*f t) t := by
    intro t ht
    exact ((hr t ⟨hab.trans_le ht.1,ht.2⟩).sqrt (ne_of_gt (hrpos t ⟨hab.trans_le ht.1,ht.2⟩))).add
      ((hgd t ht).const_mul (Real.sqrt c/2))
  have hFnonpos : ∀ t∈Ico b τ,
      β t/S t/(2*Real.sqrt (r t))+(Real.sqrt c/2)*f t≤0 := by
    intro t ht
    have ht' : t∈Ioo a τ := ⟨hab.trans_le ht.1,ht.2⟩
    have hSt := ne_of_gt (hS t ht')
    have hrt := ne_of_gt (Real.sqrt_pos.mpr (hrpos t ht'))
    calc
      _ = (β t+Real.sqrt c*Real.sqrt (r t))/(2*S t*Real.sqrt (r t)) := by
        dsimp only [f]
        field_simp [hSt,hrt]
      _≤0 := div_nonpos_of_nonpos_of_nonneg (hroot t ht')
        (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (hS t ht').le) (Real.sqrt_nonneg _))
  have hbound : ∀ t∈Ico b τ,g t≤2*Real.sqrt (r b)/Real.sqrt c := by
    intro t ht
    have hanti : AntitoneOn F (Icc b t) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc b t)
      · exact fun s hs => (hFd s ⟨hs.1,hs.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt
      · intro s hs
        have hs' : s∈Icc b t := interior_subset hs
        exact (hFd s ⟨hs'.1,hs'.2.trans_lt ht.2⟩).hasDerivWithinAt
      · intro s hs
        have hs' : s∈Icc b t := interior_subset hs
        exact hFnonpos s ⟨hs'.1,hs'.2.trans_lt ht.2⟩
    have hF := hanti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
    have hgb : g b=0 := intervalIntegral.integral_same
    dsimp only [F] at hF
    rw [hgb,mul_zero,add_zero] at hF
    apply (le_div_iff₀ hrootc).mpr
    nlinarith only [hF,Real.sqrt_nonneg (r t)]
  have hgmono : StrictMonoOn g (Ioo b τ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo b τ)
    · exact fun t ht => (hgd t ⟨ht.1.le,ht.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t∈Ioo b τ := interior_subset ht
      rw [(hgd t ⟨ht'.1.le,ht'.2⟩).deriv]
      exact inv_pos.mpr (hS t ⟨hab.trans ht'.1,ht'.2⟩)
  have hbounded : BddAbove (g '' Ioo b τ) := by
    refine ⟨2*Real.sqrt (r b)/Real.sqrt c,?_⟩
    intro y hy
    rcases hy with ⟨t,ht,rfl⟩
    exact hbound t ⟨ht.1.le,ht.2⟩
  refine ⟨b,sSup (g '' Ioo b τ),hab,hbτ,
    MonotoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr hbτ) hgmono.monotoneOn hbounded,
    hgmono,?_⟩
  intro t ht
  refine ⟨hgd t ht,?_,hbound t ht⟩
  exact intervalIntegral.integral_nonneg ht.1 (fun s hs =>
    (inv_pos.mpr (hS s ⟨hab.trans_le hs.1,hs.2.trans_lt ht.2⟩)).le)

/-- Public target 3. The SAME actual native ring curve has finite actual
Mino time, defined by the real interval integral from the ACTUAL base.
The finite prefix and entire strict-left limit are included. The output
bound is explicit on an earned tail; gamma is strictly increasing there.
This does not assert angular uniqueness or equatoriality. -/
theorem actual_ring_finite_mino_time
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base τ : ℝ) (hbase : base<τ) (hpre : Ico base τ⊆J)
    (hr : Tendsto (radialReadout P δ) (𝓝[<] τ) (𝓝 (0:ℝ)))
    (hz : Tendsto (fun t => latitude P (δ t)) (𝓝[<] τ) (𝓝 (0:ℝ)))
    (hμ : 0<C2NativeNoetherConstants.massSquared P δ base) :
    ∃ b c T : ℝ,base≤b ∧ b<τ ∧ 0<c ∧
      Tendsto (minoTime P δ base) (𝓝[<] τ) (𝓝 T) ∧
      StrictMonoOn (minoTime P δ base) (Ioo b τ) ∧
      ∀ t∈Ico b τ,
        HasDerivAt (minoTime P δ base) ((globalSigma P (δ t))⁻¹) t ∧
        minoTime P δ base t≤ minoTime P δ base b+
          2*Real.sqrt (radialReadout P δ b)/Real.sqrt c := by
  obtain ⟨a,c,hbasea,ha,hc,hturn⟩ := actual_ring_eventual_radial_turning
    P δ J hJ hδ haff base τ hbase hpre hr hz hμ
  let S : ℝ → ℝ := fun t => globalSigma P (δ t)
  let β := weightedRadialVelocity P δ
  let r := radialReadout P δ
  have hS : ∀ t∈Ico base τ,0<S t := fun t ht =>
    C2NativeRingEndpointConstants.actual_globalSigma_positive P (δ t)
  have hSc : ∀ t∈Ico base τ,ContinuousAt S t := fun t ht =>
    sigma_continuousAt P δ t (hδ.contMDiffAt (hJ.mem_nhds (hpre ht))).continuousAt
  have hdr : ∀ t∈Ioo a τ,HasDerivAt r (β t/S t) t := by
    intro t ht
    have hd := radius_derivative P δ t ((hδ.contMDiffAt
      (hJ.mem_nhds (hpre ⟨hbasea.trans ht.1.le,ht.2⟩))).mdifferentiableAt (by norm_num))
    convert hd using 1
    dsimp only [β,S,weightedRadialVelocity]
    exact mul_div_cancel_left₀ _ (ne_of_gt (hS t ⟨hbasea.trans ht.1.le,ht.2⟩))
  obtain ⟨b,L,hab,hbτ,hlim,hmono,hbound⟩ := scalar_finite_mino r β S a τ c ha hc
    (fun t ht => hS t ⟨hbasea.trans ht.1.le,ht.2⟩)
    (fun t ht => hSc t ⟨hbasea.trans ht.1.le,ht.2⟩) hdr
    (fun t ht => (hturn t ht).1) (fun t ht => (hturn t ht).2.1)
    (fun t ht => (hturn t ht).2.2.2.2)
  have hbaseb : base≤b := hbasea.trans hab.le
  have hint : ∀ t∈Ico base τ,IntervalIntegrable (fun u => (S u)⁻¹) MeasureTheory.volume base t := by
    intro t ht
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact fun u hu => ((hSc u ⟨hu.1,hu.2.trans_lt ht.2⟩).inv₀
      (ne_of_gt (hS u ⟨hu.1,hu.2.trans_lt ht.2⟩))).continuousWithinAt
  have hsplit : ∀ t∈Ico b τ,minoTime P δ base t=
      minoTime P δ base b+(∫ u in b..t,(S u)⁻¹) := by
    intro t ht
    have hbt : IntervalIntegrable (fun u => (S u)⁻¹) MeasureTheory.volume b t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact fun u hu => ((hSc u ⟨hbaseb.trans hu.1,hu.2.trans_lt ht.2⟩).inv₀
        (ne_of_gt (hS u ⟨hbaseb.trans hu.1,hu.2.trans_lt ht.2⟩))).continuousWithinAt
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint b ⟨hbaseb,hbτ⟩) hbt).symm
  have hlimbase : Tendsto (minoTime P δ base) (𝓝[<] τ) (𝓝 (minoTime P δ base b+L)) := by
    apply (tendsto_const_nhds.add hlim).congr'
    filter_upwards [Ioo_mem_nhdsLT hbτ] with t ht
    exact (hsplit t ⟨ht.1.le,ht.2⟩).symm
  have hgd : ∀ t∈Ico b τ,HasDerivAt (minoTime P δ base) ((S t)⁻¹) t := by
    intro t ht
    have htJ := hpre ⟨hbaseb.trans ht.1,ht.2⟩
    have hfc : ∀ u∈J,ContinuousAt (fun v => (globalSigma P (δ v))⁻¹) u := by
      intro u hu
      exact (sigma_continuousAt P δ u (hδ.contMDiffAt (hJ.mem_nhds hu)).continuousAt).inv₀
        (ne_of_gt (C2NativeRingEndpointConstants.actual_globalSigma_positive P (δ u)))
    exact intervalIntegral.integral_hasDerivAt_right (hint t ⟨hbaseb.trans ht.1,ht.2⟩)
      (ContinuousAt.stronglyMeasurableAtFilter hJ hfc t htJ) (hfc t htJ)
  refine ⟨b,c,minoTime P δ base b+L,hbaseb,hbτ,hc,hlimbase,?_,?_⟩
  · intro s hs t ht hst
    rw [hsplit s ⟨hs.1.le,hs.2⟩,hsplit t ⟨ht.1.le,ht.2⟩]
    linarith only [hmono hs ht hst]
  · intro t ht
    refine ⟨hgd t ht,?_⟩
    rw [hsplit t ht]
    change minoTime P δ base b+(∫ u in b..t,(S u)⁻¹) ≤
      minoTime P δ base b+2*Real.sqrt (r b)/Real.sqrt c
    linarith only [(hbound t ht).2.2]

end SixBirdsQGGR.Continuum.C2NativeRingRadialMino
end
