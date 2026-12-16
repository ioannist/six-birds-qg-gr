import SixBirdsQGGR.Continuum.NativeRingRadialMino
import SixBirdsQGGR.Continuum.NativeFiniteAffineLatitudeLimit
import SixBirdsQGGR.Continuum.KerrGlobalNativeScalar
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! P5407 / original V2.C2.FAMILY. SOURCE ONLY, UNCOMPILED, UNCREDITED.
Direct weighted-square argument: finite actual Mino integral plus actual
global Q=0 angular square EARNS equatoriality on the WHOLE pre-exit interval.
No angular acceleration/uniqueness or equatorial representation certificate.
Pending P5392/P5393/P5405 owners; root alone owns compiler/axiom qualification.
Three public targets; all remaining proofs are private mathematical helpers.
No arbitrary-path ring curvature claim or physical maximality claim.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped Classical Topology Manifold ContDiff

namespace SixBirdsQGGR.Continuum.C2NativeRingEquatorialCurvature
open C2GlobalSphere C2KerrVaidya C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrNativeEulerCoordinates C2KerrAllChartLocalConnection C2KerrGlobalCurvatureTensor
open C2KerrAttachedHausdorff (attachedRadius)
open C2GlobalNativeRadialBounds (latitude globalSigma)
open C2GlobalNativeAngularPotential (latitudeDifferential)
open C2NativeNoetherConstants (nativeVelocity)
open C2GlobalCarterQuadraticIntegral (nativeQReadout)
open C2NativeRingRadialMino (radialReadout minoTime minCornerRadius)

/-- Public target 1 (generic real calculus). Ordinary derivatives and
the displayed differential inequality, together with finite gamma and zero
latitude limits, force z identically zero on the WHOLE Ico. Monotonicity
is proved on each retained CLOSED interval, never supplied as a premise. -/
theorem weighted_square_vanishing (z dz γ S : ℝ → ℝ) (D base τ G : ℝ)
    (hbase : base<τ)
    (hz : ∀ t∈Ico base τ,HasDerivAt z (dz t) t)
    (hγ : ∀ t∈Ico base τ,HasDerivAt γ ((S t)⁻¹) t)
    (hS : ∀ t∈Ico base τ,0<S t)
    (hineq : ∀ t∈Ico base τ,0≤2*S t*z t*dz t+D*(z t)^2)
    (hγlim : Tendsto γ (𝓝[<] τ) (𝓝 G))
    (hzlim : Tendsto z (𝓝[<] τ) (𝓝 (0:ℝ))) :
    ∀ t∈Ico base τ,z t=0 := by
  haveI : NeBot (𝓝[<] τ) := nhdsLT_neBot τ
  let F : ℝ → ℝ := fun t => Real.exp (D*γ t)*(z t)^2
  let dF : ℝ → ℝ := fun t => Real.exp (D*γ t)/S t*
    (2*S t*z t*dz t+D*(z t)^2)
  have hFd : ∀ t∈Ico base τ,HasDerivAt F (dF t) t := by
    intro t ht
    have hd := (((hγ t ht).const_mul D).exp).mul ((hz t ht).pow 2)
    apply hd.congr_deriv
    dsimp only [dF]
    norm_num only [pow_one,Pi.pow_apply]
    field_simp [ne_of_gt (hS t ht)] <;> ring
  have hFnonneg : ∀ t,0≤F t := fun t =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hdFnonneg : ∀ t∈Ico base τ,0≤dF t := fun t ht =>
    mul_nonneg (div_pos (Real.exp_pos _) (hS t ht)).le (hineq t ht)
  have hFmono : ∀ s t : ℝ,s∈Ico base τ → t∈Ico base τ → s≤t → F s≤F t := by
    intro s t hs ht hst
    have hsub : Icc s t⊆Ico base τ := fun u hu => ⟨hs.1.trans hu.1,hu.2.trans_lt ht.2⟩
    have hm : MonotoneOn F (Icc s t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc s t)
      · exact fun u hu => (hFd u (hsub hu)).continuousAt.continuousWithinAt
      · exact fun u hu => (hFd u (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := hsub (interior_subset hu)
        rw [(hFd u hu').deriv]
        exact hdFnonneg u hu'
    exact hm (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  have hFlim : Tendsto F (𝓝[<] τ) (𝓝 (0:ℝ)) := by
    have he : Tendsto (fun t => Real.exp (D*γ t)) (𝓝[<] τ) (𝓝 (Real.exp (D*G))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (hγlim.const_mul D)
    dsimp only [F]
    simpa (config := {congrConsts := false}) only [zero_pow (by decide : (2:ℕ)≠0),mul_zero]
      using he.mul (hzlim.pow 2)
  intro s hs
  have hlower : ∀ᶠ t in 𝓝[<] τ,F s≤F t := by
    filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
    exact hFmono s t hs ⟨hs.1.trans ht.1.le,ht.2⟩ ht.1.le
  have hFzero : F s=0 := le_antisymm (ge_of_tendsto hFlim hlower) (hFnonneg s)
  have hzsq : (z s)^2=0 := (mul_eq_zero.mp hFzero).resolve_left (Real.exp_ne_zero _)
  exact sq_eq_zero_iff.mp hzsq

variable (P : C2KerrCornerAttachment.Parameters)

private theorem sigma_continuousAt (δ : ℝ → Attached P) (t : ℝ)
    (hδ : ContinuousAt δ t) : ContinuousAt (fun u => globalSigma P (δ u)) t := by
  have hr := (C2KerrAttachedRadius.attachedRadius_analytic P).continuous.continuousAt.comp hδ
  have hz := (C2GlobalNativeAngularPotential.actual_latitude_analytic_differential P).1.continuous.continuousAt.comp hδ
  dsimp only [globalSigma]
  exact (hr.pow 2).add ((hz.pow 2).const_mul (P.a^2))

private theorem actual_mino_derivative
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (base τ : ℝ) (hpre : Ico base τ⊆J) (t : ℝ) (ht : t∈Ico base τ) :
    HasDerivAt (minoTime P δ base) ((globalSigma P (δ t))⁻¹) t := by
  let f : ℝ → ℝ := fun u => (globalSigma P (δ u))⁻¹
  have hfc : ∀ u∈J,ContinuousAt f u := by
    intro u hu
    exact (sigma_continuousAt P δ u (hδ.contMDiffAt (hJ.mem_nhds hu)).continuousAt).inv₀
      (ne_of_gt (C2NativeRingEndpointConstants.actual_globalSigma_positive P (δ u)))
  have hi : IntervalIntegrable f MeasureTheory.volume base t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact fun u hu => (hfc u (hpre ⟨hu.1,hu.2.trans_lt ht.2⟩)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousAt.stronglyMeasurableAtFilter hJ hfc t (hpre ht)) (hfc t (hpre ht))

private theorem angular_differential_inequality (a μ E Φ z S dz : ℝ)
    (hz : |z|≤1)
    (hsq : S^2*dz^2= -z^2*(a^2*(μ-E^2)*(1-z^2)+Φ^2)) :
    0≤2*S*z*dz+(1+a^2*|μ-E^2|+Φ^2)*z^2 := by
  have hz2 : z^2≤1 := by
    simpa (config := {congrConsts := false}) only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hw : 0≤1-z^2 := sub_nonneg.mpr hz2
  have hA : -(μ-E^2)*(1-z^2)≤|μ-E^2| := by
    calc
      _≤|μ-E^2| *(1-z^2) := mul_le_mul_of_nonneg_right (neg_le_abs _) hw
      _≤|μ-E^2| *1 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg z]) (abs_nonneg _)
      _=_ := mul_one _
  have hmul := mul_le_mul_of_nonneg_left hA (mul_nonneg (sq_nonneg a) (sq_nonneg z))
  have hΦ := mul_nonneg (sq_nonneg Φ) (sq_nonneg z)
  have hcap : (S*dz)^2≤(a^2*|μ-E^2|+Φ^2)*z^2 := by
    nlinarith only [hmul,hΦ,hsq]
  nlinarith only [hcap,sq_nonneg (S*dz+z)]

/-- Public target 2 (ACTUAL native). Every pre-exit point of this actual
timelike ring CASE curve is equatorial. Q=0, latitude range, actual angular
square/derivative, Sigma positivity and finite ORIGINAL-base Mino limit are
EARNED. No equatoriality, fixed chart, finite-Mino or uniqueness input. -/
theorem actual_ring_preexit_equatorial
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base τ : ℝ) (hbase : base<τ) (hpre : Ico base τ⊆J)
    (hr : Tendsto (fun t => attachedRadius P (δ t)) (𝓝[<] τ) (𝓝 (0:ℝ)))
    (hz : Tendsto (fun t => latitude P (δ t)) (𝓝[<] τ) (𝓝 (0:ℝ)))
    (hμ : 0<C2NativeNoetherConstants.massSquared P δ base) :
    ∀ t∈Ico base τ,latitude P (δ t)=0 := by
  let μ := C2NativeNoetherConstants.massSquared P δ base
  let E := C2NativeNoetherConstants.energy P δ base
  let Φ := C2NativeNoetherConstants.axialMomentum P δ base
  let D := 1+P.a^2*|μ-E^2|+Φ^2
  let z : ℝ → ℝ := fun t => latitude P (δ t)
  let dz : ℝ → ℝ := fun t => latitudeDifferential P (δ t) (nativeVelocity P δ t)
  let S : ℝ → ℝ := fun t => globalSigma P (δ t)
  have hQ := C2NativeRingEndpointConstants.actual_ring_limit_base_Q_zero
    P δ J hJ hδ haff base τ hbase hpre hr hz
  obtain ⟨b,c,G,hbaseb,hbτ,hc,hG,hmono,hbound⟩ :=
    C2NativeRingRadialMino.actual_ring_finite_mino_time P δ J hJ hδ haff
      base τ hbase hpre hr hz hμ
  have hang : ∀ t∈Ico base τ,HasDerivAt z (dz t) t ∧
      S t^2*dz t^2= -(z t)^2*(P.a^2*(μ-E^2)*(1-(z t)^2)+Φ^2) := by
    intro t ht
    have hclosed : Icc base t⊆J := fun u hu => hpre ⟨hu.1,hu.2.trans_lt ht.2⟩
    have h := C2GlobalNativeAngularPotential.actual_affine_angular_potential P δ J hJ hδ haff
      base t base (left_mem_Icc.mpr ht.1) hclosed t (right_mem_Icc.mpr ht.1)
    rw [hQ] at h
    refine ⟨h.1,?_⟩
    simpa (config := {congrConsts := false}) only [mul_zero,zero_sub,neg_mul] using h.2
  exact weighted_square_vanishing z dz (minoTime P δ base) S D base τ G hbase
    (fun t ht => (hang t ht).1)
    (fun t ht => actual_mino_derivative P δ J hJ hδ base τ hpre t ht)
    (fun t ht => C2NativeRingEndpointConstants.actual_globalSigma_positive P (δ t))
    (fun t ht => angular_differential_inequality P.a μ E Φ (z t) (S t) (dz t)
      (C2NativeFiniteAffineLatitudeLimit.actual_global_latitude_range P (δ t)) (hang t ht).2)
    hG hz

private theorem minCornerRadius_positive : 0< minCornerRadius P :=
  lt_min (C2KerrOuterBifurcation.radii_positive P).2 (C2KerrInnerBifurcation.radii_positive P).2

private theorem equatorial_sphere (p : Sphere) (hz : (p:E3) 2=0) :
    ∃ φ : ℝ,eulerMap (angles (Real.pi/2) φ)=p := by
  let w : ℂ := ((p:E3) 0 : ℂ)+((p:E3) 1 : ℂ)*Complex.I
  let φ := Complex.arg w
  have hu := pole_inner p
  rw [C2KerrHorizonTransition.inner_coordinates,hz] at hu
  have hn2 : ‖w‖^2=((p:E3) 0)^2+((p:E3) 1)^2 := by
    rw [←Complex.normSq_eq_norm_sq]
    exact Complex.normSq_add_mul_I _ _
  have hn : ‖w‖=1 := by nlinarith [norm_nonneg w]
  have hX : Real.cos φ=(p:E3) 0 := by
    have h := Complex.norm_mul_cos_arg w
    rw [hn,one_mul] at h
    dsimp only [w,φ] at h
    simpa (config := {congrConsts := false}) using h
  have hY : Real.sin φ=(p:E3) 1 := by
    have h := Complex.norm_mul_sin_arg w
    rw [hn,one_mul] at h
    dsimp only [w,φ] at h
    simpa (config := {congrConsts := false}) using h
  refine ⟨φ,?_⟩
  apply Subtype.ext
  ext i
  fin_cases i
  · change Real.sin (Real.pi/2)*Real.cos φ=(p:E3) 0
    simpa (config := {congrConsts := false}) only [Real.sin_pi_div_two,one_mul] using hX
  · change Real.sin (Real.pi/2)*Real.sin φ=(p:E3) 1
    simpa (config := {congrConsts := false}) only [Real.sin_pi_div_two,one_mul] using hY
  · change Real.cos (Real.pi/2)=(p:E3) 2
    simpa (config := {congrConsts := false}) only [Real.cos_pi_div_two] using hz.symm

private theorem actual_small_equatorial_scalar (z : Attached P)
    (hr : |attachedRadius P z|< minCornerRadius P)
    (hne : attachedRadius P z≠0) (hz : latitude P z=0) :
    C2KerrGlobalNativeScalar.globalScalar P z=48*P.M^2/(attachedRadius P z)^6 := by
  cases z with
  | inr tp =>
    rcases tp with ⟨t,p⟩
    rw [C2KerrAttachedHausdorff.attachedRadius_corner] at hr
    have hp : 0<rootRadius P t.1 := by
      cases t.1
      · exact (C2KerrOuterBifurcation.radii_positive P).2
      · exact (C2KerrInnerBifurcation.radii_positive P).2
    rw [abs_of_pos hp] at hr
    have hmin : minCornerRadius P≤rootRadius P t.1 := by
      cases t.1
      · exact min_le_left _ _
      · exact min_le_right _ _
    exact False.elim ((not_lt_of_ge hmin) hr)
  | inl q =>
    obtain ⟨c,x,hx⟩ := chartInto_cover (C2KerrPuncturedCollarEmbeddings.regularParameters P) q
    have hp : parameter P (.ef c) x.val=Sum.inl q :=
      (parameter_apply P (.ef c) x).trans (congrArg (old P) hx)
    have hs : x.val∈(parameter P (.ef c)).source := by rw [parameter_source]; exact x.property
    have hl := (C2GlobalNativeAngularPotential.actual_latitude_analytic_differential P).2.1 (.ef c) x.val hs
    rw [hp,hz] at hl
    obtain ⟨φ,hφ⟩ := equatorial_sphere x.val.2 hl.symm
    have hE : EulerPoint (C2KerrRingCurvature.equatorPoint (x.val.1 0) (x.val.1 1) φ)=x.val := by
      apply Prod.ext
      · ext i
        fin_cases i <;> dsimp only [EulerPoint,C2KerrRingCurvature.equatorPoint,angles] <;> simp (config := {congrConsts := false})
      · dsimp only [EulerPoint,C2KerrRingCurvature.equatorPoint]
        simpa (config := {congrConsts := false}) using hφ
    have hrval : attachedRadius P (Sum.inl q)=x.val.1 1 := by
      rw [←hp]
      exact C2KerrAttachedRadius.radius_parameter_return P (.ef c) x.val hs
    have hpoint : attachedEuler P c (C2KerrRingCurvature.equatorPoint (x.val.1 0) (x.val.1 1) φ)=Sum.inl q := by
      change parameter P (.ef c) (EulerPoint _)=_
      rw [hE,hp]
    have hrne : x.val.1 1≠0 := by rwa [hrval] at hne
    rw [←hpoint,C2KerrGlobalNativeScalar.globalScalar_equatorial_eq P c _ _ _ hrne]
    rw [hpoint,hrval]

/-- Public target 3 (ACTUAL native). Along this SAME timelike native
ring CASE curve the ACTUAL full-native squared-curvature scalar tends to
atTop. Equatoriality and literal equatorial representatives are earned,
not supplied. No arbitrary ring-approaching path blowup is asserted. -/
theorem actual_ring_global_curvature_atTop
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base τ : ℝ) (hbase : base<τ) (hpre : Ico base τ⊆J)
    (hr : Tendsto (fun t => attachedRadius P (δ t)) (𝓝[<] τ) (𝓝 (0:ℝ)))
    (hz : Tendsto (fun t => latitude P (δ t)) (𝓝[<] τ) (𝓝 (0:ℝ)))
    (hμ : 0<C2NativeNoetherConstants.massSquared P δ base) :
    Tendsto (fun t => C2KerrGlobalNativeScalar.globalScalar P (δ t)) (𝓝[<] τ) atTop := by
  have heq := actual_ring_preexit_equatorial P δ J hJ hδ haff base τ hbase hpre hr hz hμ
  obtain ⟨b,c,hbaseb,hbτ,hc,hturn⟩ := C2NativeRingRadialMino.actual_ring_eventual_radial_turning
    P δ J hJ hδ haff base τ hbase hpre hr hz hμ
  have hne : ∀ᶠ t in 𝓝[<] τ,attachedRadius P (δ t)≠0 := by
    filter_upwards [Ioo_mem_nhdsLT hbτ] with t ht
    exact ne_of_gt (hturn t ht).1
  have hsmall : ∀ᶠ t in 𝓝[<] τ,|attachedRadius P (δ t)|< minCornerRadius P :=
    Filter.Tendsto.eventually_lt_const (by simpa (config := {congrConsts := false}) using minCornerRadius_positive P) hr.abs
  have hdiv := C2KerrRingCurvature.equatorialJetScalar_tendsto_atTop (𝓝[<] τ)
    (fun t => attachedRadius P (δ t)) 1 P.M P.a (by norm_num) P.hM hr hne
  apply hdiv.congr'
  filter_upwards [Ioo_mem_nhdsLT hbase,hne,hsmall] with t ht hnt hst
  rw [C2KerrRingCurvature.equatorialJetScalar_eq 1 P.M P.a _ (by norm_num) hnt]
  exact (actual_small_equatorial_scalar P (δ t) hst hnt (heq t ⟨ht.1.le,ht.2⟩)).symm

end SixBirdsQGGR.Continuum.C2NativeRingEquatorialCurvature
end
