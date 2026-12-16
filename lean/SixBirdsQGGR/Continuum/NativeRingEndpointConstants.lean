import SixBirdsQGGR.Continuum.GlobalNativeAngularPotential
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.DenselyOrdered

/-! P5393, ORIGINAL V2.C2.FAMILY. SOURCE ONLY / UNCOMPILED / UNCOUNTED.
Actual carrier Sigma positivity, actual ring-case base Q=0, and timelike
base Phi-aE !=0. P5380/P5391 imports remain pending source owners. Ordinary
radius/latitude limits are the ring CASE hypotheses, not endpoint or Q/L
certificates. No velocity limit, eventual nonzero radius, radial monotonicity,
Mino parameter or full endpoint classification is asserted. Root alone owns
compiler/checker/axiom qualification. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped Classical Topology Manifold ContDiff

namespace SixBirdsQGGR.Continuum.C2NativeRingEndpointConstants
open C2GlobalSphere C2KerrVaidya C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrAttachedHausdorff (attachedRadius)
open C2KerrAllChartLocalConnection C2KerrGlobalCurvatureTensor
open C2KerrNativeEulerCoordinates (Coord)
open C2NativeNoetherConstants (nativeVelocity)
open C2GlobalCarterQuadraticIntegral (nativeQReadout)
open C2GlobalNativeRadialBounds (latitude globalSigma radiusDifferential)
open C2GlobalNativeAngularPotential (latitudeDifferential)
open C2KerrSeparatedPotentials (radialPotential)

variable (P : C2KerrCornerAttachment.Parameters)
abbrev RP := C2KerrPuncturedCollarEmbeddings.regularParameters

/-- Public return 1. Sigma is strictly positive at EVERY actual native
point. Old regular membership and the actual positive new root radii earn
this; it is not a domain axiom or a supplied ring-exclusion certificate. -/
theorem actual_globalSigma_positive (z : Attached P) : 0<globalSigma P z := by
  cases z with
  | inl q =>
    obtain ⟨c,x,hx⟩ := chartInto_cover (RP P) q
    have hp : parameter P (.ef c) x.val=Sum.inl q :=
      (parameter_apply P (.ef c) x).trans (congrArg (old P) hx)
    have hs : x.val∈(parameter P (.ef c)).source := by rw [parameter_source]; exact x.property
    rw [←hp,(C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).1 (.ef c) x.val hs]
    change 0<rhoSq P.a x.val
    exact x.property
  | inr tp =>
    rcases tp with ⟨t,p⟩
    have hr : 0<rootRadius P t.1 := by
      cases hi : t.1
      · exact (C2KerrOuterBifurcation.radii_positive P).2
      · exact (C2KerrInnerBifurcation.radii_positive P).2
    unfold globalSigma
    rw [C2KerrAttachedHausdorff.attachedRadius_corner]
    nlinarith [sq_pos_of_pos hr,
      mul_nonneg (sq_nonneg P.a) (sq_nonneg (latitude P (Sum.inr (t,p))))]

/-- The angular squared law multiplied by q, as an actual polynomial in
the global latitude. No polar, radius, Sigma or velocity division. -/
private def polarPolynomial (a μ E Φ Q z : ℝ) : ℝ :=
  (1-z^2)*Q-z^2*(a^2*(μ-E^2)*(1-z^2)+Φ^2)

private theorem radial_at_zero (M a μ E Φ Q : ℝ) :
    radialPotential M a μ E Φ Q 0= -a^2*Q := by
  unfold radialPotential C2KerrHorizonTransition.Delta
  ring
private theorem polar_at_zero (a μ E Φ Q : ℝ) : polarPolynomial a μ E Φ Q 0=Q := by
  simp (config := {congrConsts := false}) [polarPolynomial]

private theorem radial_continuous (M a μ E Φ Q : ℝ) :
    Continuous (radialPotential M a μ E Φ Q) := by
  unfold radialPotential C2KerrHorizonTransition.Delta
  fun_prop
private theorem polar_continuous (a μ E Φ Q : ℝ) :
    Continuous (polarPolynomial a μ E Φ Q) := by
  unfold polarPolynomial
  fun_prop

/- Both nonnegative polynomials below use ACTUAL base readouts. The
closed interval [base,t] is earned inside J for each pre-exit t. No
constant, squared-law, curve-density or trajectory certificate is an input. -/
private theorem actual_base_potentials_nonnegative
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base τ : ℝ) (hpre : Ico base τ⊆J) (t : ℝ) (ht : t∈Ico base τ) :
    0≤radialPotential P.M P.a (C2NativeNoetherConstants.massSquared P δ base)
      (C2NativeNoetherConstants.energy P δ base) (C2NativeNoetherConstants.axialMomentum P δ base)
      (nativeQReadout P δ base) (attachedRadius P (δ t)) ∧
    0≤polarPolynomial P.a (C2NativeNoetherConstants.massSquared P δ base)
      (C2NativeNoetherConstants.energy P δ base) (C2NativeNoetherConstants.axialMomentum P δ base)
      (nativeQReadout P δ base) (latitude P (δ t)) := by
  have hclosed : Icc base t⊆J := fun s hs => hpre ⟨hs.1,hs.2.trans_lt ht.2⟩
  have hb : base∈Icc base t := left_mem_Icc.mpr ht.1
  have htime : t∈Icc base t := right_mem_Icc.mpr ht.1
  have hn := (C2NativeNoetherConstants.actual_native_constants_conserved P δ J hJ hδ haff).2
    base t base hb hclosed t htime
  have hc := C2GlobalCarterQuadraticIntegral.actual_native_carter_closed_conservation
    P δ J hJ hδ haff base t base hb hclosed t htime
  have hR := (C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).2.2
    (δ t) (nativeVelocity P δ t)
  change (globalSigma P (δ t))^2*(radiusDifferential P (δ t) (nativeVelocity P δ t))^2=
    radialPotential P.M P.a (C2NativeNoetherConstants.massSquared P δ t)
      (C2NativeNoetherConstants.energy P δ t) (C2NativeNoetherConstants.axialMomentum P δ t)
      (nativeQReadout P δ t) (attachedRadius P (δ t)) at hR
  rw [hn.1,hn.2.1,hn.2.2,hc.2] at hR
  have hA := (C2GlobalNativeAngularPotential.actual_affine_angular_potential
    P δ J hJ hδ haff base t base hb hclosed t htime).2
  change (globalSigma P (δ t))^2*(latitudeDifferential P (δ t) (nativeVelocity P δ t))^2=
    polarPolynomial P.a (C2NativeNoetherConstants.massSquared P δ base)
      (C2NativeNoetherConstants.energy P δ base) (C2NativeNoetherConstants.axialMomentum P δ base)
      (nativeQReadout P δ base) (latitude P (δ t)) at hA
  constructor
  · rw [←hR]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · rw [←hA]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Public return 2. An actual finite strict-left ring CASE forces the
actual base-time Q to vanish. No derivative limit, eventual nonzero radius,
normalization, finite-Mino or endpoint-classification premise is supplied. -/
theorem actual_ring_limit_base_Q_zero
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base τ : ℝ) (hbase : base<τ) (hpre : Ico base τ⊆J)
    (hr : Tendsto (fun t => attachedRadius P (δ t)) (𝓝[<] τ) (𝓝 (0 : ℝ)))
    (hz : Tendsto (fun t => latitude P (δ t)) (𝓝[<] τ) (𝓝 (0 : ℝ))) :
    nativeQReadout P δ base=0 := by
  haveI : NeBot (𝓝[<] τ) := nhdsLT_neBot τ
  let μ := C2NativeNoetherConstants.massSquared P δ base
  let E := C2NativeNoetherConstants.energy P δ base
  let Φ := C2NativeNoetherConstants.axialMomentum P δ base
  let Q := nativeQReadout P δ base
  have hn : ∀ᶠ t in 𝓝[<] τ,
      0≤radialPotential P.M P.a μ E Φ Q (attachedRadius P (δ t)) ∧
      0≤polarPolynomial P.a μ E Φ Q (latitude P (δ t)) := by
    filter_upwards [Ioo_mem_nhdsLT hbase] with t ht
    exact actual_base_potentials_nonnegative P δ J hJ hδ haff base τ hpre t ⟨ht.1.le,ht.2⟩
  have hRlim := (radial_continuous P.M P.a μ E Φ Q).continuousAt.tendsto.comp hr
  have hPlim := (polar_continuous P.a μ E Φ Q).continuousAt.tendsto.comp hz
  have hR0 : 0≤ -(P.a^2)*Q := by
    simpa (config := {congrConsts := false}) only [radial_at_zero] using ge_of_tendsto hRlim (hn.mono fun t ht => ht.1)
  have hQge : 0≤Q := by
    simpa (config := {congrConsts := false}) only [polar_at_zero] using ge_of_tendsto hPlim (hn.mono fun t ht => ht.2)
  have hQle : Q≤0 := by
    by_contra h
    have hp : 0<P.a^2*Q := mul_pos (sq_pos_of_ne_zero P.ha) (lt_of_not_ge h)
    nlinarith only [hR0,hp]
  exact le_antisymm hQle hQge

private def radialBracket (M a μ E r : ℝ) : ℝ :=
  (E^2-μ)*r^2+2*M*μ*r-a^2*μ
private theorem radial_Lzero_factor (M a μ E r : ℝ) :
    radialPotential M a μ E (a*E) 0 r=r^2*radialBracket M a μ E r := by
  unfold radialPotential C2KerrHorizonTransition.Delta radialBracket
  ring
private theorem polar_Lzero_factor (a μ E z : ℝ) :
    polarPolynomial a μ E (a*E) 0 z= -a^2*z^2*(μ*(1-z^2)+E^2*z^2) := by
  unfold polarPolynomial
  ring

/-- Public return 3. Timelike ACTUAL base mass>0 plus the ring CASE
forces ACTUAL base L=Phi-aE !=0. The proof explicitly handles r identically
zero on an eventual tail, rather than assuming eventual nonzero r. -/
theorem actual_timelike_ring_limit_base_L_ne_zero
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base τ : ℝ) (hbase : base<τ) (hpre : Ico base τ⊆J)
    (hr : Tendsto (fun t => attachedRadius P (δ t)) (𝓝[<] τ) (𝓝 (0 : ℝ)))
    (hz : Tendsto (fun t => latitude P (δ t)) (𝓝[<] τ) (𝓝 (0 : ℝ)))
    (hμ : 0<C2NativeNoetherConstants.massSquared P δ base) :
    C2NativeNoetherConstants.axialMomentum P δ base-P.a*C2NativeNoetherConstants.energy P δ base≠0 := by
  haveI : NeBot (𝓝[<] τ) := nhdsLT_neBot τ
  let μ := C2NativeNoetherConstants.massSquared P δ base
  let E := C2NativeNoetherConstants.energy P δ base
  let Φ := C2NativeNoetherConstants.axialMomentum P δ base
  let Q := nativeQReadout P δ base
  have hQ : Q=0 := actual_ring_limit_base_Q_zero P δ J hJ hδ haff base τ hbase hpre hr hz
  have ha2 : 0<P.a^2 := sq_pos_of_ne_zero P.ha
  intro hL
  have hΦ : Φ=P.a*E := sub_eq_zero.mp hL
  have hn : ∀ᶠ t in 𝓝[<] τ,
      0≤radialPotential P.M P.a μ E Φ Q (attachedRadius P (δ t)) ∧
      0≤polarPolynomial P.a μ E Φ Q (latitude P (δ t)) := by
    filter_upwards [Ioo_mem_nhdsLT hbase] with t ht
    exact actual_base_potentials_nonnegative P δ J hJ hδ haff base τ hpre t ⟨ht.1.le,ht.2⟩
  have hBcont : Continuous (radialBracket P.M P.a μ E) := by unfold radialBracket; fun_prop
  have hBlim : Tendsto (fun t => radialBracket P.M P.a μ E (attachedRadius P (δ t)))
      (𝓝[<] τ) (𝓝 (-(P.a^2)*μ)) := by
    simpa (config := {congrConsts := false}) [radialBracket] using hBcont.continuousAt.tendsto.comp hr
  have hBnegative : -(P.a^2)*μ<0 := by nlinarith [mul_pos ha2 hμ]
  have hB : ∀ᶠ t in 𝓝[<] τ,radialBracket P.M P.a μ E (attachedRadius P (δ t))<0 :=
    Filter.Tendsto.eventually_lt_const hBnegative hBlim
  have hrzero : ∀ᶠ t in 𝓝[<] τ,attachedRadius P (δ t)=0 := by
    filter_upwards [hn,hB] with t ht hBt
    have hRt := ht.1
    rw [hQ,hΦ,radial_Lzero_factor] at hRt
    by_contra hrt
    have hprod := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hrt) hBt
    exact (not_lt_of_ge hRt) hprod
  have hsmall : ∀ᶠ t in 𝓝[<] τ,|latitude P (δ t)|<1 :=
    Filter.Tendsto.eventually_lt_const (by norm_num : |(0 : ℝ)|<1) hz.abs
  have hfalse : ∀ᶠ t in 𝓝[<] τ,False := by
    filter_upwards [hn,hrzero,hsmall] with t ht hrt hzt
    have hzne : latitude P (δ t)≠0 := by
      intro hzero
      have hSigma := actual_globalSigma_positive P (δ t)
      unfold globalSigma at hSigma
      rw [hrt,hzero] at hSigma
      norm_num at hSigma
    have hbounds := abs_lt.mp hzt
    have hqpos : 0<1-(latitude P (δ t))^2 := by
      have hp := mul_pos (sub_pos.mpr hbounds.2) (show 0<1+latitude P (δ t) by linarith [hbounds.1])
      nlinarith only [hp]
    have hpos : 0<P.a^2*(latitude P (δ t))^2*
        (μ*(1-(latitude P (δ t))^2)+E^2*(latitude P (δ t))^2) :=
      mul_pos (mul_pos ha2 (sq_pos_of_ne_zero hzne))
        (add_pos_of_pos_of_nonneg (mul_pos hμ hqpos)
          (mul_nonneg (sq_nonneg E) (sq_nonneg (latitude P (δ t)))))
    have hPt := ht.2
    rw [hQ,hΦ,polar_Lzero_factor] at hPt
    nlinarith only [hpos,hPt]
  obtain ⟨t,ht⟩ := hfalse.exists
  exact ht

end SixBirdsQGGR.Continuum.C2NativeRingEndpointConstants
end
