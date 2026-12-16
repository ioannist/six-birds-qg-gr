import SixBirdsQGGR.Continuum.NonrootNativeEndpoint
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
P5410, ORIGINAL V2.C2.FAMILY. SOURCE ONLY / UNCOMPILED / UNCOUNTED.
P5403 NonrootNativeEndpoint is an explicit PENDING SOURCE dependency;
root owns placement, compilation, exact imports and TYPE+VALUE axioms.
Only public P5403 retention/reconstruction APIs are imported. The actual
noncritical horizon endpoint is constructed on unchanged Attached P.
No retained tag, nonzero speed, bound or source endpoint is an input.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology IsManifold
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2NoncriticalHorizonEndpoint
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrAttachedHausdorff (attachedRadius)
open C2KerrAllChartLocalConnection C2KerrGlobalCurvatureTensor
open C2NativeNoetherConstants (nativeVelocity massSquared energy axialMomentum)
open C2GlobalCarterQuadraticIntegral (globalK globalQ nativeEnergy nativePhi nativeKReadout nativeQReadout angularVector)
open C2GlobalNativeRadialBounds (latitude globalSigma radiusDifferential nativeMass)

variable (P : C2KerrCornerAttachment.Parameters)

private theorem horizon_positive (inner : Bool) : 0<rootRadius P inner := by
  have hp := C2KerrTarget.horizon_radius_positive P.M P.a P.hM P.ha P.hsub
  cases inner
  · exact hp.2
  · exact hp.1

private theorem horizon_delta (inner : Bool) : Delta P.M P.a (rootRadius P inner)=0 := by
  rw [Delta_factor P.M P.a _ P.hsub]
  cases inner
  · change (rp P.M P.a-rp P.M P.a)*(rp P.M P.a-rm P.M P.a)=0
    ring
  · change (rm P.M P.a-rp P.M P.a)*(rm P.M P.a-rm P.M P.a)=0
    ring

private theorem horizons_distinct (inner : Bool) : rootRadius P inner≠rootRadius P (!inner) := by
  have ho := C2KerrTarget.horizon_radii_distinct P.M P.a P.hsub
  cases inner
  · change rp P.M P.a≠rm P.M P.a
    exact ne_of_gt ho
  · change rm P.M P.a≠rp P.M P.a
    exact ne_of_lt ho

private theorem radius_derivative (δ : ℝ → Attached P) (t : ℝ)
    (hδ : MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel δ t) :
    HasDerivAt (attachedRadius P ∘ δ) (radiusDifferential P (δ t) (nativeVelocity P δ t)) t := by
  have hr : MDifferentiableAt ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) (δ t) :=
    (C2KerrAttachedRadius.attachedRadius_analytic P).contMDiffAt.mdifferentiableAt (by norm_num)
  have hd := (hr.hasMFDerivAt.comp t hδ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  dsimp only [radiusDifferential,nativeVelocity] at hd ⊢
  simpa (config := {congrConsts := false}) only [Function.comp_def,ContinuousLinearMap.comp_apply] using hd

private theorem base_constants
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base tau : ℝ) (hpre : Ico base tau⊆J) :
    ∀ t∈Ico base tau,massSquared P δ t=massSquared P δ base ∧ energy P δ t=energy P δ base ∧
      axialMomentum P δ t=axialMomentum P δ base ∧ nativeKReadout P δ t=nativeKReadout P δ base ∧
      nativeQReadout P δ t=nativeQReadout P δ base := by
  intro t ht
  have hclosed : Icc base t⊆J := fun u hu => hpre ⟨hu.1,lt_of_le_of_lt hu.2 ht.2⟩
  have hn := (C2NativeNoetherConstants.actual_native_constants_conserved P δ J hJ hδ haff).2
    base t base (left_mem_Icc.mpr ht.1) hclosed t (right_mem_Icc.mpr ht.1)
  have hk := C2GlobalCarterQuadraticIntegral.actual_native_carter_closed_conservation
    P δ J hJ hδ haff base t base (left_mem_Icc.mpr ht.1) hclosed t (right_mem_Icc.mpr ht.1)
  exact ⟨hn.1,hn.2.1,hn.2.2,hk.1,hk.2⟩

private theorem strictMono_lt_left_limit (f : ℝ → ℝ) (l tau h : ℝ)
    (hmono : StrictMonoOn f (Ico l tau))
    (hlim : Tendsto f (𝓝[<] tau) (𝓝 h)) : ∀ t∈Ico l tau,f t<h := by
  intro t ht
  let u := (t+tau)/2
  have htu : t<u := by dsimp only [u]; linarith [ht.2]
  have hut : u<tau := by dsimp only [u]; linarith [ht.2]
  have hu : u∈Ico l tau := ⟨le_trans ht.1 htu.le,hut⟩
  have hule : f u≤h := by
    apply ge_of_tendsto hlim
    filter_upwards [Ico_mem_nhdsLT hut] with v hv
    exact hmono.monotoneOn hu ⟨le_trans hu.1 hv.1,hv.2⟩ hv.1
  exact (hmono ht hu htu).trans_le hule

/- The continuous ordinary derivative cannot switch sign through a
strictly positive squared-speed tail. The nonzero signed limit and
noncontact conclusion are earned, not horizon regularity premises. -/
private theorem signed_derivative_limit_no_contact
    (f : ℝ → ℝ) (J : Set ℝ) (hJ : IsOpen J) (hf : ContDiffOn ℝ 2 f J)
    (base tau h k : ℝ) (hbt : base<tau) (hk : 0<k) (hpre : Ico base tau⊆J)
    (hlim : Tendsto f (𝓝[<] tau) (𝓝 h))
    (hsq : Tendsto (fun t => (deriv f t)^2) (𝓝[<] tau) (𝓝 (k^2))) :
    ∃ l : ℝ,base≤l ∧ l<tau ∧ ∃ dStar : ℝ,dStar≠0 ∧ dStar^2=k^2 ∧
      Tendsto (deriv f) (𝓝[<] tau) (𝓝 dStar) ∧ ∀ t∈Ico l tau,f t≠h := by
  have hs : ∀ᶠ t in 𝓝[<] tau,0<(deriv f t)^2 :=
    hsq.eventually (Ioi_mem_nhds (sq_pos_of_pos hk))
  obtain ⟨b,hb,hbS⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hs
  let l := max base b
  have hlt : l<tau := max_lt hbt hb
  have hsub : Ico l tau⊆J := fun t ht => hpre ⟨le_trans (le_max_left _ _) ht.1,ht.2⟩
  have hdc : ContinuousOn (deriv f) (Ico l tau) :=
    (hf.continuousOn_deriv_of_isOpen hJ (by norm_num)).mono hsub
  have hne : ∀ t∈Ico l tau,deriv f t≠0 := by
    intro t ht hd
    have hpos := hbS ⟨le_trans (le_max_right _ _) ht.1,ht.2⟩
    change 0<(deriv f t)^2 at hpos
    rw [hd] at hpos
    norm_num at hpos
  have habs : Tendsto (fun t => |deriv f t|) (𝓝[<] tau) (𝓝 k) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    have hmap : Tendsto (fun t => |deriv f t|) (𝓝[<] tau) (𝓝 (Real.sqrt (k^2))) :=
      hsqrt.congr' (Filter.Eventually.of_forall (fun t => Real.sqrt_sq_eq_abs (deriv f t)))
    rw [Real.sqrt_sq_eq_abs,abs_of_pos hk] at hmap
    exact hmap
  rcases isPreconnected_Ico.mapsTo_Ioi_or_Iio hdc hne with hpos | hneg
  · have hmono : StrictMonoOn f (Ico l tau) :=
      strictMonoOn_of_deriv_pos (convex_Ico l tau) (hf.continuousOn.mono hsub)
        (fun t ht => hpos (interior_subset ht))
    refine ⟨l,le_max_left _ _,hlt,k,ne_of_gt hk,rfl,?_,?_⟩
    · apply habs.congr'
      filter_upwards [Ico_mem_nhdsLT hlt] with t ht
      exact abs_of_pos (hpos ht)
    · exact fun t ht => ne_of_lt (strictMono_lt_left_limit f l tau h hmono hlim t ht)
  · have hanti : StrictMonoOn (fun t => -f t) (Ico l tau) := by
      have ha : StrictAntiOn f (Ico l tau) :=
        strictAntiOn_of_deriv_neg (convex_Ico l tau) (hf.continuousOn.mono hsub)
          (fun t ht => hneg (interior_subset ht))
      intro s hs t ht hst
      exact neg_lt_neg (ha hs ht hst)
    refine ⟨l,le_max_left _ _,hlt,-k,neg_ne_zero.mpr (ne_of_gt hk),by ring,?_,?_⟩
    · apply habs.neg.congr'
      filter_upwards [Ico_mem_nhdsLT hlt] with t ht
      rw [abs_of_neg (hneg ht),neg_neg]
    · intro t ht he
      have hn := strictMono_lt_left_limit (fun u => -f u) l tau (-h) hanti hlim.neg t ht
      change -f t< -h at hn
      rw [he] at hn
      exact lt_irrefl _ hn

/-- Return 1. Actual noncritical horizon applicability earns the finite
signed radial-speed limit, exclusion of BOTH root levels, an actual fixed
integer/sheet EF tail, and positive Sigma/conjugate-denominator margins.
The selected EF sign is constructed from the actual signed speed limit.
Both physical roots, every old label and every sphere pole are retained. -/
theorem actual_noncritical_horizon_retained_tail
    (inner : Bool) (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base tau zStar : ℝ) (hbt : base<tau) (hpre : Ico base tau⊆J)
    (hr : Tendsto (attachedRadius P ∘ δ) (𝓝[<] tau) (𝓝 (rootRadius P inner)))
    (hz : Tendsto (fun t => latitude P (δ t)) (𝓝[<] tau) (𝓝 zStar))
    (hcritical : energy P δ base-P.a/((rootRadius P inner)^2+P.a^2)*axialMomentum P δ base≠0) :
    ∃ t0 : ℝ,base≤t0 ∧ t0<tau ∧ ∃ incoming : Bool,∃ sheet : Sheet,∃ c R Br : ℝ,
      0<c ∧ 0<R ∧ 0<Br ∧ ∃ dStar : ℝ,dStar≠0 ∧
      Tendsto (deriv (attachedRadius P ∘ δ)) (𝓝[<] tau) (𝓝 dStar) ∧
      ∀ t∈Ico t0 tau,δ t∈(parameter P (.ef (incoming,sheet))).target ∧
        c≤globalSigma P (δ t) ∧
        c≤ |((attachedRadius P (δ t))^2+P.a^2)*energy P δ base-P.a*axialMomentum P δ base-
          chartSign (incoming,sheet)*globalSigma P (δ t)*deriv (attachedRadius P ∘ δ) t| ∧
        |attachedRadius P (δ t)|≤R ∧ |deriv (attachedRadius P ∘ δ) t|≤Br ∧
        attachedRadius P (δ t)≠rp P.M P.a ∧ attachedRadius P (δ t)≠rm P.M P.a := by
  let h := rootRadius P inner
  let f := attachedRadius P ∘ δ
  let S := fun t => globalSigma P (δ t)
  let SS := h^2+P.a^2*zStar^2
  let μ := massSquared P δ base
  let E := energy P δ base
  let Φ := axialMomentum P δ base
  let Q := nativeQReadout P δ base
  let H := (h^2+P.a^2)*E-P.a*Φ
  have hh : 0<h := horizon_positive P inner
  have hSS : 0<SS := by dsimp only [SS]; positivity
  have hha : h^2+P.a^2≠0 := ne_of_gt (by positivity : 0<h^2+P.a^2)
  have hH : H≠0 := by
    have heq : H=(h^2+P.a^2)*(E-P.a/(h^2+P.a^2)*Φ) := by
      dsimp only [H]
      field_simp [hha] <;> ring
    rw [heq]
    exact mul_ne_zero hha hcritical
  have hSl : Tendsto S (𝓝[<] tau) (𝓝 SS) := (hr.pow 2).add (tendsto_const_nhds.mul (hz.pow 2))
  have hPl : Tendsto (fun t => C2KerrSeparatedPotentials.radialPotential P.M P.a μ E Φ Q (f t))
      (𝓝[<] tau) (𝓝 (H^2)) := by
    have hpcont : Continuous (C2KerrSeparatedPotentials.radialPotential P.M P.a μ E Φ Q) := by
      unfold C2KerrSeparatedPotentials.radialPotential Delta
      fun_prop
    have hp := hpcont.continuousAt.tendsto.comp hr
    have hval : C2KerrSeparatedPotentials.radialPotential P.M P.a μ E Φ Q h=H^2 := by
      unfold C2KerrSeparatedPotentials.radialPotential
      rw [horizon_delta P inner]
      dsimp only [H]
      ring
    change Tendsto (fun t => C2KerrSeparatedPotentials.radialPotential P.M P.a μ E Φ Q (f t))
      (𝓝[<] tau) (𝓝 (C2KerrSeparatedPotentials.radialPotential P.M P.a μ E Φ Q h)) at hp
    rw [hval] at hp
    exact hp
  have hRadC2 : ContDiffOn ℝ 2 f J :=
    (((C2KerrAttachedRadius.attachedRadius_analytic P).of_le (by simp)).comp_contMDiffOn hδ).contDiffOn
  have hconst := base_constants P δ J hJ hδ haff base tau hpre
  have hquad : ∀ t∈Ico base tau,(S t)^2*(deriv f t)^2=
      C2KerrSeparatedPotentials.radialPotential P.M P.a μ E Φ Q (f t) := by
    intro t ht
    have hδt := (hδ.contMDiffAt (hJ.mem_nhds (hpre ht))).mdifferentiableAt (by norm_num)
    have hd := (radius_derivative P δ t hδt).deriv
    have hq := (C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).2.2
      (δ t) (nativeVelocity P δ t)
    have hc := hconst t ht
    change (S t)^2*(radiusDifferential P (δ t) (nativeVelocity P δ t))^2=
      C2KerrSeparatedPotentials.radialPotential P.M P.a (massSquared P δ t) (energy P δ t)
        (axialMomentum P δ t) (nativeQReadout P δ t) (f t) at hq
    rw [hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.2,←hd] at hq
    exact hq
  let k := |H|/SS
  have hk : 0<k := div_pos (abs_pos.mpr hH) hSS
  have hdsq : Tendsto (fun t => (deriv f t)^2) (𝓝[<] tau) (𝓝 (k^2)) := by
    have hdiv := hPl.div (hSl.pow 2) (pow_ne_zero 2 (ne_of_gt hSS))
    have heq : (fun t => C2KerrSeparatedPotentials.radialPotential P.M P.a μ E Φ Q (f t)/(S t)^2)
        =ᶠ[𝓝[<] tau] (fun t => (deriv f t)^2) := by
      filter_upwards [Ico_mem_nhdsLT hbt,hSl.eventually (Ioi_mem_nhds hSS)] with t ht hst
      apply (div_eq_iff (pow_ne_zero 2 (ne_of_gt hst))).mpr
      nlinarith [hquad t ht]
    have hv : H^2/SS^2=k^2 := by dsimp only [k]; rw [div_pow,sq_abs]
    simpa (config := {congrConsts := false}) only [hv] using hdiv.congr' heq
  obtain ⟨l,hbl,hlt,dStar,hd0,hdsqStar,hdlim,havoid⟩ :=
    signed_derivative_limit_no_contact f J hJ hRadC2 base tau h k hbt hk hpre hr hdsq
  have hprod : (SS*dStar)^2=H^2 := by
    dsimp only [k] at hdsqStar
    field_simp [ne_of_gt hSS] at hdsqStar
    nlinarith [sq_abs H]
  have hsign : ∃ incoming : Bool,chartSign (incoming,(0,false))*SS*dStar= -H := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod with he | he
    · refine ⟨false,?_⟩
      norm_num only [chartSign,Bool.false_eq_true,if_false]
      nlinarith
    · refine ⟨true,?_⟩
      norm_num only [chartSign,if_true,one_mul]
      exact he
  obtain ⟨incoming,hsign⟩ := hsign
  let D := fun t => ((f t)^2+P.a^2)*E-P.a*Φ-
    chartSign (incoming,(0,false))*S t*deriv f t
  have hDl : Tendsto D (𝓝[<] tau) (𝓝 (2*H)) := by
    have hpoly : Tendsto (fun t => ((f t)^2+P.a^2)*E-P.a*Φ) (𝓝[<] tau) (𝓝 H) := by
      exact (((hr.pow 2).add tendsto_const_nhds).mul tendsto_const_nhds).sub tendsto_const_nhds
    have hd := hpoly.sub ((hSl.const_mul (chartSign (incoming,(0,false)))).mul hdlim)
    convert hd using 1 <;> rw [hsign] <;> ring
  have hOther : ∀ᶠ t in 𝓝[<] tau,f t≠rootRadius P (!inner) :=
    hr.eventually (isOpen_compl_singleton.mem_nhds (horizons_distinct P inner))
  let c := min (SS/2) |H|
  have hc : 0<c := lt_min (by linarith) (abs_pos.mpr hH)
  have hcS : c<SS := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hcD : c< |2*H| := by
    have hhabs := abs_pos.mpr hH
    have hm := min_le_right (SS/2) |H|
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hevent : ∀ᶠ t in 𝓝[<] tau,c<S t ∧ c< |D t| ∧ |f t|< |h|+1 ∧
      |deriv f t|< |dStar|+1 ∧ f t≠rootRadius P (!inner) := by
    filter_upwards [hSl.eventually (Ioi_mem_nhds hcS),hDl.abs.eventually (Ioi_mem_nhds hcD),
      hr.abs.eventually (Iio_mem_nhds (show |h|< |h|+1 by linarith)),
      hdlim.abs.eventually (Iio_mem_nhds (show |dStar|< |dStar|+1 by linarith)),hOther] with t hs hd hr' hdr ho
    exact ⟨hs,hd,hr',hdr,ho⟩
  obtain ⟨b,hb,hbT⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hevent
  let t0 := max l b
  have ht0 : t0<tau := max_lt hlt hb
  have hsub : Ico t0 tau⊆Ico l tau := fun t ht => ⟨le_trans (le_max_left _ _) ht.1,ht.2⟩
  have ht : ∀ t∈Ico t0 tau,c<S t ∧ c< |D t| ∧ |f t|< |h|+1 ∧
      |deriv f t|< |dStar|+1 ∧ f t≠rootRadius P (!inner) :=
    fun t ht => hbT ⟨le_trans (le_max_right _ _) ht.1,ht.2⟩
  have hroots : ∀ t∈Ico t0 tau,attachedRadius P (δ t)≠rp P.M P.a ∧ attachedRadius P (δ t)≠rm P.M P.a := by
    intro t htt
    have hsel := havoid t (hsub htt)
    have hother := (ht t htt).2.2.2.2
    cases inner
    · exact ⟨hsel,hother⟩
    · exact ⟨hother,hsel⟩
  obtain ⟨sheet,hsheet⟩ := C2NonrootNativeEndpoint.actual_connected_nonroot_ef_retention
    P δ (Ico t0 tau) (isConnected_Ico ht0)
      (hδ.continuousOn.mono (fun t htt => hpre ⟨le_trans hbl (hsub htt).1,htt.2⟩)) hroots incoming
  refine ⟨t0,le_trans hbl (le_max_left _ _),ht0,incoming,sheet,c,|h|+1,|dStar|+1,
    hc,by positivity,by positivity,dStar,hd0,hdlim,?_⟩
  intro t htt
  exact ⟨hsheet t htt,(ht t htt).1.le,(ht t htt).2.1.le,(ht t htt).2.2.1.le,
    (ht t htt).2.2.2.1.le,(hroots t htt).1,(hroots t htt).2⟩

private theorem fiber_momentum_identity (c : Chart) (x : Space)
    (hx : x∈regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P)) (X : Fiber x) :
    Delta P.M P.a (x.1 1)*(X.1 0-P.a*axial x.2 X.2)=
      ((x.1 1)^2+P.a^2)*(-signedKerr (chartSign c) P.M P.a x X (angles 1 0,0))-
        P.a*signedKerr (chartSign c) P.M P.a x X (0,axialVector x.2)+
        chartSign c*rhoSq P.a x*X.1 1 := by
  let S := rhoSq P.a x
  let H := kerrH P.M P.a x
  let A := X.1 0-P.a*axial x.2 X.2
  let k := (x.1 1)^2+P.a^2
  have hsum : S+P.a^2*q x.2=k := by dsimp only [S,k,rhoSq]; rw [q_eq]; ring
  have hSH : S*H=2*P.M*x.1 1 := by
    dsimp only [S,H,kerrH]
    field_simp [ne_of_gt (show 0<rhoSq P.a x from hx)] <;> ring
  have hD : Delta P.M P.a (x.1 1)=k-S*H := by rw [hSH]; dsimp only [k,Delta]; ring
  have hE : -signedKerr (chartSign c) P.M P.a x X (angles 1 0,0)=
      X.1 0-H*A-chartSign c*X.1 1 := by
    dsimp only [signedKerr,H,A]
    simp (config := {congrConsts := false}) [angles,map_zero,C2GlobalSphere.round]
    ring
  have hPhi : signedKerr (chartSign c) P.M P.a x X (0,axialVector x.2)=
      -P.a*q x.2*(H*A+chartSign c*X.1 1)+k*axial x.2 X.2 := by
    have hr : C2GlobalSphere.round x.2 X.2 (axialVector x.2)=axial x.2 X.2 := by
      rw [round_symmetric,round_axialVector]
    dsimp only [signedKerr]
    rw [hr,axial_axialVector]
    rw [←hsum]
    dsimp only [S,H,A]
    simp (config := {congrConsts := false}) only [PiLp.zero_apply]
    ring
  change Delta P.M P.a (x.1 1)*A=k*(-signedKerr (chartSign c) P.M P.a x X (angles 1 0,0))-
    P.a*signedKerr (chartSign c) P.M P.a x X (0,axialVector x.2)+chartSign c*S*X.1 1
  rw [hE,hPhi,hD,←hsum]
  dsimp only [A]
  ring

/-- Return 2. Actual full-native EF conjugate cancellation. The actual
radial square and both actual Noether generators earn the rational return
A=(mu*r^2+K)/(P-s*Sigma*dr). Its denominator is the one whose margin Return 1
earns, not Delta. No supplied separated law, speed or first integral is used.
Both EF signs/full sphere/all labels and all nonroot signed radii remain. -/
theorem actual_native_ef_conjugate_cancellation (c : Chart) (x : Space)
    (hx : x∈(parameter P (.ef c)).source) (Y : Native x)
    (hd : Delta P.M P.a (x.1 1)≠0)
    (hden : ((x.1 1)^2+P.a^2)*nativeEnergy P (parameter P (.ef c) x)
        (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)-
      P.a*nativePhi P (parameter P (.ef c) x)
        (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)-
      chartSign c*rhoSq P.a x*(actualProductTangentEquiv x Y).1 1≠0) :
    let X := actualProductTangentEquiv x Y
    let V := mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y
    X.1 0-P.a*axial x.2 X.2=
      (nativeMass P (parameter P (.ef c) x) V*(x.1 1)^2+
        globalK P (parameter P (.ef c) x) V V)/
      (((x.1 1)^2+P.a^2)*nativeEnergy P (parameter P (.ef c) x) V-
        P.a*nativePhi P (parameter P (.ef c) x) V-
        chartSign c*rhoSq P.a x*X.1 1) := by
  dsimp only
  let X := actualProductTangentEquiv x Y
  let z := parameter P (.ef c) x
  let V := mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y
  let S := rhoSq P.a x
  let A := X.1 0-P.a*axial x.2 X.2
  let μ := nativeMass P z V
  let E := nativeEnergy P z V
  let Φ := nativePhi P z V
  let K := globalK P z V V
  let H := ((x.1 1)^2+P.a^2)*E-P.a*Φ
  have hreg : x∈regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P) := by
    rwa [parameter_source] at hx
  have he : E= -signedKerr (chartSign c) P.M P.a x X (angles 1 0,0) := by
    dsimp only [E,nativeEnergy,z,V]
    rw [C2KerrAttachedTimeFlow.generator_oldEF P c x hreg,oldEF_metric_return P c x hreg,
      LinearEquiv.apply_symm_apply]
  have hPhi : Φ=signedKerr (chartSign c) P.M P.a x X (0,axialVector x.2) := by
    dsimp only [Φ,nativePhi,z,V]
    rw [(C2KerrAttachedAxialRotation.rotation_generator_return P).1 (.ef c) x hx,
      oldEF_metric_return P c x hreg]
    dsimp only [C2KerrAttachedAxialRotation.localGenerator,X]
    simp (config := {congrConsts := false}) only [LinearEquiv.apply_symm_apply]
  have hlin : Delta P.M P.a (x.1 1)*A=H+chartSign c*S*X.1 1 := by
    dsimp only [H]
    rw [he,hPhi]
    exact fiber_momentum_identity P c x hreg X
  have hrad := (C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).2.2 z V
  dsimp only [z,V] at hrad
  rw [(C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).1 (.ef c) x hx] at hrad
  unfold radiusDifferential at hrad
  rw [C2KerrAttachedRadius.old_radius_mfderiv P c x hreg Y,
    C2KerrAttachedRadius.radius_parameter_return P (.ef c) x hx] at hrad
  change S^2*(X.1 1)^2=C2KerrSeparatedPotentials.radialPotential P.M P.a μ E Φ
    (K-(Φ-P.a*E)*(Φ-P.a*E)) (x.1 1) at hrad
  have hrad' : S^2*(X.1 1)^2=H^2-Delta P.M P.a (x.1 1)*(μ*(x.1 1)^2+K) := by
    rw [hrad]
    dsimp only [C2KerrSeparatedPotentials.radialPotential,H]
    ring
  have hfac : (H+chartSign c*S*X.1 1)*(H-chartSign c*S*X.1 1)=
      Delta P.M P.a (x.1 1)*(μ*(x.1 1)^2+K) := by
    calc
      _ = H^2-(chartSign c)^2*S^2*(X.1 1)^2 := by ring
      _ = H^2-S^2*(X.1 1)^2 := by rw [chartSign_square]; ring
      _ = _ := by linarith
  change A=(μ*(x.1 1)^2+K)/(H-chartSign c*S*X.1 1)
  apply (eq_div_iff hden).mpr
  apply mul_left_cancel₀ hd
  calc
    Delta P.M P.a (x.1 1)*(A*(H-chartSign c*S*X.1 1))=
      (Delta P.M P.a (x.1 1)*A)*(H-chartSign c*S*X.1 1) := by ring
    _ = (H+chartSign c*S*X.1 1)*(H-chartSign c*S*X.1 1) := by rw [hlin]
    _ = _ := hfac

private theorem axial_norm_bounds (p : Sphere) :
    ‖axialVector p‖≤1 ∧ ∀ w : Tangent p,|axial p w|≤‖w‖ := by
  have hξ : ‖axialVector p‖^2=q p := by
    rw [←real_inner_self_eq_norm_sq]
    exact (round_axialVector p (axialVector p)).trans (axial_axialVector p)
  have hq : q p≤1 := by rw [q_eq]; nlinarith [sq_nonneg ((p:E3) 2)]
  have hn : ‖axialVector p‖≤1 := by
    apply (sq_le_sq₀ (norm_nonneg (axialVector p)) (by norm_num : (0:ℝ)≤1)).mp
    nlinarith
  refine ⟨hn,fun w => ?_⟩
  calc
    |axial p w|=|inner ℝ (axialVector p:E3) (w:E3)| := by rw [←round_axialVector]; rfl
    _ ≤ ‖axialVector p‖*‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ 1*‖w‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg w)
    _ = ‖w‖ := one_mul _

/- No Delta divisor: the only time-like combination bound is on actual A,
which the public horizon endpoint earns by conjugate cancellation. -/
private theorem bounded_A_fiber_speed
    (c0 Br Ba Kb Mb : ℝ) (hc0 : 0<c0) (hBr : 0≤Br) (hBa : 0≤Ba)
    (hKb : 0≤Kb) (hMb : 0≤Mb)
    (c : Chart) (x : Space) (hx : x∈(parameter P (.ef c)).source) (Y : Native x)
    (hSlo : c0≤rhoSq P.a x)
    (hr : |(actualProductTangentEquiv x Y).1 1|≤Br)
    (ha : |(actualProductTangentEquiv x Y).1 0-P.a*axial x.2 (actualProductTangentEquiv x Y).2|≤Ba)
    (hk : |globalK P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)|≤Kb)
    (hm : |metric P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)|≤Mb) :
    let Bw := Kb+P.a^2*Mb+1
    let Bs := (Bw+|P.a| *Ba)/c0
    ‖fiberEmbed x (actualProductTangentEquiv x Y)‖≤Ba+|P.a| *Bs+Br+Bs := by
  let X := actualProductTangentEquiv x Y
  let S := rhoSq P.a x
  let A := X.1 0-P.a*axial x.2 X.2
  let W := angularVector P.a S x X (-P.a*X.1 0)
  let Bw := Kb+P.a^2*Mb+1
  let Bs := (Bw+|P.a| *Ba)/c0
  have hBw : 0≤Bw := by dsimp only [Bw]; positivity
  have hBs : 0≤Bs := by dsimp only [Bs]; positivity
  have hS : 0<S := lt_of_lt_of_le hc0 hSlo
  have hid := C2NonrootNativeEndpoint.actual_native_ef_pole_free_reconstruction P c x hx Y
  have hK := hid.2.1
  have hW := hid.2.2
  change C2GlobalSphere.round x.2 W W=globalK P (parameter P (.ef c) x)
    (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)
    (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)+
    P.a^2*(x.2:E3) 2^2*metric P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y) at hK
  change S • X.2=W+(P.a*A) • axialVector x.2 at hW
  have hz2 : (x.2:E3) 2^2≤1 := by
    have hp := pole_inner x.2
    rw [inner_coordinates] at hp
    nlinarith [sq_nonneg ((x.2:E3) 0),sq_nonneg ((x.2:E3) 1)]
  have hcoef : 0≤P.a^2*(x.2:E3) 2^2 := by positivity
  have hcoef' : P.a^2*(x.2:E3) 2^2≤P.a^2 := by
    simpa (config := {congrConsts := false}) only [mul_one] using mul_le_mul_of_nonneg_left hz2 (sq_nonneg P.a)
  have hw2 : ‖W‖^2≤Kb+P.a^2*Mb := by
    rw [←real_inner_self_eq_norm_sq]
    change C2GlobalSphere.round x.2 W W≤_
    rw [hK]
    exact add_le_add ((le_abs_self _).trans hk)
      ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) hcoef).trans
        (mul_le_mul_of_nonneg_right hcoef' hMb))
  have hw : ‖W‖≤Bw := by
    have hnon : 0≤Kb+P.a^2*Mb := by positivity
    apply (sq_le_sq₀ (norm_nonneg W) hBw).mp
    dsimp only [Bw]
    nlinarith only [hw2,hnon,sq_nonneg (Kb+P.a^2*Mb)]
  have hξ := axial_norm_bounds x.2
  have hsProd : S*‖X.2‖≤Bw+|P.a| *Ba := by
    calc
      S*‖X.2‖=‖S • X.2‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hS]
      _ = ‖W+(P.a*A) • axialVector x.2‖ := congrArg norm hW
      _ ≤ ‖W‖+‖(P.a*A) • axialVector x.2‖ := norm_add_le _ _
      _ ≤ Bw+|P.a| *Ba := by
        rw [norm_smul,Real.norm_eq_abs,abs_mul]
        apply add_le_add hw
        calc
          |P.a| *|A| *‖axialVector x.2‖ ≤ |P.a| *|A| *1 :=
            mul_le_mul_of_nonneg_left hξ.1 (mul_nonneg (abs_nonneg P.a) (abs_nonneg A))
          _ ≤ |P.a| *Ba := by
            simpa (config := {congrConsts := false}) only [mul_one] using
              mul_le_mul_of_nonneg_left ha (abs_nonneg P.a)
  have hs : ‖X.2‖≤Bs := by
    apply (le_div_iff₀ hc0).mpr
    calc
      ‖X.2‖*c0=c0*‖X.2‖ := mul_comm _ _
      _ ≤ S*‖X.2‖ := mul_le_mul_of_nonneg_right hSlo (norm_nonneg X.2)
      _ ≤ Bw+|P.a| *Ba := hsProd
  have hu : |X.1 0|≤Ba+|P.a| *Bs := by
    have heq : X.1 0=A+P.a*axial x.2 X.2 := by dsimp only [A]; ring
    rw [heq]
    calc
      |A+P.a*axial x.2 X.2|≤ |A|+|P.a*axial x.2 X.2| := abs_add_le _ _
      _ ≤ Ba+|P.a| *Bs := by
        rw [abs_mul]
        exact add_le_add ha
          (mul_le_mul_of_nonneg_left ((hξ.2 X.2).trans hs) (abs_nonneg P.a))
  have he2 : ‖X.1‖^2=(X.1 0)^2+(X.1 1)^2 := by simp (config := {congrConsts := false}) [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  have hE2 : ‖X.1‖≤ |X.1 0|+|X.1 1| := by
    apply (sq_le_sq₀ (norm_nonneg X.1) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
    nlinarith only [he2,sq_abs (X.1 0),sq_abs (X.1 1),
      mul_nonneg (abs_nonneg (X.1 0)) (abs_nonneg (X.1 1))]
  change max ‖X.1‖ ‖(X.2:E3)‖≤Ba+|P.a| *Bs+Br+Bs
  exact max_le (by linarith only [hE2,hu,hr,hBs])
    (by change ‖X.2‖≤_; linarith only [hs,hBa,hBr,mul_nonneg (abs_nonneg P.a) hBs])

private theorem ef_inverse_push (c : Chart) (δ : ℝ → Attached P) (t : ℝ)
    (ht : δ t∈(parameter P (.ef c)).target)
    (hδ : MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel δ t) :
    let q := (parameter P (.ef c)).symm ∘ δ
    mfderiv ProductModel ProductModel (parameter P (.ef c)) (q t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel q t 1)=nativeVelocity P δ t := by
  dsimp only
  let e := parameter P (.ef c)
  let q := e.symm ∘ δ
  have hx : q t∈e.source := e.map_target ht
  have hqd : MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel q t :=
    ((parameter_inverse_analyticAt P (.ef c) (δ t) ht).mdifferentiableAt (by simp)).comp t hδ
  have heq : e ∘ q=ᶠ[𝓝 t] δ := by
    filter_upwards [hδ.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht)] with u hu
    exact e.right_inv hu
  rw [←mfderiv_comp_apply t
    ((parameter_analyticAt P (.ef c) (q t) hx).mdifferentiableAt (by simp)) hqd,heq.mfderiv_eq]
  rfl

private theorem lipschitz_left_limit {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    (f : ℝ → F) (l tau : ℝ) (hlt : l<tau) (D : NNReal)
    (hf : LipschitzOnWith D f (Ico l tau)) : ∃ y : F,Tendsto f (𝓝[<] tau) (𝓝 y) := by
  have hS : Ico l tau∈𝓝[<] tau := Ico_mem_nhdsLT hlt
  have hC : Cauchy (𝓝[<] tau) := cauchy_nhds.mono nhdsWithin_le_nhds
  have hprod : (𝓝[<] tau) ×ˢ (𝓝[<] tau)≤𝓟 (Ico l tau ×ˢ Ico l tau) := by
    rw [←Filter.prod_principal_principal]
    exact Filter.prod_mono (Filter.le_principal_iff.mpr hS) (Filter.le_principal_iff.mpr hS)
  apply cauchy_map_iff_exists_tendsto.mp
  exact cauchy_map_iff'.mpr (hf.uniformContinuousOn.mono_left (le_inf hC.2 hprod))

/- Reusable actual derivative-to-position bridge. Its analytic/speed inputs
are explicitly EARNED in the concrete endpoint below, never supplied there.
No completion/properness/velocity-endpoint assumption about Attached is used. -/
private theorem ef_position_of_fiber_speed
    (c : Chart) (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (l tau SS D : ℝ) (hlt : l<tau) (hSS : 0<SS) (hD : 0≤D) (hsub : Ico l tau⊆J)
    (hret : ∀ t∈Ico l tau,δ t∈(parameter P (.ef c)).target)
    (hsigma : Tendsto (fun t => globalSigma P (δ t)) (𝓝[<] tau) (𝓝 SS))
    (hspeed : ∀ t∈Ico l tau,
      let q := (parameter P (.ef c)).symm ∘ δ
      ‖fiberEmbed (q t) (actualProductTangentEquiv (q t) (mfderiv 𝓘(ℝ,ℝ) ProductModel q t 1))‖≤D) :
    ∃ z : Attached P,Tendsto δ (𝓝[<] tau) (𝓝 z) := by
  let e := parameter P (.ef c)
  let q := e.symm ∘ δ
  let f := nativeEmbed ∘ q
  let v : ℝ → Ambient := fun t => fiberEmbed (q t)
    (actualProductTangentEquiv (q t) (mfderiv 𝓘(ℝ,ℝ) ProductModel q t 1))
  have hsource : ∀ t∈Ico l tau,q t∈e.source := fun t ht => e.map_target (hret t ht)
  have hpoint : ∀ t∈Ico l tau,e (q t)=δ t := fun t ht => e.right_inv (hret t ht)
  have hqd : ∀ t∈Ico l tau,MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel q t := by
    intro t ht
    exact ((parameter_inverse_analyticAt P (.ef c) (δ t) (hret t ht)).mdifferentiableAt (by simp)).comp t
      ((hδ.contMDiffAt (hJ.mem_nhds (hsub ht))).mdifferentiableAt (by norm_num))
  have hfd : ∀ t∈Ico l tau,HasDerivAt f (v t) t := by
    intro t ht
    have hd := ((nativeEmbed_hasMFDerivAt (q t)).comp t (hqd t ht).hasMFDerivAt).hasFDerivAt.hasDerivAt
    change HasDerivAt (nativeEmbed ∘ q)
      (nativeEmbedDerivative (q t) (mfderiv 𝓘(ℝ,ℝ) ProductModel q t 1)) t at hd
    exact hd.congr_deriv (by rfl)
  have hLip : LipschitzOnWith ⟨D,hD⟩ f (Ico l tau) :=
    (convex_Ico l tau).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hfd t ht).hasDerivWithinAt) (fun t ht => hspeed t ht)
  obtain ⟨y,hy⟩ := lipschitz_left_limit f l tau hlt ⟨D,hD⟩ hLip
  have hST : Ico l tau∈𝓝[<] tau := Ico_mem_nhdsLT hlt
  have hySphere : y.2∈Metric.sphere (0:E3) 1 := by
    have hn : Tendsto (fun t => ‖(f t).2‖) (𝓝[<] tau) (𝓝 ‖y.2‖) := hy.snd_nhds.norm
    have hn1 : Tendsto (fun t => ‖(f t).2‖) (𝓝[<] tau) (𝓝 (1:ℝ)) := by
      apply tendsto_const_nhds.congr'
      exact Filter.Eventually.of_forall fun t => (mem_sphere_zero_iff_norm.mp (q t).2.property).symm
    rw [mem_sphere_zero_iff_norm]
    exact tendsto_nhds_unique hn hn1
  let pStar : Sphere := ⟨y.2,hySphere⟩
  let xStar : Space := (y.1,pStar)
  have hql : Tendsto q (𝓝[<] tau) (𝓝 xStar) :=
    hy.fst_nhds.prodMk_nhds (tendsto_subtype_rng.mpr hy.snd_nhds)
  have hSigmaPoint : rhoSq P.a xStar=SS := by
    have hsPoint := (rhoSq_continuous P.a).continuousAt.tendsto.comp hql
    have heq : (fun t => rhoSq P.a (q t))=ᶠ[𝓝[<] tau] (fun t => globalSigma P (δ t)) := by
      filter_upwards [hST] with t ht
      have h := (C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).1
        (.ef c) (q t) (hsource t ht)
      rw [hpoint t ht] at h
      exact h.symm
    exact tendsto_nhds_unique hsPoint (hsigma.congr' heq.symm)
  have hxStar : xStar∈e.source := by
    rw [parameter_source]
    change 0<rhoSq P.a xStar
    rw [hSigmaPoint]
    exact hSS
  refine ⟨e xStar,?_⟩
  have heCont : ContinuousAt e xStar := e.continuousOn.continuousAt (e.open_source.mem_nhds hxStar)
  apply (heCont.tendsto.comp hql).congr'
  filter_upwards [hST] with t ht
  exact hpoint t ht

/-- Return 3. Actual native source POSITION limit at EITHER physical
horizon for nonzero ACTUAL base horizon energy E-Omega_h*Phi. The selected
ordinary full-sphere signed EF chart remains regular AT Delta=0. All chart
retention, radial sign/noncontact, cancellation and speed inputs are earned.
No timelike normalization, point/velocity/time/angular/tag limit, bounded
derivative, regular-horizon certificate or Delta margin is a premise. -/
theorem actual_native_noncritical_horizon_endpoint
    (inner : Bool) (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base tau zStar : ℝ) (hbt : base<tau) (hpre : Ico base tau⊆J)
    (hr : Tendsto (attachedRadius P ∘ δ) (𝓝[<] tau) (𝓝 (rootRadius P inner)))
    (hz : Tendsto (fun t => latitude P (δ t)) (𝓝[<] tau) (𝓝 zStar))
    (hcritical : energy P δ base-P.a/((rootRadius P inner)^2+P.a^2)*axialMomentum P δ base≠0) :
    ∃ z : Attached P,Tendsto δ (𝓝[<] tau) (𝓝 z) := by
  obtain ⟨t0,hbase,ht0,incoming,sheet,c,R,Br,hc,hR,hBr,dStar,hd0,hdlim,htail⟩ :=
    actual_noncritical_horizon_retained_tail P inner δ J hJ hδ haff base tau zStar hbt hpre hr hz hcritical
  let chart : Chart := (incoming,sheet)
  let e := parameter P (.ef chart)
  let q := e.symm ∘ δ
  let μ := massSquared P δ base
  let E := energy P δ base
  let Φ := axialMomentum P δ base
  let K := nativeKReadout P δ base
  let SS := (rootRadius P inner)^2+P.a^2*zStar^2
  let Ba := (|μ| *R^2+|K|)/c
  let Bw := |K|+P.a^2*|μ|+1
  let Bs := (Bw+|P.a| *Ba)/c
  let D := Ba+|P.a| *Bs+Br+Bs
  have hSS : 0<SS := by have := horizon_positive P inner; dsimp only [SS]; positivity
  have hBa : 0≤Ba := by dsimp only [Ba]; positivity
  have hBw : 0≤Bw := by dsimp only [Bw]; positivity
  have hBs : 0≤Bs := by dsimp only [Bs]; positivity
  have hD : 0≤D := by dsimp only [D]; positivity
  have hsub : Ico t0 tau⊆J := fun t ht => hpre ⟨le_trans hbase ht.1,ht.2⟩
  have hSl : Tendsto (fun t => globalSigma P (δ t)) (𝓝[<] tau) (𝓝 SS) :=
    (hr.pow 2).add (tendsto_const_nhds.mul (hz.pow 2))
  have hconst := base_constants P δ J hJ hδ haff base tau hpre
  apply ef_position_of_fiber_speed P chart δ J hJ hδ t0 tau SS D ht0 hSS hD hsub
    (fun t ht => (htail t ht).1) hSl
  intro t ht
  rcases htail t ht with ⟨hret,hSig,hDen,hRad,hDrv,hp,hm⟩
  let x := q t
  let Y := mfderiv 𝓘(ℝ,ℝ) ProductModel q t 1
  let X := actualProductTangentEquiv x Y
  let V := mfderiv ProductModel ProductModel e x Y
  let Den := ((x.1 1)^2+P.a^2)*nativeEnergy P (e x) V-P.a*nativePhi P (e x) V-
    chartSign chart*rhoSq P.a x*X.1 1
  have hxs : x∈e.source := e.map_target hret
  have hpoint : e x=δ t := e.right_inv hret
  have hmd := (hδ.contMDiffAt (hJ.mem_nhds (hsub ht))).mdifferentiableAt (by norm_num)
  have hV : V=nativeVelocity P δ t := ef_inverse_push P chart δ t hret hmd
  have hn := hconst t ⟨le_trans hbase ht.1,ht.2⟩
  have he : nativeEnergy P (e x) V=E := by rw [hV,hpoint]; exact hn.2.1
  have hPhi : nativePhi P (e x) V=Φ := by rw [hV,hpoint]; exact hn.2.2.1
  have hmu : nativeMass P (e x) V=μ := by rw [hV,hpoint]; exact hn.1
  have hK : globalK P (e x) V V=K := by rw [hV,hpoint]; exact hn.2.2.2.1
  have hrx : x.1 1=attachedRadius P (δ t) := by
    have h := C2KerrAttachedRadius.radius_parameter_return P (.ef chart) x hxs
    rw [hpoint] at h
    exact h.symm
  have hsx : rhoSq P.a x=globalSigma P (δ t) := by
    have h := (C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).1 (.ef chart) x hxs
    rw [hpoint] at h
    exact h.symm
  have hdX : X.1 1=deriv (attachedRadius P ∘ δ) t := by
    have hactual := (radius_derivative P δ t hmd).deriv
    have hlocal : radiusDifferential P (δ t) (nativeVelocity P δ t)=X.1 1 := by
      rw [←hV,←hpoint]
      exact C2KerrAttachedRadius.old_radius_mfderiv P chart x
        (by rwa [parameter_source] at hxs) Y
    exact hlocal.symm.trans hactual.symm
  have hdEq : Den=((attachedRadius P (δ t))^2+P.a^2)*E-P.a*Φ-
      chartSign chart*globalSigma P (δ t)*deriv (attachedRadius P ∘ δ) t := by
    dsimp only [Den]
    rw [he,hPhi,hrx,hsx,hdX]
  have hdBound : c≤ |Den| := by rw [hdEq]; exact hDen
  have hd0 : Den≠0 := abs_pos.mp (lt_of_lt_of_le hc hdBound)
  have hdelta : Delta P.M P.a (x.1 1)≠0 := by
    rw [hrx,Delta_factor P.M P.a _ P.hsub]
    exact mul_ne_zero (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hm)
  have hcancel := actual_native_ef_conjugate_cancellation P chart x hxs Y hdelta hd0
  change X.1 0-P.a*axial x.2 X.2=(nativeMass P (e x) V*(x.1 1)^2+globalK P (e x) V V)/Den at hcancel
  rw [hmu,hK] at hcancel
  have hmul : (X.1 0-P.a*axial x.2 X.2)*Den=μ*(x.1 1)^2+K := (eq_div_iff hd0).mp hcancel
  have hrabs : |x.1 1|≤R := by rw [hrx]; exact hRad
  have hr2 : (x.1 1)^2≤R^2 := by
    nlinarith only [sq_abs (x.1 1),mul_nonneg (sub_nonneg.mpr hrabs)
      (show 0≤R+|x.1 1| by positivity)]
  have hNabs : |μ*(x.1 1)^2+K|≤ |μ| *R^2+|K| := by
    calc
      |μ*(x.1 1)^2+K|≤ |μ*(x.1 1)^2|+|K| := abs_add_le _ _
      _ = |μ| *(x.1 1)^2+|K| := by rw [abs_mul,abs_of_nonneg (sq_nonneg (x.1 1))]
      _ ≤ |μ| *R^2+|K| := add_le_add (mul_le_mul_of_nonneg_left hr2 (abs_nonneg μ)) le_rfl
  have hA : |X.1 0-P.a*axial x.2 X.2|≤Ba := by
    apply (le_div_iff₀ hc).mpr
    calc
      |X.1 0-P.a*axial x.2 X.2| *c=c*|X.1 0-P.a*axial x.2 X.2| := mul_comm _ _
      _ ≤ |Den| *|X.1 0-P.a*axial x.2 X.2| :=
        mul_le_mul_of_nonneg_right hdBound (abs_nonneg _)
      _ = |(X.1 0-P.a*axial x.2 X.2)*Den| := by rw [abs_mul,mul_comm]
      _ = |μ*(x.1 1)^2+K| := congrArg abs hmul
      _ ≤ _ := hNabs
  have hSlo : c≤rhoSq P.a x := by rw [hsx]; exact hSig
  have hrSpeed : |X.1 1|≤Br := by rw [hdX]; exact hDrv
  have hkBound : |globalK P (e x) V V|≤ |K| := by rw [hK]
  have hmBound : |metric P (e x) V V|≤ |μ| := by
    have h := congrArg abs hmu
    dsimp only [nativeMass] at h
    rw [abs_neg] at h
    exact h.le
  exact bounded_A_fiber_speed P c Br Ba |K| |μ| hc hBr.le hBa (abs_nonneg K) (abs_nonneg μ)
    chart x hxs Y hSlo hrSpeed hA hkBound hmBound

end SixBirdsQGGR.Continuum.C2NoncriticalHorizonEndpoint
end
