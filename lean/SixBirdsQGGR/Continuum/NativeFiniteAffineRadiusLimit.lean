import SixBirdsQGGR.Continuum.GlobalNativeRadialBounds
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.Ring.Basic

/-!
P5381, ORIGINAL V2.C2.FAMILY. SOURCE ONLY / UNCOMPILED / UNCOUNTED.
Actual finite strict-left radius limit, with no Sigma/r/Delta/polar division.
The actual squared radial law bounds (r^2 dr)^2, so actual r^3 is Lipschitz.
A genuine real Lipschitz extension gives the cube limit; compactness and
injectivity of the ODD natural cube give the signed real radius limit.
No real rpow/cube-root formula, endpoint certificate or supplied constants.
P5366 GlobalCarterQuadraticIntegral and P5380 GlobalNativeRadialBounds are
PENDING SOURCE dependencies. P5370 Noether/P5379 radial are ACCEPTED.
Root alone owns compilation, imports and exported type/value axiom checks.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped Classical Topology Manifold ContDiff

namespace SixBirdsQGGR.Continuum.C2NativeFiniteAffineRadiusLimit
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrAttachedHausdorff (attachedRadius)
open C2KerrAllChartLocalConnection C2KerrGlobalCurvatureTensor
open C2KerrNativeEulerCoordinates (Coord)
open C2NativeNoetherConstants (nativeVelocity)
open C2GlobalCarterQuadraticIntegral (nativeQReadout)
open C2GlobalNativeRadialBounds (globalSigma radiusDifferential baseNativeRadialSpeed)
open C2KerrSeparatedPotentials (radialPotential)
open C2KerrFiniteAffineRadialBounds (radialCoefficientBound radialC4 radialC3 radialC2 radialC1 radialC0)

/-! The inverse-cube return below uses compactness and ODD injectivity,
valid on all signed reals. No negative argument is passed to real rpow. -/
/-- Return 1. Actual radius derivative and bounded radius/weighted derivative
give a finite STRICT-left radius limit. The proof explicitly earns closed
subinterval MVT estimates before extending the cube to the finite endpoint. -/
theorem finite_left_radius_limit_of_weighted_derivative
    (f d : ℝ → ℝ) (base tau B L : ℝ) (hbt : base<tau) (hL : 0≤L)
    (hf : ∀ t∈Ico base tau,HasDerivAt f (d t) t)
    (hb : ∀ t∈Ico base tau,|f t| ≤ B)
    (hd : ∀ t∈Ico base tau,|(f t)^2*d t| ≤ L) :
    ∃ r : ℝ,Tendsto f (𝓝[<] tau) (𝓝 r) := by
  have hc : ∀ t∈Ico base tau,
      HasDerivAt (fun u => (f u)^3) (3*(f t)^2*d t) t := by
    intro t ht
    simpa (config := {congrConsts := false}) only [Nat.reduceSub] using (hf t ht).pow 3
  let C : NNReal := ⟨3*L,by positivity⟩
  have hlip : LipschitzOnWith C (fun t => (f t)^3) (Ico base tau) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have hsub : Icc (min s t) (max s t)⊆Ico base tau := by
      intro u hu
      exact ⟨(le_min hs.1 ht.1).trans hu.1,hu.2.trans_lt (max_lt hs.2 ht.2)⟩
    have hbound : ∀ u∈Icc (min s t) (max s t),‖3*(f u)^2*d u‖≤3*L := by
      intro u hu
      have heq : 3*(f u)^2*d u=3*((f u)^2*d u) := by ring
      rw [heq,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
      exact mul_le_mul_of_nonneg_left (hd u (hsub hu)) (by norm_num)
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hc u (hsub hu)).hasDerivWithinAt) hbound
      (convex_Icc (min s t) (max s t))
      (show t∈Icc (min s t) (max s t) from ⟨min_le_right s t,le_max_right s t⟩)
      (show s∈Icc (min s t) (max s t) from ⟨min_le_left s t,le_max_left s t⟩)
    change dist ((f s)^3) ((f t)^3)≤(3*L)*dist s t
    simpa (config := {congrConsts := false}) only [dist_eq_norm] using hm
  obtain ⟨g,hg,heq⟩ := hlip.extend_real
  have hsame : (fun t => (f t)^3)=ᶠ[𝓝[<] tau] g := by
    filter_upwards [Ico_mem_nhdsLT hbt] with t ht
    exact heq ht
  have hcube : Tendsto (fun t => (f t)^3) (𝓝[<] tau) (𝓝 (g tau)) := by
    apply (tendsto_congr' hsame).2
    exact (hg.continuous.tendsto tau).mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ t in 𝓝[<] tau,f t∈Icc (-B) B := by
    filter_upwards [Ico_mem_nhdsLT hbt] with t ht
    exact abs_le.mp (hb t ht)
  have hCubeCluster : ∀ x : ℝ,MapClusterPt x (𝓝[<] tau) f → x^3=g tau := by
    intro x hx
    have hcont : ContinuousAt (fun y : ℝ => y^3) x := (continuous_id.pow 3).continuousAt
    have hmap := MapClusterPt.continuousAt_comp hcont hx
    have hnear : ClusterPt (x^3) (𝓝 (g tau)) := hmap.clusterPt.mono hcube
    exact eq_of_nhds_neBot hnear
  obtain ⟨r,hr,hrc⟩ := (isCompact_Icc : IsCompact (Icc (-B) B)).exists_mapClusterPt_of_frequently hmem.frequently
  refine ⟨r,?_⟩
  apply (isCompact_Icc : IsCompact (Icc (-B) B)).tendsto_nhds_of_unique_mapClusterPt hmem
  intro x hx hxc
  exact (show Odd (3:ℕ) by decide).pow_injective
    ((hCubeCluster x hxc).trans (hCubeCluster r hrc).symm)

/-- Explicit finite cap for the actual radial polynomial on |r|<=B. -/
def boundedRadialCap (M a μ E Φ Q B : ℝ) : ℝ :=
  radialCoefficientBound M a μ E Φ Q*(max 1 B)^4

private theorem boundedRadialCap_nonneg (M a μ E Φ Q B : ℝ) :
    0≤boundedRadialCap M a μ E Φ Q B := by
  unfold boundedRadialCap radialCoefficientBound
  positivity

private theorem bounded_radial_polynomial (M a μ E Φ Q B r : ℝ) (hr : |r| ≤ B) :
    radialPotential M a μ E Φ Q r≤boundedRadialCap M a μ E Φ Q B := by
  let b := max 1 B
  have hb : 1≤b := le_max_left _ _
  have hrb : |r| ≤ b := hr.trans (le_max_right _ _)
  have term (c : ℝ) (n : ℕ) (hn : n≤4) : c*r^n ≤ |c| * b^4 := by
    calc
      c*r^n ≤ |c*r^n| := le_abs_self _
      _ = |c| * |r|^n := by rw [abs_mul,abs_pow]
      _ ≤ |c| * b^n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg r) hrb n) (abs_nonneg c)
      _ ≤ |c| * b^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hn) (abs_nonneg c)
  have h4 := term (radialC4 μ E) 4 (by norm_num)
  have h3 := term (radialC3 M μ) 3 (by norm_num)
  have h2 := term (radialC2 a μ E Φ Q) 2 (by norm_num)
  have h1 := term (radialC1 M a E Φ Q) 1 (by norm_num)
  have h0 := term (radialC0 a E Φ Q) 0 (by norm_num)
  have hexpand : radialPotential M a μ E Φ Q r=
      radialC4 μ E*r^4+radialC3 M μ*r^3+radialC2 a μ E Φ Q*r^2+
      radialC1 M a E Φ Q*r+radialC0 a E Φ Q := by
    unfold radialPotential C2KerrHorizonTransition.Delta radialC4 radialC3 radialC2
      radialC1 radialC0 C2KerrFiniteAffineRadialBounds.radialB
    ring
  rw [hexpand]
  change _≤radialCoefficientBound M a μ E Φ Q*b^4
  unfold radialCoefficientBound
  norm_num only [pow_one,pow_zero,mul_one] at h1 h0
  nlinarith [show 0≤b^4 by positivity]

/-! This algebra has no r!=0 or Sigma!=0 hypothesis, and no division.
It controls the cube derivative even when the radius approaches zero. -/
private theorem weighted_speed_of_square (M a μ E Φ Q B r σ d : ℝ)
    (hr : |r| ≤ B) (hσ : r^2≤σ)
    (hR : σ^2*d^2=radialPotential M a μ E Φ Q r) :
    |r^2*d| ≤ boundedRadialCap M a μ E Φ Q B+1 := by
  have hσ2 : r^4≤σ^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hσ)
      (show 0≤σ+r^2 by linarith [sq_nonneg r])]
  have hm := mul_le_mul_of_nonneg_right hσ2 (sq_nonneg d)
  have hp := bounded_radial_polynomial M a μ E Φ Q B r hr
  have hsq : (r^2*d)^2≤boundedRadialCap M a μ E Φ Q B := by nlinarith [hR]
  have hC := boundedRadialCap_nonneg M a μ E Φ Q B
  by_contra h
  have hh : boundedRadialCap M a μ E Φ Q B+1 < |r^2*d| := lt_of_not_ge h
  nlinarith [sq_abs (r^2*d),sq_nonneg (|r^2*d| - 1)]

variable (P : C2KerrCornerAttachment.Parameters)

def nativeRadiusEnvelope (δ : ℝ → Attached P) (base tau : ℝ) : ℝ :=
  max 1 |attachedRadius P (δ base)| + (baseNativeRadialSpeed P δ base+1)*(tau-base)

private theorem native_radius_derivative (δ : ℝ → Attached P) (t : ℝ)
    (hδ : MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel δ t) :
    HasDerivAt (fun u => attachedRadius P (δ u))
      (radiusDifferential P (δ t) (nativeVelocity P δ t)) t := by
  have hr : MDifferentiableAt ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) (δ t) :=
    (C2KerrAttachedRadius.attachedRadius_analytic P).contMDiffAt.mdifferentiableAt (by norm_num)
  have hd := (hr.hasMFDerivAt.comp t hδ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  dsimp only [radiusDifferential,nativeVelocity] at hd ⊢
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply] using hd

/-- Return 2. Actual GLOBAL native affine finite strict-left radius limit.
All constants, polynomial caps, radius bounds and weighted derivative bounds
are earned from the SAME native metric/velocity/base-time readouts. The
curve may cross arbitrary poles, horizons and corner families. -/
theorem actual_native_affine_radius_limit
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base tau : ℝ) (hbt : base<tau) (hpre : Ico base tau⊆J) :
    ∃ r : ℝ,Tendsto (fun t => attachedRadius P (δ t)) (𝓝[<] tau) (𝓝 r) := by
  let B := nativeRadiusEnvelope P δ base tau
  let μ := C2NativeNoetherConstants.massSquared P δ base
  let E := C2NativeNoetherConstants.energy P δ base
  let Φ := C2NativeNoetherConstants.axialMomentum P δ base
  let Q := nativeQReadout P δ base
  let L := boundedRadialCap P.M P.a μ E Φ Q B+1
  have hB : ∀ t∈Ico base tau,|attachedRadius P (δ t)| ≤ B :=
    C2GlobalNativeRadialBounds.actual_native_affine_radius_bound P δ J hJ hδ haff base tau hpre
  have hL : 0≤L := by
    dsimp only [L]
    linarith [boundedRadialCap_nonneg P.M P.a μ E Φ Q B]
  apply finite_left_radius_limit_of_weighted_derivative
    (fun t => attachedRadius P (δ t))
    (fun t => radiusDifferential P (δ t) (nativeVelocity P δ t)) base tau B L hbt hL
  · intro t ht
    exact native_radius_derivative P δ t
      ((hδ.contMDiffAt (hJ.mem_nhds (hpre ht))).mdifferentiableAt (by norm_num))
  · exact hB
  · intro t ht
    have hclosed : Icc base t⊆J := fun u hu => hpre ⟨hu.1,lt_of_le_of_lt hu.2 ht.2⟩
    have hn := (C2NativeNoetherConstants.actual_native_constants_conserved P δ J hJ hδ haff).2
      base t base (left_mem_Icc.mpr ht.1) hclosed t (right_mem_Icc.mpr ht.1)
    have hc := C2GlobalCarterQuadraticIntegral.actual_native_carter_closed_conservation
      P δ J hJ hδ haff base t base (left_mem_Icc.mpr ht.1) hclosed t (right_mem_Icc.mpr ht.1)
    have hR := (C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).2.2
      (δ t) (nativeVelocity P δ t)
    change (globalSigma P (δ t))^2*(radiusDifferential P (δ t) (nativeVelocity P δ t))^2=
      radialPotential P.M P.a (C2NativeNoetherConstants.massSquared P δ t)
        (C2NativeNoetherConstants.energy P δ t) (C2NativeNoetherConstants.axialMomentum P δ t)
        (nativeQReadout P δ t) (attachedRadius P (δ t)) at hR
    rw [hn.1,hn.2.1,hn.2.2,hc.2] at hR
    exact weighted_speed_of_square P.M P.a μ E Φ Q B _ _ _ (hB t ht)
      ((C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).2.1 (δ t)) hR

open C2AmbientLorentzScalarApplicability (AmbientModel NativeMetric)
open C2NativeAmbientFiniteExit (nativeCurve)
open C2NativeIsometryInverseLift (liftCurve retainedTimeRegion)
open C2KerrAmbientGeodesicPullback (FiniteExitKerrPullback)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Coord M] [IsManifold AmbientModel ω M]
private abbrev nativeNormedGroup (x : M) : NormedAddCommGroup (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedAddCommGroup Coord)
attribute [local instance] nativeNormedGroup
private abbrev nativeNormedSpace (x : M) : NormedSpace ℝ (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedSpace ℝ Coord)
attribute [local instance] nativeNormedSpace

/-- Return 3. Internally construct SAME actual finite-exit F and earn its
finite strict-left radius limit together with SAME-F no-source-point-limit.
No curve, finite exit, conservation, radius bound/identity/limit or retention
certificate is supplied as an input. -/
theorem actual_finite_exit_radius_limit [ConnectedSpace M] [T2Space M]
    (G : NativeMetric M)
    (hs : ∀ x : M,∀ v w : TangentSpace AmbientModel x,G x v w=G x w v)
    (hn : ∀ x : M,∀ v : TangentSpace AmbientModel x,(∀ w : TangentSpace AmbientModel x,G x v w=0) → v=0)
    (hneg : ∀ x : M,∃ v : TangentSpace AmbientModel x,G x v v<0)
    (hA : ∀ c : M,ContDiffOn ℝ ω (C2AmbientLorentzScalarApplicability.chartMetric G c) (chartAt Coord c).target)
    (f : Attached P → M) (hf : ContMDiff ProductModel AmbientModel ω f)
    (hiso : ∀ z : Attached P,∀ X Y : GlobalNative P z,
      G (f z) (mfderiv ProductModel AmbientModel f z X) (mfderiv ProductModel AmbientModel f z Y)=metric P z X Y)
    (ho : Topology.IsOpenEmbedding f) (hproper : range f≠univ) :
    ∃ F : FiniteExitKerrPullback P G f ho,
      let δ := liftCurve P f ho (nativeCurve G F.ambient.data.segment)
      let τ := F.ambient.data.exitTime
      (∀ z : Attached P,¬Tendsto δ (𝓝[<] τ) (𝓝 z)) ∧
      (∃ r : ℝ,Tendsto (fun t => attachedRadius P (δ t)) (𝓝[<] τ) (𝓝 r)) := by
  obtain ⟨F,hno,hconstants,hclosed⟩ := C2NativeNoetherConstants.actual_finite_exit_global_constants
    P G hs hn hneg hA f hf hiso ho hproper
  let δ := liftCurve P f ho (nativeCurve G F.ambient.data.segment)
  let τ := F.ambient.data.exitTime
  let J := retainedTimeRegion P f (nativeCurve G F.ambient.data.segment) F.ambient.data.segment.piece.timeDomain
  have haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t := by
    intro a p t ht hc
    exact (F.lifted.source_affine a p t ⟨ht,hc⟩).2
  refine ⟨F,hno,?_⟩
  exact actual_native_affine_radius_limit P δ J F.lifted.time_open F.lifted.native_C2 haff
    0 τ F.ambient.data.exitTime_pos (fun t ht => F.before_exit_retained t ht)

end SixBirdsQGGR.Continuum.C2NativeFiniteAffineRadiusLimit
end
