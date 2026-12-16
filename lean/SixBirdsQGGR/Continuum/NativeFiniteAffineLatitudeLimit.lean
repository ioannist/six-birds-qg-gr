import SixBirdsQGGR.Continuum.GlobalNativeAngularPotential
import SixBirdsQGGR.Continuum.NativeFiniteAffineRadiusLimit
import Mathlib.Topology.Constructions.SumProd

/-!
P5392, ORIGINAL V2.C2.FAMILY. SOURCE ONLY / UNCOMPILED / UNCOUNTED.
Actual global latitude range, finite affine latitude limit and joint signed
radius/latitude limits. Reuses the PUBLIC P5381 cube-limit lemma; no topology
proof is copied. The only canceled factor is constant a^4>0, earned from
physical a!=0. No division by Sigma/r/latitude/Delta/polar/velocity.
P5380/P5381/P5391 remain PENDING SOURCE dependencies. Actual native Carter
is ACCEPTED P5376 and actual Noether/radial are ACCEPTED P5370/P5379.
The frozen raw P5391 has duplicated final end commands; root must repair
its integration without editing that frozen packet. This file is untested.
Root owns all compiler/import/exported type+value axiom qualification.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped Classical Topology Manifold ContDiff

namespace SixBirdsQGGR.Continuum.C2NativeFiniteAffineLatitudeLimit
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrAttachedHausdorff (attachedRadius)
open C2KerrAllChartLocalConnection C2KerrGlobalCurvatureTensor
open C2KerrNativeEulerCoordinates (Coord)
open C2NativeNoetherConstants (nativeVelocity)
open C2GlobalCarterQuadraticIntegral (nativeQReadout)
open C2GlobalNativeRadialBounds (latitude globalSigma)
open C2GlobalNativeAngularPotential (latitudeDifferential)

variable (P : C2KerrCornerAttachment.Parameters)

/-- Return 1. The ACTUAL quotient/corner latitude lies in [-1,1] at every
native point. Earned from actual parameter coverage/value return and the
actual unit sphere, including every pole and both complete corner families. -/
theorem actual_global_latitude_range (z : Attached P) : |latitude P z| ≤ 1 := by
  obtain ⟨a,ha⟩ := parameter_cover P z
  let x := (parameter P a).symm z
  have hx : x∈(parameter P a).source := (parameter P a).map_target ha
  have hval := (C2GlobalNativeAngularPotential.actual_latitude_analytic_differential P).2.1 a x hx
  have hp : parameter P a x=z := (parameter P a).right_inv ha
  rw [hp] at hval
  have hu := pole_inner x.2
  rw [C2KerrHorizonTransition.inner_coordinates] at hu
  have hz2 : ((x.2:E3) 2)^2≤1 := by
    nlinarith [sq_nonneg ((x.2:E3) 0),sq_nonneg ((x.2:E3) 1)]
  rw [hval]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg ((x.2:E3) 2-1),sq_nonneg ((x.2:E3) 2+1)]

/-- Absolute coefficient cap for the literal latitude polynomial. -/
def angularCap (a μ E Φ Q : ℝ) : ℝ :=
  1 + |Q| + |-Q-a^2*(μ-E^2)-Φ^2| + |a^2*(μ-E^2)|

/-- Only constant a^4 is divided out, never a curve-dependent variable. -/
def latitudeSpeedBound (a μ E Φ Q : ℝ) : ℝ := angularCap a μ E Φ Q/a^4+1

private theorem angularCap_nonneg (a μ E Φ Q : ℝ) : 0≤angularCap a μ E Φ Q := by
  unfold angularCap
  positivity

private theorem angular_polynomial_bound (a μ E Φ Q z : ℝ) (hz : |z| ≤ 1) :
    (1-z^2)*Q-z^2*(a^2*(μ-E^2)*(1-z^2)+Φ^2)≤angularCap a μ E Φ Q := by
  have hz2 : z^2≤1 := by
    simpa (config := {congrConsts := false}) only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hz4 : z^4≤1 := by
    nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz2)]
  have term (c y : ℝ) (hy0 : 0≤y) (hy1 : y≤1) : c*y ≤ |c| := by
    calc
      c*y ≤ |c| * y := mul_le_mul_of_nonneg_right (le_abs_self c) hy0
      _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg c)
      _ = |c| := mul_one _
  have h2 := term (-Q-a^2*(μ-E^2)-Φ^2) (z^2) (sq_nonneg z) hz2
  have h4 := term (a^2*(μ-E^2)) (z^4) (by positivity) hz4
  unfold angularCap
  nlinarith [le_abs_self Q]

private theorem weighted_latitude_bound (a μ E Φ Q z σ d : ℝ) (ha : a≠0)
    (hz : |z| ≤ 1) (hσ : a^2*z^2≤σ)
    (hΘ : σ^2*d^2=(1-z^2)*Q-z^2*(a^2*(μ-E^2)*(1-z^2)+Φ^2)) :
    |z^2*d| ≤ latitudeSpeedBound a μ E Φ Q := by
  have ha4 : 0<a^4 := by
    simpa (config := {congrConsts := false}) only [←pow_mul,Nat.reduceMul] using pow_pos (sq_pos_of_ne_zero ha) 2
  have hσ2 : a^4*z^4≤σ^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hσ)
      (show 0≤σ+a^2*z^2 by linarith [mul_nonneg (sq_nonneg a) (sq_nonneg z)])]
  have hm := mul_le_mul_of_nonneg_right hσ2 (sq_nonneg d)
  have hpoly := angular_polynomial_bound a μ E Φ Q z hz
  have hprod : (z^2*d)^2*a^4≤angularCap a μ E Φ Q := by nlinarith [hΘ]
  have hsq : (z^2*d)^2≤angularCap a μ E Φ Q/a^4 := (le_div_iff₀ ha4).mpr hprod
  have hC : 0≤angularCap a μ E Φ Q/a^4 := div_nonneg (angularCap_nonneg a μ E Φ Q) ha4.le
  unfold latitudeSpeedBound
  by_contra h
  have hh : angularCap a μ E Φ Q/a^4+1 < |z^2*d| := lt_of_not_ge h
  nlinarith [sq_abs (z^2*d),sq_nonneg (|z^2*d| - 1)]

private theorem actual_native_affine_latitude_limit
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base tau : ℝ) (hbt : base<tau) (hpre : Ico base tau⊆J) :
    ∃ z : ℝ,Tendsto (fun t => latitude P (δ t)) (𝓝[<] tau) (𝓝 z) := by
  let μ := C2NativeNoetherConstants.massSquared P δ base
  let E := C2NativeNoetherConstants.energy P δ base
  let Φ := C2NativeNoetherConstants.axialMomentum P δ base
  let Q := nativeQReadout P δ base
  let L := latitudeSpeedBound P.a μ E Φ Q
  have hL : 0≤L := by
    dsimp only [L,latitudeSpeedBound]
    exact add_nonneg (div_nonneg (angularCap_nonneg P.a μ E Φ Q) (by positivity)) zero_le_one
  have hang : ∀ t∈Ico base tau,
      HasDerivAt (fun u => latitude P (δ u))
        (latitudeDifferential P (δ t) (nativeVelocity P δ t)) t ∧
      (globalSigma P (δ t))^2*(latitudeDifferential P (δ t) (nativeVelocity P δ t))^2=
        (1-(latitude P (δ t))^2)*Q-
          (latitude P (δ t))^2*(P.a^2*(μ-E^2)*(1-(latitude P (δ t))^2)+Φ^2) := by
    intro t ht
    have hclosed : Icc base t⊆J := fun u hu => hpre ⟨hu.1,lt_of_le_of_lt hu.2 ht.2⟩
    exact C2GlobalNativeAngularPotential.actual_affine_angular_potential P δ J hJ hδ haff
      base t base (left_mem_Icc.mpr ht.1) hclosed t (right_mem_Icc.mpr ht.1)
  apply C2NativeFiniteAffineRadiusLimit.finite_left_radius_limit_of_weighted_derivative
    (fun t => latitude P (δ t))
    (fun t => latitudeDifferential P (δ t) (nativeVelocity P δ t)) base tau 1 L hbt hL
  · exact fun t ht => (hang t ht).1
  · exact fun t ht => actual_global_latitude_range P (δ t)
  · intro t ht
    have hσ : P.a^2*(latitude P (δ t))^2≤globalSigma P (δ t) := by
      unfold globalSigma
      exact le_add_of_nonneg_left (sq_nonneg (attachedRadius P (δ t)))
    exact weighted_latitude_bound P.a μ E Φ Q _ _ _ P.ha
      (actual_global_latitude_range P (δ t)) hσ (hang t ht).2

/-- Return 2. Actual native affine JOINT finite signed-radius/latitude
limits on the SAME entire strict-left filter, with product convergence.
No sphere point, native source point or velocity limit is asserted. -/
theorem actual_native_affine_joint_scalar_limits
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base tau : ℝ) (hbt : base<tau) (hpre : Ico base tau⊆J) :
    ∃ r z : ℝ,
      Tendsto (fun t => attachedRadius P (δ t)) (𝓝[<] tau) (𝓝 r) ∧
      Tendsto (fun t => latitude P (δ t)) (𝓝[<] tau) (𝓝 z) ∧
      Tendsto (fun t => (attachedRadius P (δ t),latitude P (δ t))) (𝓝[<] tau) (𝓝 (r,z)) := by
  obtain ⟨r,hr⟩ := C2NativeFiniteAffineRadiusLimit.actual_native_affine_radius_limit
    P δ J hJ hδ haff base tau hbt hpre
  obtain ⟨z,hz⟩ := actual_native_affine_latitude_limit P δ J hJ hδ haff base tau hbt hpre
  exact ⟨r,z,hr,hz,hr.prodMk_nhds hz⟩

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

/-- Return 3. Internally construct SAME F, earn all actual native C2/
affinity/retention/positive-time premises, and return joint finite signed
radius/latitude limits plus SAME-F no-source-point-limit. -/
theorem actual_finite_exit_joint_scalar_limits [ConnectedSpace M] [T2Space M]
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
      (∃ r z : ℝ,
        Tendsto (fun t => attachedRadius P (δ t)) (𝓝[<] τ) (𝓝 r) ∧
        Tendsto (fun t => latitude P (δ t)) (𝓝[<] τ) (𝓝 z) ∧
        Tendsto (fun t => (attachedRadius P (δ t),latitude P (δ t))) (𝓝[<] τ) (𝓝 (r,z))) := by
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
  exact actual_native_affine_joint_scalar_limits P δ J F.lifted.time_open F.lifted.native_C2 haff
    0 τ F.ambient.data.exitTime_pos (fun t ht => F.before_exit_retained t ht)

end SixBirdsQGGR.Continuum.C2NativeFiniteAffineLatitudeLimit
end
