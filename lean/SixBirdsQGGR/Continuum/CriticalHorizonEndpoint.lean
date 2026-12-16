import SixBirdsQGGR.Continuum.GlobalNativeRadialBounds
import SixBirdsQGGR.Continuum.NativeRadialAcceleration
import SixBirdsQGGR.Continuum.CriticalCornerTurning
import SixBirdsQGGR.Continuum.NonrootNativeEndpoint
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.GCongr
import Mathlib.Data.Real.Sqrt

/-! P5411 / original V2.C2.FAMILY. SOURCE ONLY / UNCOMPILED / UNCREDITED.
Actual all-native timelike Carter positivity and BOTH-root critical simple
radial potential zero, actual native collar/boost return, internally earned
whole-sphere coefficient and coordinate bounds, and full source POSITION
endpoint construction. Four public bodies; pending P5396/P5403/P5416 owners.
This is proposed proof source, not checked/accepted endpoint evidence.
No supplied endpoint/retention/speed/acceleration/nonstuck certificates.
Root alone owns compilation and exported-axiom qualification.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2CriticalHorizonEndpoint
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrHorizonTransition.Actual
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrAllChartLocalConnection C2KerrGlobalCurvatureTensor
open C2GlobalCarterQuadraticIntegral (globalK globalQ nativeEnergy nativePhi nativeKReadout nativeQReadout)
open C2GlobalNativeRadialBounds (nativeMass globalSigma radiusDifferential)
open C2NativeNoetherConstants (nativeVelocity)
open C2KerrSeparatedPotentials (radialPotential)
open C2NativeRadialAcceleration (radialHalfDerivative)

variable (P : C2KerrCornerAttachment.Parameters)

private theorem nativeK_nonneg (z : Attached P) (V : GlobalNative P z)
    (hμ : 0≤nativeMass P z V) : 0≤globalK P z V V := by
  obtain ⟨a,ha⟩ := parameter_cover P z
  let x := (parameter P a).symm z
  have hx := (parameter P a).map_target ha
  have hp : parameter P a x=z := (parameter P a).right_inv ha
  rw [←hp] at hμ ⊢
  obtain ⟨X,hX⟩ := (parameter_derivative_bijective P a x hx).2 V
  rw [←hX] at hμ ⊢
  have hK := (C2GlobalCarterQuadraticIntegral.actual_global_carter_return P).2.1 a x hx X X
  have hm := parameter_metric_return P a x hx X X
  change 0≤ -metric P (parameter P a x)
    (mfderiv ProductModel ProductModel (parameter P a) x X)
    (mfderiv ProductModel ProductModel (parameter P a) x X) at hμ
  rw [hm] at hμ
  rw [hK]
  dsimp only [C2GlobalCarterQuadraticIntegral.localK,C2GlobalCarterQuadraticIntegral.fiberK,
    C2GlobalCarterQuadraticIntegral.angularPair,localMetric] at hμ ⊢
  rw [round_positive]
  have hn := mul_nonneg (mul_nonneg (sq_nonneg P.a) (sq_nonneg ((x.2:E3) 2))) hμ
  nlinarith only [hn,sq_nonneg
    ‖C2GlobalCarterQuadraticIntegral.angularVector P.a
      (C2GlobalCarterQuadraticIntegral.localSigma P a x) x
      (actualProductTangentEquiv x X) (C2GlobalCarterQuadraticIntegral.angularShift P a x (actualProductTangentEquiv x X))‖]

private theorem root_data (inner : Bool) :
    0<rootRadius P inner ∧ Delta P.M P.a (rootRadius P inner)=0 ∧
    rootRadius P inner-P.M≠0 ∧
    C2KerrAttachedTimeFlow.rootOmega P inner*((rootRadius P inner)^2+P.a^2)=P.a := by
  have hsum := root_sum P.M P.a
  have horder : rm P.M P.a<rp P.M P.a := C2KerrOuterBifurcation.radii_order P
  cases inner
  · change 0<rp P.M P.a ∧ Delta P.M P.a (rp P.M P.a)=0 ∧
      rp P.M P.a-P.M≠0 ∧
      C2KerrAttachedTimeFlow.rootOmega P false*((rp P.M P.a)^2+P.a^2)=P.a
    have hR : (rp P.M P.a)^2+P.a^2=2*P.M*rp P.M P.a := C2KerrOuterBifurcation.outer_R P
    refine ⟨(C2KerrOuterBifurcation.radii_positive P).2,?_,?_,?_⟩
    · dsimp only [Delta]
      nlinarith only [hR]
    · intro hn
      linarith only [hsum,horder,hn]
    · exact div_mul_cancel₀ P.a (ne_of_gt (C2KerrOuterBifurcation.R_positive P _))
  · change 0<rm P.M P.a ∧ Delta P.M P.a (rm P.M P.a)=0 ∧
      rm P.M P.a-P.M≠0 ∧
      C2KerrAttachedTimeFlow.rootOmega P true*((rm P.M P.a)^2+P.a^2)=P.a
    have hR : (rm P.M P.a)^2+P.a^2=2*P.M*rm P.M P.a := C2KerrInnerBifurcation.center_R P
    refine ⟨(C2KerrInnerBifurcation.radii_positive P).2,?_,?_,?_⟩
    · dsimp only [Delta]
      nlinarith only [hR]
    · intro hn
      linarith only [hsum,horder,hn]
    · exact div_mul_cancel₀ P.a (ne_of_gt (C2KerrInnerBifurcation.R_positive P _))

private theorem potential_derivative (M a μ E Φ Q h : ℝ) :
    HasDerivAt (radialPotential M a μ E Φ Q)
      (2*radialHalfDerivative M a μ E Φ Q h) h := by
  have hr := hasDerivAt_id h
  have hp := (((hr.pow 2).add_const (a^2)).const_mul E).sub_const (a*Φ)
  have hd := ((hr.pow 2).sub (hr.const_mul (2*M))).add_const (a^2)
  have hb := (((hr.pow 2).const_mul μ).add_const ((Φ-a*E)^2)).add_const Q
  have hh := (hp.pow 2).sub (hd.mul hb)
  dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,id_eq] at hh
  change HasDerivAt (fun r : ℝ => (E*(r^2+a^2)-a*Φ)^2-
    (r^2-2*M*r+a^2)*(μ*r^2+(Φ-a*E)^2+Q)) _ h
  apply hh.congr_deriv
  dsimp only [radialHalfDerivative,Delta]
  norm_num only [pow_one]
  ring

private theorem critical_algebra (inner : Bool) (μ E Φ K : ℝ)
    (hcrit : E-C2KerrAttachedTimeFlow.rootOmega P inner*Φ=0) :
    radialPotential P.M P.a μ E Φ (K-(Φ-P.a*E)^2) (rootRadius P inner)=0 ∧
    radialHalfDerivative P.M P.a μ E Φ (K-(Φ-P.a*E)^2) (rootRadius P inner)=
      -(rootRadius P inner-P.M)*(μ*(rootRadius P inner)^2+K) := by
  have hd := root_data P inner
  have hp : E*((rootRadius P inner)^2+P.a^2)-P.a*Φ=0 := by
    linear_combination ((rootRadius P inner)^2+P.a^2)*hcrit+Φ*hd.2.2.2
  constructor
  · dsimp only [radialPotential]
    rw [hp,hd.2.1]
    ring
  · dsimp only [radialHalfDerivative]
    rw [hp,hd.2.1]
    ring

/-- Public target 1. Actual ALL-NATIVE timelike critical phase has K>=0,
positive mu*h²+K, and an EXACT SIMPLE zero of the actual fixed-readout radial
potential at EITHER root. This is a potential derivative theorem, not an
acceleration theorem inferred from the square at dr=0. -/
theorem actual_timelike_critical_potential_simple_root (inner : Bool)
    (z : Attached P) (V : GlobalNative P z) (hμ : 0<nativeMass P z V)
    (hcrit : nativeEnergy P z V-C2KerrAttachedTimeFlow.rootOmega P inner*nativePhi P z V=0) :
    0≤globalK P z V V ∧
    0<nativeMass P z V*(rootRadius P inner)^2+globalK P z V V ∧
    radialPotential P.M P.a (nativeMass P z V) (nativeEnergy P z V)
      (nativePhi P z V) (globalQ P z V V) (rootRadius P inner)=0 ∧
    HasDerivAt (radialPotential P.M P.a (nativeMass P z V) (nativeEnergy P z V)
      (nativePhi P z V) (globalQ P z V V))
      (-2*(rootRadius P inner-P.M)*
        (nativeMass P z V*(rootRadius P inner)^2+globalK P z V V)) (rootRadius P inner) ∧
    -2*(rootRadius P inner-P.M)*
      (nativeMass P z V*(rootRadius P inner)^2+globalK P z V V)≠0 := by
  have hK := nativeK_nonneg P z V hμ.le
  have hd := root_data P inner
  have hB : 0<nativeMass P z V*(rootRadius P inner)^2+globalK P z V V :=
    add_pos_of_pos_of_nonneg (mul_pos hμ (sq_pos_of_pos hd.1)) hK
  have ha := critical_algebra P inner (nativeMass P z V) (nativeEnergy P z V)
    (nativePhi P z V) (globalK P z V V) hcrit
  have hQ : globalQ P z V V=globalK P z V V-(nativePhi P z V-P.a*nativeEnergy P z V)^2 := by
    dsimp only [globalQ]
    ring
  have hp := potential_derivative P.M P.a (nativeMass P z V) (nativeEnergy P z V)
    (nativePhi P z V) (globalQ P z V V) (rootRadius P inner)
  rw [hQ,ha.2] at hp
  refine ⟨hK,hB,?_,?_,mul_ne_zero (mul_ne_zero (by norm_num) hd.2.2.1) (ne_of_gt hB)⟩
  · rw [hQ]
    exact ha.1
  · rw [hQ]
    convert hp using 1 <;> ring

private def radialFactor (M a μ E Φ Q h r : ℝ) : ℝ :=
  (E^2-μ)*(r^3+r^2*h+r*h^2+h^3)+2*M*μ*(r^2+r*h+h^2)+
    (a^2*E^2-a^2*μ-Φ^2-Q)*(r+h)+2*M*((Φ-a*E)^2+Q)
private theorem difference_factor (M a μ E Φ Q h r : ℝ) :
    radialPotential M a μ E Φ Q r-radialPotential M a μ E Φ Q h=
      (r-h)*radialFactor M a μ E Φ Q h r := by
  dsimp only [radialPotential,Delta,radialFactor]
  ring
private theorem factor_at_root (M a μ E Φ Q h : ℝ) :
    radialFactor M a μ E Φ Q h h=2*radialHalfDerivative M a μ E Φ Q h := by
  dsimp only [radialFactor,radialHalfDerivative,Delta]
  ring

/-- Private native-side bridge. On the actual OPEN native affine curve, the critical
horizon CASE EARNS one allowed radial side eventually. Equality at h is
retained honestly: no acceleration/nonstuck/monotonicity or corner retention
is inferred from squared conservation. Both root families quantified. -/
private theorem actual_critical_horizon_eventual_radial_side
    (inner : Bool) (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base τ : ℝ) (hbase : base<τ) (hpre : Ico base τ⊆J)
    (hr : Tendsto (fun t => C2KerrAttachedHausdorff.attachedRadius P (δ t))
      (𝓝[<] τ) (𝓝 (rootRadius P inner)))
    (hμ : 0<C2NativeNoetherConstants.massSquared P δ base)
    (hcrit : C2NativeNoetherConstants.energy P δ base-
      C2KerrAttachedTimeFlow.rootOmega P inner*C2NativeNoetherConstants.axialMomentum P δ base=0) :
    ∀ᶠ t in 𝓝[<] τ,
      (rootRadius P inner-P.M)*
        (C2KerrAttachedHausdorff.attachedRadius P (δ t)-rootRadius P inner)≤0 := by
  let μ := C2NativeNoetherConstants.massSquared P δ base
  let E := C2NativeNoetherConstants.energy P δ base
  let Φ := C2NativeNoetherConstants.axialMomentum P δ base
  let Q := nativeQReadout P δ base
  let K := nativeKReadout P δ base
  let h := rootRadius P inner
  have hs := actual_timelike_critical_potential_simple_root P inner (δ base) (nativeVelocity P δ base) hμ hcrit
  have hQ : Q=K-(Φ-P.a*E)^2 := by
    dsimp only [Q,K,E,Φ,C2NativeNoetherConstants.energy,C2NativeNoetherConstants.axialMomentum,nativeQReadout,nativeKReadout,globalQ,nativeEnergy,nativePhi]
    ring
  have hH := (critical_algebra P inner μ E Φ K hcrit).2
  let d := -2*(h-P.M)*(μ*h^2+K)
  have hdne : d≠0 := hs.2.2.2.2
  have hf0 : radialFactor P.M P.a μ E Φ Q h h=d := by
    rw [factor_at_root,hQ,hH]
    dsimp only [d]
    ring
  have hfc : Continuous (fun r => d*radialFactor P.M P.a μ E Φ Q h r) := by
    dsimp only [radialFactor]
    fun_prop
  have hflim : Tendsto (fun t => d*radialFactor P.M P.a μ E Φ Q h
      (C2KerrAttachedHausdorff.attachedRadius P (δ t))) (𝓝[<] τ) (𝓝 (d^2)) := by
    have hrh : Tendsto (fun t => C2KerrAttachedHausdorff.attachedRadius P (δ t)) (𝓝[<] τ) (𝓝 h) := hr
    simpa (config := {congrConsts := false}) only [hf0,pow_two] using hfc.continuousAt.tendsto.comp hrh
  have hfpos := Filter.Tendsto.eventually_const_lt (sq_pos_of_ne_zero hdne) hflim
  filter_upwards [Ioo_mem_nhdsLT hbase,hfpos] with t ht hft
  let r := C2KerrAttachedHausdorff.attachedRadius P (δ t)
  have hclosed : Icc base t⊆J := fun u hu => hpre ⟨hu.1,hu.2.trans_lt ht.2⟩
  have hn := (C2NativeNoetherConstants.actual_native_constants_conserved P δ J hJ hδ haff).2
    base t base (left_mem_Icc.mpr ht.1.le) hclosed t (right_mem_Icc.mpr ht.1.le)
  have hc := C2GlobalCarterQuadraticIntegral.actual_native_carter_closed_conservation
    P δ J hJ hδ haff base t base (left_mem_Icc.mpr ht.1.le) hclosed t (right_mem_Icc.mpr ht.1.le)
  have hR := (C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).2.2 (δ t) (nativeVelocity P δ t)
  change (globalSigma P (δ t))^2*(radiusDifferential P (δ t) (nativeVelocity P δ t))^2=
    radialPotential P.M P.a (C2NativeNoetherConstants.massSquared P δ t)
      (C2NativeNoetherConstants.energy P δ t) (C2NativeNoetherConstants.axialMomentum P δ t)
      (nativeQReadout P δ t) r at hR
  rw [hn.1,hn.2.1,hn.2.2,hc.2] at hR
  have hRn : 0≤radialPotential P.M P.a μ E Φ Q r := by
    rw [←hR]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdiff := difference_factor P.M P.a μ E Φ Q h r
  have hroot : radialPotential P.M P.a μ E Φ Q h=0 := hs.2.2.1
  rw [hroot,sub_zero] at hdiff
  have hfn : radialFactor P.M P.a μ E Φ Q h r≠0 := by
    intro hz
    rw [hz,mul_zero] at hft
    exact (lt_irrefl 0) hft
  have hprod : 0≤(d*(r-h))*(radialFactor P.M P.a μ E Φ Q h r)^2 := by
    have hm := mul_nonneg hRn hft.le
    rw [hdiff] at hm
    nlinarith only [hm]
  have hside : 0≤d*(r-h) := nonneg_of_mul_nonneg_left hprod (sq_pos_of_ne_zero hfn)
  have hB : 0<μ*h^2+K := hs.2.1
  dsimp only [d] at hside
  have hm : ((h-P.M)*(r-h))*(μ*h^2+K)≤0 := by nlinarith only [hside]
  exact nonpos_of_mul_nonpos_left hm hB

def collarC0 (inner : Bool) (x : Space) : ℝ :=
  if inner then C2KerrInnerBifurcation.c0 P (C2KerrInnerBifurcation.rr P x) x.2
  else C2KerrOuterBifurcation.c0 P (C2KerrOuterBifurcation.rr P x) x.2
def collarAA (inner : Bool) (x : Space) : ℝ :=
  if inner then C2KerrInnerBifurcation.aa P (C2KerrInnerBifurcation.rr P x) x.2
  else C2KerrOuterBifurcation.aa P (C2KerrOuterBifurcation.rr P x) x.2
def collarCC (inner : Bool) (x : Space) : ℝ :=
  if inner then C2KerrInnerBifurcation.cc P (C2KerrInnerBifurcation.rr P x) x.2
  else C2KerrOuterBifurcation.cc P (C2KerrOuterBifurcation.rr P x) x.2
def collarEta (x : Space) (X : Fiber x) : ℝ := x.1 1*X.1 0-x.1 0*X.1 1
def boostFiber (inner : Bool) (x : Space) : Fiber x :=
  (angles (-C2KerrAttachedTimeFlow.rootKappa P inner*x.1 0)
    (C2KerrAttachedTimeFlow.rootKappa P inner*x.1 1),0)

private theorem actual_boost_pairing (t : Tag) (x : Space) (X : Fiber x) :
    fiberMetric P (.corner t) x X (boostFiber P t.1 x)=
      C2KerrAttachedTimeFlow.rootKappa P t.1*
        ((-collarC0 P t.1 x+2*s x*collarAA P t.1 x)*collarEta x X+
          2*s x*collarCC P t.1 x*axial x.2 X.2) := by
  rcases t with ⟨inner,k⟩
  cases inner <;>
    dsimp only [fiberMetric,boostFiber,collarC0,collarAA,collarCC,collarEta,s,
      C2KerrAttachedTimeFlow.rootKappa,C2KerrOuterBifurcation.metric,C2KerrInnerBifurcation.metric,
      C2KerrOuterBifurcation.eta,C2KerrInnerBifurcation.eta,angles,C2GlobalSphere.round] <;>
    simp (config := {congrConsts := true}) only [if_neg Bool.false_eq_true_eq_False,if_pos rfl,ite_false,ite_true,
      Matrix.cons_val_zero,Matrix.cons_val_one,PiLp.zero_apply,Submodule.coe_zero,map_zero,inner_zero_right,mul_zero,zero_mul,add_zero,zero_add] <;>
    ring

/-- Public target 2. ACTUAL native critical energy is orthogonality to
the pure corner boost, and EARNS its exact full-sphere metric constraint.
The Carter angular vector then eliminates eta without dividing by UV,
sin(theta), axial velocity or a potentially vanishing coefficient. No
eventual chart/label/coordinate/speed premise or bound is supplied. -/
theorem actual_critical_collar_boost_constraint (t : Tag) (x : Space)
    (hx : x∈(parameter P (.corner t)).source) (Y : Native x)
    (hcrit : nativeEnergy P (parameter P (.corner t) x)
      (mfderiv ProductModel ProductModel (parameter P (.corner t)) x Y)-
      C2KerrAttachedTimeFlow.rootOmega P t.1*nativePhi P (parameter P (.corner t) x)
      (mfderiv ProductModel ProductModel (parameter P (.corner t)) x Y)=0) :
    let X := actualProductTangentEquiv x Y
    let C := -collarC0 P t.1 x+2*s x*collarAA P t.1 x
    let S := C2GlobalCarterQuadraticIntegral.localSigma P (.corner t) x
    let W := C2GlobalCarterQuadraticIntegral.angularVector P.a S x X
      (C2GlobalCarterQuadraticIntegral.collarBeta P t.1 x*collarEta x X)
    C*collarEta x X+2*s x*collarCC P t.1 x*axial x.2 X.2=0 ∧
    C*axial x.2 W=
      (C*(S+P.a^2*q x.2)-2*s x*collarCC P t.1 x*
        C2GlobalCarterQuadraticIntegral.collarBeta P t.1 x*q x.2)*axial x.2 X.2 := by
  dsimp only
  let V := mfderiv ProductModel ProductModel (parameter P (.corner t)) x Y
  let B := (actualProductTangentEquiv x).symm (boostFiber P t.1 x)
  have hB : B=C2KerrAttachedTimeFlow.localGenerator P (.corner t) x+
      C2KerrAttachedTimeFlow.rootOmega P t.1 • C2KerrAttachedAxialRotation.localGenerator x := by
    apply (actualProductTangentEquiv x).injective
    dsimp only [B,C2KerrAttachedTimeFlow.localGenerator,C2KerrAttachedTimeFlow.localGeneratorFiber,
      C2KerrAttachedAxialRotation.localGenerator,boostFiber]
    simp (config := {congrConsts := false}) only [map_add,map_smul,LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · change angles (-C2KerrAttachedTimeFlow.rootKappa P t.1*x.1 0)
        (C2KerrAttachedTimeFlow.rootKappa P t.1*x.1 1)=
        angles (-C2KerrAttachedTimeFlow.rootKappa P t.1*x.1 0)
        (C2KerrAttachedTimeFlow.rootKappa P t.1*x.1 1)+
        C2KerrAttachedTimeFlow.rootOmega P t.1 • (0:E2)
      rw [smul_zero,add_zero]
    · change (0:Tangent x.2)=
        (-C2KerrAttachedTimeFlow.rootOmega P t.1) • axialVector x.2+
        C2KerrAttachedTimeFlow.rootOmega P t.1 • axialVector x.2
      module
  have hg : metric P (parameter P (.corner t) x) V
      (mfderiv ProductModel ProductModel (parameter P (.corner t)) x B)=0 := by
    rw [hB,map_add,map_smul,
      ←C2KerrAttachedTimeFlow.generator_parameter P (.corner t) x hx,
      ←(C2KerrAttachedAxialRotation.rotation_generator_return P).1 (.corner t) x hx,
      metric_add_right,metric_smul_right]
    change -metric P (parameter P (.corner t) x) V
      (C2KerrAttachedTimeFlow.generator P (parameter P (.corner t) x))-
      C2KerrAttachedTimeFlow.rootOmega P t.1*
        metric P (parameter P (.corner t) x) V
          (C2KerrAttachedAxialRotation.generator P (parameter P (.corner t) x))=0 at hcrit
    linarith only [hcrit]
  rw [parameter_metric_return P (.corner t) x hx Y B] at hg
  dsimp only [localMetric,B] at hg
  rw [LinearEquiv.apply_symm_apply,actual_boost_pairing P t x (actualProductTangentEquiv x Y)] at hg
  have hz := (mul_eq_zero.mp hg).resolve_left (C2KerrAttachedTimeFlow.rootKappa_ne_zero P t.1)
  refine ⟨hz,?_⟩
  dsimp only [C2GlobalCarterQuadraticIntegral.angularVector]
  simp (config := {congrConsts := false}) only [map_add,map_smul,smul_eq_mul,axial_axialVector]
  linear_combination (C2GlobalCarterQuadraticIntegral.collarBeta P t.1 x*q x.2)*hz

private theorem angular_square (a σ b : ℝ) (x : Space) (X : Fiber x) :
    C2GlobalCarterQuadraticIntegral.angularPair a σ x X X b b=
      σ^2*C2GlobalSphere.round x.2 X.2 X.2+
        2*σ*(a^2*axial x.2 X.2+b)*axial x.2 X.2+
        (a^2*axial x.2 X.2+b)^2*q x.2 := by
  have hX := round_axialVector x.2 X.2
  have hY : C2GlobalSphere.round x.2 X.2 (axialVector x.2)=axial x.2 X.2 := by
    rw [round_symmetric,hX]
  have hKK := (round_axialVector x.2 (axialVector x.2)).trans (axial_axialVector x.2)
  dsimp only [C2GlobalCarterQuadraticIntegral.angularPair,
    C2GlobalCarterQuadraticIntegral.angularVector,C2GlobalSphere.round] at *
  simp (config := {congrConsts := false}) only [Submodule.coe_add,Submodule.coe_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial] at *
  rw [hY,hX,hKK]
  ring

private theorem old_massK_factor (c : Chart) (x : Space)
    (hx : x∈regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P)) (X : Fiber x) :
    (-signedKerr (chartSign c) P.M P.a x X X)*(x.1 1)^2+
      C2GlobalCarterQuadraticIntegral.fiberK P (.ef c) x X X=
        Delta P.M P.a (x.1 1)*(X.1 0-P.a*axial x.2 X.2)^2-
          2*chartSign c*rhoSq P.a x*(X.1 0-P.a*axial x.2 X.2)*X.1 1 := by
  let S := rhoSq P.a x
  let H := kerrH P.M P.a x
  let A := X.1 0-P.a*axial x.2 X.2
  let μ := -signedKerr (chartSign c) P.M P.a x X X
  have hSH : S*H=2*P.M*x.1 1 := by
    dsimp only [S,H,kerrH]
    have hSigma : 0<rhoSq P.a x := hx
    field_simp [ne_of_gt hSigma] <;> ring
  have hsum : S+P.a^2*q x.2=(x.1 1)^2+P.a^2 := by
    dsimp only [S,rhoSq]
    rw [q_eq]
    ring
  have hΔ : Delta P.M P.a (x.1 1)=S+P.a^2*q x.2-S*H := by
    rw [hSH,hsum]
    dsimp only [Delta]
    ring
  have hnorm : -μ=H*A^2-(X.1 0)^2+2*chartSign c*A*X.1 1+
      S*C2GlobalSphere.round x.2 X.2 X.2+P.a^2*(axial x.2 X.2)^2 := by
    dsimp only [μ,signedKerr,H,A,S]
    ring
  have hK : C2GlobalCarterQuadraticIntegral.fiberK P (.ef c) x X X=
      S^2*C2GlobalSphere.round x.2 X.2 X.2-2*P.a*S*A*axial x.2 X.2+
        P.a^2*A^2*q x.2+P.a^2*(x.2:E3) 2^2*μ := by
    dsimp only [C2GlobalCarterQuadraticIntegral.fiberK]
    rw [angular_square]
    dsimp only [C2GlobalCarterQuadraticIntegral.localSigma,
      C2GlobalCarterQuadraticIntegral.localRadius,C2GlobalCarterQuadraticIntegral.angularShift,
      fiberMetric,S,rhoSq,A,μ]
    ring
  change μ*(x.1 1)^2+_=Delta P.M P.a (x.1 1)*A^2-2*chartSign c*S*A*X.1 1
  rw [hK,hΔ]
  have hμ : μ= -H*A^2+(X.1 0)^2-2*chartSign c*A*X.1 1-
      S*C2GlobalSphere.round x.2 X.2 X.2-P.a^2*(axial x.2 X.2)^2 := by linarith only [hnorm]
  rw [hμ]
  dsimp only [S,rhoSq,A]
  rw [q_eq]
  ring

private theorem critical_old_horizon_impossible (inner : Bool) (c : Chart) (x : Space)
    (hx : x∈(parameter P (.ef c)).source) (Y : Native x)
    (hr : x.1 1=rootRadius P inner)
    (hμ : 0<nativeMass P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y))
    (hcrit : nativeEnergy P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)-
      C2KerrAttachedTimeFlow.rootOmega P inner*nativePhi P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y)=0) : False := by
  let z := parameter P (.ef c) x
  let V := mfderiv ProductModel ProductModel (parameter P (.ef c)) x Y
  let X := actualProductTangentEquiv x Y
  have hxR : x∈regularSet (C2KerrPuncturedCollarEmbeddings.regularParameters P) := by rwa [parameter_source] at hx
  have hs := actual_timelike_critical_potential_simple_root P inner z V hμ hcrit
  have hR := (C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).2.2 z V
  rw [(C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).1 (.ef c) x hx,
    C2KerrAttachedRadius.radius_parameter_return P (.ef c) x hx] at hR
  dsimp only [C2GlobalCarterQuadraticIntegral.localSigma,C2GlobalCarterQuadraticIntegral.localRadius,
    C2KerrAttachedRadius.representative,C2KerrAttachedRadius.coordinate] at hR
  have hdr := C2KerrAttachedRadius.old_radius_mfderiv P c x hxR Y
  change radiusDifferential P z V=X.1 1 at hdr
  rw [hdr,hr,hs.2.2.1] at hR
  have hXr : X.1 1=0 := by
    have hp : 0<(rootRadius P inner)^2+P.a^2*(x.2:E3) 2^2 := by
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (root_data P inner).1)
        (mul_nonneg (sq_nonneg P.a) (sq_nonneg _))
    have hp2 := sq_pos_of_pos hp
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hR).resolve_left (ne_of_gt hp2))
  have hf := old_massK_factor P c x hxR X
  rw [hr,(root_data P inner).2.1,hXr] at hf
  have hm : nativeMass P z V= -signedKerr (chartSign c) P.M P.a x X X :=
    congrArg Neg.neg (oldEF_metric_return P c x hxR Y Y)
  have hK := (C2GlobalCarterQuadraticIntegral.actual_global_carter_return P).2.1 (.ef c) x hx Y Y
  have hB := hs.2.1
  rw [hm,hK] at hB
  change 0<(-signedKerr (chartSign c) P.M P.a x X X)*(rootRadius P inner)^2+
    C2GlobalCarterQuadraticIntegral.fiberK P (.ef c) x X X at hB
  nlinarith only [hf,hB]

/-- Private contact bridge. Every ACTUAL critical timelike contact with the
selected horizon is on that root family's actual bifurcation sphere.
No old EF horizon contact is possible. This locates contact POINTS; it
does not assert contact isolation, eventual retention, tag stability or a
source-position endpoint. Full native tangents and sphere poles retained. -/
private theorem actual_critical_horizon_contact_is_bifurcation (inner : Bool)
    (z : Attached P) (V : GlobalNative P z)
    (hr : C2KerrAttachedHausdorff.attachedRadius P z=rootRadius P inner)
    (hμ : 0<nativeMass P z V)
    (hcrit : nativeEnergy P z V-C2KerrAttachedTimeFlow.rootOmega P inner*nativePhi P z V=0) :
    ∃ k : ℤ,∃ p : Sphere,z=Sum.inr ((inner,k),p) := by
  cases z with
  | inl q =>
    obtain ⟨c,x,hx⟩ := chartInto_cover (C2KerrPuncturedCollarEmbeddings.regularParameters P) q
    have hp : parameter P (.ef c) x.val=Sum.inl q :=
      (parameter_apply P (.ef c) x).trans (congrArg (old P) hx)
    rw [←hp] at hr hμ hcrit
    have hsource : x.val∈(parameter P (.ef c)).source := by rw [parameter_source]; exact x.property
    obtain ⟨Y,hY⟩ := (parameter_derivative_bijective P (.ef c) x.val hsource).2 V
    rw [←hY] at hμ hcrit
    rw [C2KerrAttachedRadius.radius_parameter_return P (.ef c) x.val hsource] at hr
    exact False.elim (critical_old_horizon_impossible P inner c x.val hsource Y hr hμ hcrit)
  | inr tp =>
    rcases tp with ⟨⟨j,k⟩,p⟩
    rw [C2KerrAttachedHausdorff.attachedRadius_corner] at hr
    have hj : j=inner := by
      by_contra h
      have ho : rm P.M P.a<rp P.M P.a := C2KerrOuterBifurcation.radii_order P
      cases j <;> cases inner
      · exact h rfl
      · change rp P.M P.a=rm P.M P.a at hr
        linarith only [ho,hr]
      · change rm P.M P.a=rp P.M P.a at hr
        linarith only [ho,hr]
      · exact h rfl
    subst j
    exact ⟨k,p,rfl⟩

-- Actual sheet/tag inverse: this proves the geometric return, but its
-- hypotheses must still be EARNED along the native critical curve.
private def inversePositive (inner : Bool) (c : Chart) : Bool :=
  if inner then if c.1 then !c.2.2 else c.2.2 else !c.2.2
private def inverseCollar (inner : Bool) (c : Chart) : Space → Space :=
  if inner then C2KerrInnerEFCharts.inverseEF P c.1 (inversePositive inner c)
  else C2KerrOuterEFCharts.inverseEF P c.1 (inversePositive inner c)
private def inverseTarget (inner : Bool) : Set Space :=
  if inner then C2KerrInnerEFCharts.target P else C2KerrOuterEFCharts.target P

private theorem inverse_label (inner : Bool) (c : Chart) :
    C2KerrPuncturedCollarEmbeddings.label inner (cornerIndex inner c)
      c.1 (inversePositive inner c)=c := by
  rcases c with ⟨incoming,k,side⟩
  cases inner <;> cases incoming <;> cases side
  all_goals try rfl
  all_goals
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change k+1-1=k
        omega
      · rfl

private theorem inverse_point_data (inner : Bool) (c : Chart) (y : Space)
    (hy : y∈inverseTarget P inner) :
    inverseCollar P inner c y∈(C2KerrPuncturedCollarEmbeddings.patch P inner c.1 (inversePositive inner c)).source ∧
    C2KerrPuncturedCollarEmbeddings.pointMap P inner c.1 (inverseCollar P inner c y)=y := by
  cases inner
  · exact ⟨C2KerrOuterEFCharts.inverse_mem_source P _ _ y hy,
      C2KerrOuterEFCharts.ef_inverseEF P _ _ y hy⟩
  · exact ⟨C2KerrInnerEFCharts.inverse_mem_source P _ _ y hy,
      C2KerrInnerEFCharts.ef_inverseEF P _ _ y hy⟩

private theorem actual_inverse_collar_return (inner : Bool) (c : Chart) (y : Space)
    (hy : y∈(parameter P (.ef c)).source) (ht : y∈inverseTarget P inner)
    (hshrink : inverseCollar P inner c y∈collarSet P inner) :
    parameter P (.corner (inner,cornerIndex inner c)) (inverseCollar P inner c y)=
      parameter P (.ef c) y := by
  let x := inverseCollar P inner c y
  let tag : Tag := (inner,cornerIndex inner c)
  have hd := inverse_point_data P inner c y ht
  have hn := C2KerrPuncturedCollarEmbeddings.selected_ne P inner c.1 (inversePositive inner c) x hd.1
  have hnc : ¬isCorner x := by
    intro h
    apply hn
    cases c.1 <;>
      dsimp only [C2KerrPuncturedCollarEmbeddings.selectedCoord] <;>
      first | exact h.1 | exact h.2
  let xp : Punctured P inner := ⟨x,hshrink,hnc⟩
  have he := C2KerrPuncturedCollarEmbeddings.puncturedMap_eq_leaf P inner
    (cornerIndex inner c) (baseInclusion P inner xp) c.1 (inversePositive inner c) hd.1
  have hreg : C2KerrPuncturedCollarEmbeddings.regularEFPoint P inner c.1 (inversePositive inner c) ⟨x,hd.1⟩=
      (⟨y,by rwa [parameter_source] at hy⟩ : Regular (C2KerrPuncturedCollarEmbeddings.regularParameters P)) := by
    apply Subtype.ext
    rw [C2KerrPuncturedCollarEmbeddings.regularEFPoint_val]
    exact hd.2
  rw [parameter_apply P (.corner tag) ⟨x,hshrink⟩]
  change fullChart P tag ⟨x,hshrink⟩=parameter P (.ef c) y
  rw [show (⟨x,hshrink⟩ : Collar P inner)=collarInclusion P inner xp from rfl,
    fullChart_punctured]
  dsimp only [attach,Function.comp_apply,tag]
  rw [he]
  dsimp only [C2KerrPuncturedCollarEmbeddings.leafMap,Function.comp_apply]
  rw [inverse_label]
  change old P (chartInto (C2KerrPuncturedCollarEmbeddings.regularParameters P) c
    (C2KerrPuncturedCollarEmbeddings.regularEFPoint P inner c.1 (inversePositive inner c) ⟨x,hd.1⟩))=
    parameter P (.ef c) y
  rw [hreg]
  exact (parameter_apply P (.ef c)
    (⟨y,by rwa [parameter_source] at hy⟩ : Regular (C2KerrPuncturedCollarEmbeddings.regularParameters P))).symm

private theorem inverse_eventually_applicable (inner : Bool) (c : Chart)
    (y : ℝ → Space) (τ : ℝ)
    (hr : Tendsto (fun t => (y t).1 1) (𝓝[<] τ) (𝓝 (rootRadius P inner))) :
    ∀ᶠ t in 𝓝[<] τ,y t∈inverseTarget P inner ∧
      inverseCollar P inner c (y t)∈collarSet P inner := by
  cases inner
  · have hb : C2KerrOuterBifurcation.outer P∈C2KerrOuterEFCharts.radialBand P :=
      C2KerrOuterEFCharts.horizon_in_target P 0 north
    have hband := hr.eventually ((C2KerrOuterEFCharts.radialBand_open P).mem_nhds hb)
    have hF := (C2KerrOuterBifurcation.radialF_analytic_outer P).continuousAt.tendsto.comp hr
    have hF0 : C2KerrOuterBifurcation.radialF P (rootRadius P false)=0 := by
      change C2KerrOuterBifurcation.radialF P (C2KerrOuterBifurcation.outer P)=0
      dsimp only [C2KerrOuterBifurcation.radialF,rootRadius,C2KerrOuterBifurcation.outer]
      ring
    change Tendsto (fun t => C2KerrOuterBifurcation.radialF P ((y t).1 1))
      (𝓝[<] τ) (𝓝 (C2KerrOuterBifurcation.radialF P (rootRadius P false))) at hF
    rw [hF0] at hF
    have hsmall := Filter.Tendsto.eventually_lt_const
      (by simpa (config := {congrConsts := false}) using size_positive P false) hF.abs
    filter_upwards [hband,hsmall] with t ht hs
    refine ⟨ht,?_⟩
    change |C2KerrOuterBifurcation.sCoord
      (C2KerrOuterEFCharts.inverseNull P c.1 (inversePositive false c) (y t).1)|<size P false
    rw [C2KerrOuterEFCharts.inverse_sCoord]
    exact hs
  · have hb : C2KerrInnerBifurcation.center P∈C2KerrInnerEFCharts.radialBand P :=
      C2KerrInnerEFCharts.horizon_in_target P 0 north
    have hband := hr.eventually ((C2KerrInnerEFCharts.radialBand_open P).mem_nhds hb)
    have hF := (C2KerrInnerBifurcation.radialF_analytic_center P).continuousAt.tendsto.comp hr
    have hF0 : C2KerrInnerBifurcation.radialF P (rootRadius P true)=0 := by
      change C2KerrInnerBifurcation.radialF P (C2KerrInnerBifurcation.center P)=0
      dsimp only [C2KerrInnerBifurcation.radialF,rootRadius,C2KerrInnerBifurcation.center]
      ring
    change Tendsto (fun t => C2KerrInnerBifurcation.radialF P ((y t).1 1))
      (𝓝[<] τ) (𝓝 (C2KerrInnerBifurcation.radialF P (rootRadius P true))) at hF
    rw [hF0] at hF
    have hsmall := Filter.Tendsto.eventually_lt_const
      (by simpa (config := {congrConsts := false}) using size_positive P true) hF.abs
    filter_upwards [hband,hsmall] with t ht hs
    refine ⟨ht,?_⟩
    change |C2KerrInnerBifurcation.sCoord
      (C2KerrInnerEFCharts.inverseNull P c.1 (inversePositive true c) (y t).1)|<size P true
    rw [C2KerrInnerEFCharts.inverse_sCoord]
    exact hs

private theorem radius_curve_derivative (δ : ℝ → Attached P) (t : ℝ)
    (hδ : MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel δ t) :
    HasDerivAt (C2KerrAttachedHausdorff.attachedRadius P ∘ δ)
      (radiusDifferential P (δ t) (nativeVelocity P δ t)) t := by
  have hr : MDifferentiableAt ProductModel 𝓘(ℝ,ℝ) (C2KerrAttachedHausdorff.attachedRadius P) (δ t) :=
    (C2KerrAttachedRadius.attachedRadius_analytic P).contMDiffAt.mdifferentiableAt (by norm_num)
  have hd := (hr.hasMFDerivAt.comp t hδ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  dsimp only [radiusDifferential,nativeVelocity] at hd ⊢
  simpa (config := {congrConsts := false}) only [Function.comp_apply,ContinuousLinearMap.comp_apply] using hd

private theorem actual_critical_nonroot_tail
    (inner : Bool) (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base τ : ℝ) (hbase : base<τ) (hpre : Ico base τ⊆J)
    (hr : Tendsto (fun t => C2KerrAttachedHausdorff.attachedRadius P (δ t))
      (𝓝[<] τ) (𝓝 (rootRadius P inner)))
    (hμ : 0<C2NativeNoetherConstants.massSquared P δ base)
    (hcrit : C2NativeNoetherConstants.energy P δ base-
      C2KerrAttachedTimeFlow.rootOmega P inner*C2NativeNoetherConstants.axialMomentum P δ base=0) :
    ∃ b : ℝ,base≤b ∧ b<τ ∧ ∀ t∈Ico b τ,
      C2KerrAttachedHausdorff.attachedRadius P (δ t)≠rp P.M P.a ∧
      C2KerrAttachedHausdorff.attachedRadius P (δ t)≠rm P.M P.a := by
  let R := C2KerrAttachedHausdorff.attachedRadius P ∘ δ
  let h := rootRadius P inner
  let μ := C2NativeNoetherConstants.massSquared P δ base
  let E := C2NativeNoetherConstants.energy P δ base
  let Φ := C2NativeNoetherConstants.axialMomentum P δ base
  let Q := nativeQReadout P δ base
  let K := nativeKReadout P δ base
  let ε : ℝ := if inner then 1 else -1
  let r : ℝ → ℝ := fun t => ε*(R t-h)
  let d : ℝ → ℝ := fun t => ε*deriv R t
  have hε : ε≠0 := by cases inner <;> norm_num [ε]
  have hs := actual_timelike_critical_potential_simple_root P inner (δ base) (nativeVelocity P δ base) hμ hcrit
  have hQ : Q=K-(Φ-P.a*E)^2 := by dsimp only [Q,K,E,Φ,C2NativeNoetherConstants.energy,C2NativeNoetherConstants.axialMomentum,nativeQReadout,nativeKReadout,globalQ,nativeEnergy,nativePhi]; ring
  have hfactor : radialFactor P.M P.a μ E Φ Q h h≠0 := by
    rw [factor_at_root,hQ,(critical_algebra P inner μ E Φ K hcrit).2]
    have hn : -2*(h-P.M)*(μ*h^2+K)≠0 := hs.2.2.2.2
    convert hn using 1 <;> ring
  have hfc : Continuous (radialFactor P.M P.a μ E Φ Q h) := by
    change Continuous (fun r : ℝ => radialFactor P.M P.a μ E Φ Q h r)
    dsimp only [radialFactor]
    fun_prop
  have hfn : ∀ᶠ t in 𝓝[<] τ,radialFactor P.M P.a μ E Φ Q h (R t)≠0 :=
    (hfc.continuousAt.tendsto.comp hr).eventually (eventually_ne_nhds hfactor)
  have hside := actual_critical_horizon_eventual_radial_side P inner δ J hJ hδ haff base τ hbase hpre hr hμ hcrit
  have hhalf : ∀ᶠ t in 𝓝[<] τ,radialHalf P inner (R t) := by
    cases inner
    · exact hr.eventually (Ioi_mem_nhds (midpoint_bounds P).2)
    · exact hr.eventually (Iio_mem_nhds (midpoint_bounds P).1)
  have hall : ∀ᶠ t in 𝓝[<] τ,t∈Ico base τ ∧
      radialFactor P.M P.a μ E Φ Q h (R t)≠0 ∧
      (h-P.M)*(R t-h)≤0 ∧ radialHalf P inner (R t) := by
    filter_upwards [Ioo_mem_nhdsLT hbase,hfn,hside,hhalf] with t ht hf hs hh
    exact ⟨⟨ht.1.le,ht.2⟩,hf,hs,hh⟩
  obtain ⟨b,hb,hT⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hall
  have hbaseb := (hT (left_mem_Ico.mpr hb)).1.1
  have hconst : ∀ t∈Ico b τ,
      C2NativeNoetherConstants.massSquared P δ t=μ ∧
      C2NativeNoetherConstants.energy P δ t=E ∧
      C2NativeNoetherConstants.axialMomentum P δ t=Φ ∧ nativeQReadout P δ t=Q := by
    intro t ht
    have ht0 := (hT ht).1
    have hclosed : Icc base t⊆J := fun u hu => hpre ⟨hu.1,hu.2.trans_lt ht.2⟩
    have hn := (C2NativeNoetherConstants.actual_native_constants_conserved P δ J hJ hδ haff).2
      base t base (left_mem_Icc.mpr ht0.1) hclosed t (right_mem_Icc.mpr ht0.1)
    have hc := C2GlobalCarterQuadraticIntegral.actual_native_carter_closed_conservation
      P δ J hJ hδ haff base t base (left_mem_Icc.mpr ht0.1) hclosed t (right_mem_Icc.mpr ht0.1)
    exact ⟨hn.1,hn.2.1,hn.2.2,hc.2⟩
  have hRd : ∀ t∈Ico b τ,HasDerivAt R (deriv R t) t := by
    intro t ht
    exact (radius_curve_derivative P δ t
      ((hδ.contMDiffAt (hJ.mem_nhds (hpre (hT ht).1))).mdifferentiableAt (by norm_num))).differentiableAt.hasDerivAt
  have hnonneg : ∀ t∈Ico b τ,0≤r t := by
    intro t ht
    have hs := (hT ht).2.2.1
    have hsum := root_sum P.M P.a
    have ho : rm P.M P.a<rp P.M P.a := C2KerrOuterBifurcation.radii_order P
    cases inner
    · change (rp P.M P.a-P.M)*(R t-rp P.M P.a)≤0 at hs
      change 0≤ -1*(R t-rp P.M P.a)
      have hp : 0<rp P.M P.a-P.M := by linarith only [hsum,ho]
      nlinarith only [hs,hp]
    · change (rm P.M P.a-P.M)*(R t-rm P.M P.a)≤0 at hs
      change 0≤1*(R t-rm P.M P.a)
      have hp : 0<P.M-rm P.M P.a := by linarith only [hsum,ho]
      nlinarith only [hs,hp]
  have hlim : Tendsto r (𝓝[<] τ) (𝓝 (0:ℝ)) := by
    have hrh : Tendsto R (𝓝[<] τ) (𝓝 h) := hr
    simpa (config := {congrConsts := false}) only [sub_self,mul_zero] using (hrh.sub_const h).const_mul ε
  have hderiv : ∀ t∈Ico b τ,HasDerivAt r (d t) t := fun t ht => ((hRd t ht).sub_const h).const_mul ε
  have hnonzero : ∀ t∈Ico b τ,r t≠0 → d t≠0 := by
    intro t ht hrt hdt
    have hdt0 : deriv R t=0 := (mul_eq_zero.mp hdt).resolve_left hε
    have hdr0 : radiusDifferential P (δ t) (nativeVelocity P δ t)=0 := by
      rw [←(radius_curve_derivative P δ t
        ((hδ.contMDiffAt (hJ.mem_nhds (hpre (hT ht).1))).mdifferentiableAt (by norm_num))).deriv]
      exact hdt0
    have hR := (C2GlobalNativeRadialBounds.actual_all_native_radial_identity P).2.2 (δ t) (nativeVelocity P δ t)
    have hn := hconst t ht
    change (globalSigma P (δ t))^2*(radiusDifferential P (δ t) (nativeVelocity P δ t))^2=
      radialPotential P.M P.a (C2NativeNoetherConstants.massSquared P δ t)
        (C2NativeNoetherConstants.energy P δ t) (C2NativeNoetherConstants.axialMomentum P δ t)
        (nativeQReadout P δ t) (R t) at hR
    rw [hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,hdr0,zero_pow (by norm_num),mul_zero] at hR
    have hf := difference_factor P.M P.a μ E Φ Q h (R t)
    have hroot : radialPotential P.M P.a μ E Φ Q h=0 := hs.2.2.1
    rw [hroot,sub_zero,←hR] at hf
    have hz : R t-h=0 := (mul_eq_zero.mp hf.symm).resolve_right (hT ht).2.1
    exact hrt (by dsimp only [r]; rw [hz,mul_zero])
  have hturn : ∀ t∈Ico b τ,r t=0 → ∃ A,HasDerivAt d A t ∧ 0<A := by
    intro t ht hrt
    have hRh : R t=h := sub_eq_zero.mp ((mul_eq_zero.mp hrt).resolve_left hε)
    have hn := hconst t ht
    have hμt : 0<nativeMass P (δ t) (nativeVelocity P δ t) := by
      change 0<C2NativeNoetherConstants.massSquared P δ t
      rw [hn.1]
      exact hμ
    have hct : nativeEnergy P (δ t) (nativeVelocity P δ t)-
        C2KerrAttachedTimeFlow.rootOmega P inner*nativePhi P (δ t) (nativeVelocity P δ t)=0 := by
      change C2NativeNoetherConstants.energy P δ t-
        C2KerrAttachedTimeFlow.rootOmega P inner*C2NativeNoetherConstants.axialMomentum P δ t=0
      rw [hn.2.1,hn.2.2.1]
      exact hcrit
    obtain ⟨k,p,hpoint⟩ := actual_critical_horizon_contact_is_bifurcation P inner (δ t)
      (nativeVelocity P δ t) hRh hμt hct
    have htimelike : metric P (δ t) (nativeVelocity P δ t) (nativeVelocity P δ t)<0 := by
      change 0< -metric P (δ t) (nativeVelocity P δ t) (nativeVelocity P δ t) at hμt
      linarith only [hμt]
    obtain ⟨hzero,A,hA,hAsign⟩ := C2CriticalCornerTurning.actual_timelike_corner_radial_force
      P inner k p δ J hJ hδ t (hpre (hT ht).1) hpoint htimelike
    refine ⟨ε*A,hA.const_mul ε,?_⟩
    cases inner
    · change A<0 at hAsign
      change 0< -1*A
      linarith only [hAsign]
    · change 0<A at hAsign
      change 0<1*A
      linarith only [hAsign]
  have hpaid := C2CriticalCornerTurning.nonnegative_simple_turning_no_contact
    r d b τ hb hnonneg hlim hderiv hnonzero hturn
  refine ⟨b,hbaseb,hb,?_⟩
  intro t ht
  have hne : R t≠h := by
    intro hrt
    have hp := (hpaid t ht).1
    dsimp only [r] at hp
    rw [hrt,sub_self,mul_zero] at hp
    exact (lt_irrefl 0) hp
  have hh := (hT ht).2.2.2
  have hm := midpoint_bounds P
  cases inner
  · refine ⟨hne,?_⟩
    intro he
    change C2KerrCornerAttachment.midpoint P<R t at hh
    change R t=rm P.M P.a at he
    rw [he] at hh
    linarith only [hh,hm.1]
  · refine ⟨?_,hne⟩
    intro he
    change R t<C2KerrCornerAttachment.midpoint P at hh
    change R t=rp P.M P.a at he
    rw [he] at hh
    linarith only [hh,hm.2]

private theorem inverse_product_limit (inner : Bool) (c : Chart) (y : ℝ → Space)
    (τ : ℝ) (hr : Tendsto (fun t => (y t).1 1) (𝓝[<] τ) (𝓝 (rootRadius P inner))) :
    Tendsto (fun t => s (inverseCollar P inner c (y t))) (𝓝[<] τ) (𝓝 (0:ℝ)) := by
  cases inner
  · have hf := (C2KerrOuterBifurcation.radialF_analytic_outer P).continuousAt.tendsto.comp hr
    have he : (fun t => s (inverseCollar P false c (y t)))=
        (fun t => C2KerrOuterBifurcation.radialF P ((y t).1 1)) := by
      funext t
      exact C2KerrOuterEFCharts.inverse_sCoord P c.1 (inversePositive false c) (y t).1
    rw [he]
    dsimp only [C2KerrOuterBifurcation.radialF,rootRadius,C2KerrOuterBifurcation.outer] at hf
    simpa (config := {congrConsts := false}) only [sub_self,zero_mul] using hf
  · have hf := (C2KerrInnerBifurcation.radialF_analytic_center P).continuousAt.tendsto.comp hr
    have he : (fun t => s (inverseCollar P true c (y t)))=
        (fun t => C2KerrInnerBifurcation.radialF P ((y t).1 1)) := by
      funext t
      exact C2KerrInnerEFCharts.inverse_sCoord P c.1 (inversePositive true c) (y t).1
    rw [he]
    dsimp only [C2KerrInnerBifurcation.radialF,rootRadius,C2KerrInnerBifurcation.center] at hf
    simpa (config := {congrConsts := false}) only [sub_self,zero_mul] using hf

/-- Public target 3. Actual critical native endpoint preparation: EARN a single actual
root/integer FULL collar and native C2 inverse tail, excluding both null
axes there and with actual product s=-UV tending to zero. P5416's actual
corner force pays the no-contact step; P5403's public connected theorem
pays the EF sheet. NO retention/coordinate-limit/speed input is supplied.
Individual U,V/sphere limits remain a distinct unpaid endpoint step. -/
theorem actual_critical_horizon_full_collar_tail
    (inner : Bool) (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base τ : ℝ) (hbase : base<τ) (hpre : Ico base τ⊆J)
    (hr : Tendsto (fun t => C2KerrAttachedHausdorff.attachedRadius P (δ t))
      (𝓝[<] τ) (𝓝 (rootRadius P inner)))
    (hμ : 0<C2NativeNoetherConstants.massSquared P δ base)
    (hcrit : C2NativeNoetherConstants.energy P δ base-
      C2KerrAttachedTimeFlow.rootOmega P inner*C2NativeNoetherConstants.axialMomentum P δ base=0) :
    ∃ b : ℝ,∃ k : ℤ,∃ q : ℝ → Space,base≤b ∧ b<τ ∧
      ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 q (Ioo b τ) ∧
      (∀ t∈Ioo b τ,q t∈collarSet P inner ∧
        parameter P (.corner (inner,k)) (q t)=δ t ∧ s (q t)≠0) ∧
      Tendsto (fun t => s (q t)) (𝓝[<] τ) (𝓝 (0:ℝ)) := by
  obtain ⟨a,hbasea,ha,hnonroot⟩ := actual_critical_nonroot_tail P inner δ J hJ hδ haff base τ hbase hpre hr hμ hcrit
  have hsub : Ico a τ⊆J := fun t ht => hpre ⟨hbasea.trans ht.1,ht.2⟩
  obtain ⟨sheet,hsheet⟩ := C2NonrootNativeEndpoint.actual_connected_nonroot_ef_retention
    P δ (Ico a τ) (isConnected_Ico ha) (hδ.continuousOn.mono hsub) hnonroot true
  let c : Chart := (true,sheet)
  let e := parameter P (.ef c)
  let y : ℝ → Space := e.symm ∘ δ
  have hys : ∀ t∈Ico a τ,y t∈e.source := fun t ht => e.map_target (hsheet t ht)
  have hyp : ∀ t∈Ico a τ,e (y t)=δ t := fun t ht => e.right_inv (hsheet t ht)
  have hyR : (fun t => (y t).1 1)=ᶠ[𝓝[<] τ]
      (fun t => C2KerrAttachedHausdorff.attachedRadius P (δ t)) := by
    filter_upwards [Ioo_mem_nhdsLT ha] with t ht
    have h := C2KerrAttachedRadius.radius_parameter_return P (.ef c) (y t) (hys t ⟨ht.1.le,ht.2⟩)
    rw [hyp t ⟨ht.1.le,ht.2⟩] at h
    exact h.symm
  have hyr := hr.congr' hyR.symm
  have happ := inverse_eventually_applicable P inner c y τ hyr
  obtain ⟨l,hl,happ⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp happ
  let b := max a l
  let k := cornerIndex inner c
  let q : ℝ → Space := inverseCollar P inner c ∘ y
  have hb : b<τ := max_lt ha hl
  have hba : a≤b := le_max_left _ _
  have hbl : l≤b := le_max_right _ _
  have hdata : ∀ t∈Ioo b τ,q t∈collarSet P inner ∧
      parameter P (.corner (inner,k)) (q t)=δ t ∧ s (q t)≠0 := by
    intro t ht
    have hta : t∈Ico a τ := ⟨hba.trans ht.1.le,ht.2⟩
    have htl : t∈Ico l τ := ⟨hbl.trans ht.1.le,ht.2⟩
    have hd := happ htl
    have hpoint := (actual_inverse_collar_return P inner c (y t) (hys t hta) hd.1 hd.2).trans (hyp t hta)
    refine ⟨hd.2,hpoint,?_⟩
    intro hs0
    have hsource : q t∈(parameter P (.corner (inner,k))).source := by rw [parameter_source]; exact hd.2
    have hrad := C2KerrAttachedRadius.radius_parameter_return P (.corner (inner,k)) (q t) hsource
    have hreturn : parameter P (.corner (inner,k)) (q t)=δ t := hpoint
    rw [hreturn] at hrad
    dsimp only [C2KerrAttachedRadius.representative] at hrad
    rw [hs0,inverse_zero] at hrad
    cases inner
    · exact (hnonroot t hta).1 hrad
    · exact (hnonroot t hta).2 hrad
  have hq : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 q (Ioo b τ) := by
    intro t ht
    let f := parameter P (.corner (inner,k))
    have hsource : q t∈f.source := by rw [parameter_source]; exact (hdata t ht).1
    have htarget : δ t∈f.target := by rw [←(hdata t ht).2.1]; exact f.map_source hsource
    have he : q=ᶠ[𝓝 t](f.symm ∘ δ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      have hsu : q u∈f.source := by rw [parameter_source]; exact (hdata u hu).1
      change q u=f.symm (δ u)
      rw [←(hdata u hu).2.1,f.left_inv hsu]
    have hI : ContMDiffAt ProductModel ProductModel 2 f.symm (δ t) :=
      (parameter_inverse_analyticAt P (.corner (inner,k)) (δ t) htarget).of_le le_top
    have hδt := hδ.contMDiffAt (hJ.mem_nhds (hpre ⟨hbasea.trans (hba.trans ht.1.le),ht.2⟩))
    exact ((hI.comp t hδt).congr_of_eventuallyEq he).contMDiffWithinAt
  exact ⟨b,k,q,hbasea.trans hba,hb,hq,hdata,inverse_product_limit P inner c y τ hyr⟩

private def profilePoint (z : ℝ × Sphere) : Space := (angles 1 (-z.1),z.2)
private def profileSigma (inner : Bool) (z : ℝ × Sphere) : ℝ :=
  C2GlobalCarterQuadraticIntegral.localSigma P (.corner (inner,0)) (profilePoint z)
private def profileC (inner : Bool) (z : ℝ × Sphere) : ℝ :=
  -collarC0 P inner (profilePoint z)+2*z.1*collarAA P inner (profilePoint z)
private def profileCC (inner : Bool) (z : ℝ × Sphere) : ℝ := collarCC P inner (profilePoint z)
private def profileBeta (inner : Bool) (z : ℝ × Sphere) : ℝ :=
  C2GlobalCarterQuadraticIntegral.collarBeta P inner (profilePoint z)
private def profileDet (inner : Bool) (z : ℝ × Sphere) : ℝ :=
  profileC P inner z*(profileSigma P inner z+P.a^2*q z.2)-
    2*z.1*profileCC P inner z*profileBeta P inner z*q z.2

private theorem profile_continuity (inner : Bool) (z : ℝ × Sphere) (hz : |z.1|<size P inner) :
    ContinuousAt (profileSigma P inner) z ∧ ContinuousAt (profileC P inner) z ∧
    ContinuousAt (profileCC P inner) z ∧ ContinuousAt (profileBeta P inner) z ∧
    ContinuousAt (profileDet P inner) z := by
  let x := profilePoint z
  have hs : s x=z.1 := by
    dsimp only [x,profilePoint,s,angles]
    simp (config := {congrConsts := true}) only [Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,neg_neg]
  have hx : x∈collarSet P inner := by change |s x|<_; rw [hs]; exact hz
  have hb := (shrink_spec P inner x hx).1
  have hp : ContinuousAt (fun w : ℝ × Sphere => (w.2:E3) 2) z := by fun_prop
  have hq : ContinuousAt (fun w : ℝ × Sphere => q w.2) z := by
    have he : (fun w : ℝ × Sphere => q w.2)=(fun w => 1-(w.2:E3) 2^2) := funext fun w => q_eq w.2
    rw [he]
    fun_prop
  cases inner
  · have hc := C2KerrOuterEFCharts.subcollar_subset P hb
    have hsc : |z.1|<C2KerrOuterBifurcation.collarSize P := by
      change |-( (1:ℝ)*(-z.1))|<C2KerrOuterBifurcation.collarSize P at hc
      simpa (config := {congrConsts := false}) only [one_mul,neg_neg] using hc
    have hr := (C2KerrOuterBifurcation.radius_collar P z.1 hsc).2.2.continuousAt.comp continuous_fst.continuousAt
    have hgap := (C2KerrOuterBifurcation.radius_collar P z.1 hsc).2.1
    have hE : ContinuousAt (fun w : ℝ × Sphere => C2KerrOuterBifurcation.E P
        (C2KerrOuterBifurcation.radius P w.1)) z :=
      ContinuousAt.comp (f := fun w : ℝ × Sphere => C2KerrOuterBifurcation.radius P w.1)
        (C2KerrOuterBifurcation.E_analytic P _ hgap).continuousAt hr
    have hEn := ne_of_gt (C2KerrOuterBifurcation.E_positive P (C2KerrOuterBifurcation.radius P z.1))
    have hκ := ne_of_gt (C2KerrOuterBifurcation.kappa_positive P)
    have hR := ne_of_gt (C2KerrOuterBifurcation.R_positive P (C2KerrOuterBifurcation.radius P z.1))
    have hSigma := ne_of_gt (C2KerrOuterBifurcation.Sigma_positive P _
      ((C2KerrOuterBifurcation.radii_positive P).1.trans hgap) z.2)
    have hR2 := pow_ne_zero 2 hR
    have hd0 : 2*(C2KerrOuterBifurcation.kappa P)^2*
        (C2KerrOuterBifurcation.R P (C2KerrOuterBifurcation.radius P z.1))^2*
        C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.radius P z.1)≠0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hκ)) hR2) hEn
    have hdA : 4*(C2KerrOuterBifurcation.kappa P)^2*
        (C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.radius P z.1))^2≠0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hκ)) (pow_ne_zero 2 hEn)
    have hdC : 2*C2KerrOuterBifurcation.kappa P*
        C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.radius P z.1)≠0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hκ) hEn
    have hbase : ContinuousAt (profileSigma P false) z ∧ ContinuousAt (profileC P false) z ∧
        ContinuousAt (profileCC P false) z ∧ ContinuousAt (profileBeta P false) z := by
      refine ⟨?_,?_,?_,?_⟩ <;>
        (first
          | change ContinuousAt (fun w : ℝ × Sphere => profileSigma P false w) z
          | change ContinuousAt (fun w : ℝ × Sphere => profileC P false w) z
          | change ContinuousAt (fun w : ℝ × Sphere => profileCC P false w) z
          | change ContinuousAt (fun w : ℝ × Sphere => profileBeta P false w) z) <;>
        dsimp only [profileSigma,profileC,profileCC,profileBeta,profilePoint,collarC0,collarAA,collarCC,
          C2GlobalCarterQuadraticIntegral.localSigma,C2GlobalCarterQuadraticIntegral.localRadius,
          C2GlobalCarterQuadraticIntegral.collarBeta,radialInverse,s,
          C2KerrOuterBifurcation.c0,C2KerrOuterBifurcation.aa,C2KerrOuterBifurcation.cc,
          C2KerrOuterBifurcation.W1,C2KerrOuterBifurcation.J2,C2KerrOuterBifurcation.L,
          C2KerrOuterBifurcation.b1,C2KerrOuterBifurcation.Sigma,C2KerrOuterBifurcation.R,
          C2KerrOuterBifurcation.rr,C2KerrOuterBifurcation.productS,angles] <;>
        (try simp (config := {congrConsts := true}) only [if_neg Bool.false_eq_true_eq_False,if_pos rfl,ite_false,ite_true,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,neg_neg]) <;>
        fun_prop (disch := assumption)
    refine ⟨hbase.1,hbase.2.1,hbase.2.2.1,hbase.2.2.2,?_⟩
    have hSig := hbase.1
    have hC := hbase.2.1
    have hCC := hbase.2.2.1
    have hBeta := hbase.2.2.2
    change ContinuousAt (fun w : ℝ × Sphere => profileC P false w*
      (profileSigma P false w+P.a^2*q w.2)-
      2*w.1*profileCC P false w*profileBeta P false w*q w.2) z
    fun_prop
  · have hc := C2KerrInnerEFCharts.subcollar_subset P hb
    have hsc : |z.1|<C2KerrInnerBifurcation.collarSize P := by
      change |-( (1:ℝ)*(-z.1))|<C2KerrInnerBifurcation.collarSize P at hc
      simpa (config := {congrConsts := false}) only [one_mul,neg_neg] using hc
    have hr := (C2KerrInnerBifurcation.radius_collar P z.1 hsc).2.2.continuousAt.comp continuous_fst.continuousAt
    have hgap := (C2KerrInnerBifurcation.radius_collar P z.1 hsc).2.1
    have hE : ContinuousAt (fun w : ℝ × Sphere => C2KerrInnerBifurcation.E P
        (C2KerrInnerBifurcation.radius P w.1)) z :=
      ContinuousAt.comp (f := fun w : ℝ × Sphere => C2KerrInnerBifurcation.radius P w.1)
        (C2KerrInnerBifurcation.E_analytic P _ hgap).continuousAt hr
    have hEn := ne_of_gt (C2KerrInnerBifurcation.E_positive P (C2KerrInnerBifurcation.radius P z.1))
    have hκ := C2KerrInnerBifurcation.kappa_ne_zero P
    have hR := ne_of_gt (C2KerrInnerBifurcation.R_positive P (C2KerrInnerBifurcation.radius P z.1))
    have hSigma := ne_of_gt (C2KerrInnerBifurcation.Sigma_positive P _
      (C2KerrInnerBifurcation.radius_positive_collar P z.1 hsc) z.2)
    have hR2 := pow_ne_zero 2 hR
    have hd0 : 2*(C2KerrInnerBifurcation.kappa P)^2*
        (C2KerrInnerBifurcation.R P (C2KerrInnerBifurcation.radius P z.1))^2*
        C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.radius P z.1)≠0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hκ)) hR2) hEn
    have hdA : 4*(C2KerrInnerBifurcation.kappa P)^2*
        (C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.radius P z.1))^2≠0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hκ)) (pow_ne_zero 2 hEn)
    have hdC : 2*C2KerrInnerBifurcation.kappa P*
        C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.radius P z.1)≠0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hκ) hEn
    have hbase : ContinuousAt (profileSigma P true) z ∧ ContinuousAt (profileC P true) z ∧
        ContinuousAt (profileCC P true) z ∧ ContinuousAt (profileBeta P true) z := by
      refine ⟨?_,?_,?_,?_⟩ <;>
        (first
          | change ContinuousAt (fun w : ℝ × Sphere => profileSigma P true w) z
          | change ContinuousAt (fun w : ℝ × Sphere => profileC P true w) z
          | change ContinuousAt (fun w : ℝ × Sphere => profileCC P true w) z
          | change ContinuousAt (fun w : ℝ × Sphere => profileBeta P true w) z) <;>
        dsimp only [profileSigma,profileC,profileCC,profileBeta,profilePoint,collarC0,collarAA,collarCC,
          C2GlobalCarterQuadraticIntegral.localSigma,C2GlobalCarterQuadraticIntegral.localRadius,
          C2GlobalCarterQuadraticIntegral.collarBeta,radialInverse,s,
          C2KerrInnerBifurcation.c0,C2KerrInnerBifurcation.aa,C2KerrInnerBifurcation.cc,
          C2KerrInnerBifurcation.W1,C2KerrInnerBifurcation.J2,C2KerrInnerBifurcation.L,
          C2KerrInnerBifurcation.b1,C2KerrInnerBifurcation.Sigma,C2KerrInnerBifurcation.R,
          C2KerrInnerBifurcation.rr,C2KerrInnerBifurcation.productS,angles] <;>
        (try simp (config := {congrConsts := true}) only [if_neg Bool.false_eq_true_eq_False,if_pos rfl,ite_false,ite_true,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,neg_neg]) <;>
        fun_prop (disch := assumption)
    refine ⟨hbase.1,hbase.2.1,hbase.2.2.1,hbase.2.2.2,?_⟩
    have hSig := hbase.1
    have hC := hbase.2.1
    have hCC := hbase.2.2.1
    have hBeta := hbase.2.2.2
    change ContinuousAt (fun w : ℝ × Sphere => profileC P true w*
      (profileSigma P true w+P.a^2*q w.2)-
      2*w.1*profileCC P true w*profileBeta P true w*q w.2) z
    fun_prop

private theorem profiles_at_zero (inner : Bool) (p : Sphere) :
    profileSigma P inner (0,p)≠0 ∧ profileC P inner (0,p)≠0 ∧ profileDet P inner (0,p)≠0 := by
  have hr := root_data P inner
  have hSigma : 0<(rootRadius P inner)^2+P.a^2*(p:E3) 2^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hr.1) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hC : profileC P inner (0,p)≠0 := by
    cases inner
    · have hn := ne_of_gt (C2KerrOuterBifurcation.c0_positive P _ (C2KerrOuterBifurcation.radii_order P) p)
      dsimp only [profileC,profilePoint,collarC0,collarAA,C2KerrOuterBifurcation.rr,
        C2KerrOuterBifurcation.productS,angles]
      simp (config := {congrConsts := true}) only [if_neg Bool.false_eq_true_eq_False,if_pos rfl,ite_false,ite_true,Matrix.cons_val_zero,Matrix.cons_val_one,zero_mul,mul_zero,neg_zero,one_mul,C2KerrOuterBifurcation.radius_zero,add_zero]
      exact neg_ne_zero.mpr hn
    · have hn := ne_of_lt (C2KerrInnerBifurcation.c0_negative P _
        (C2KerrInnerBifurcation.radii_positive P).2 (C2KerrInnerBifurcation.radii_order P) p)
      dsimp only [profileC,profilePoint,collarC0,collarAA,C2KerrInnerBifurcation.rr,
        C2KerrInnerBifurcation.productS,angles]
      simp (config := {congrConsts := true}) only [if_neg Bool.false_eq_true_eq_False,if_pos rfl,ite_false,ite_true,Matrix.cons_val_zero,Matrix.cons_val_one,zero_mul,mul_zero,neg_zero,one_mul,C2KerrInnerBifurcation.radius_zero,add_zero]
      exact neg_ne_zero.mpr hn
  have hS : profileSigma P inner (0,p)=(rootRadius P inner)^2+P.a^2*(p:E3) 2^2 := by
    dsimp only [profileSigma,profilePoint,C2GlobalCarterQuadraticIntegral.localSigma,
      C2GlobalCarterQuadraticIntegral.localRadius,s,angles]
    simp (config := {congrConsts := true}) only [Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,neg_zero,one_mul,inverse_zero]
  refine ⟨by rw [hS]; exact ne_of_gt hSigma,hC,?_⟩
  have hsum : profileSigma P inner (0,p)+P.a^2*q p=(rootRadius P inner)^2+P.a^2 := by
    rw [hS,q_eq]
    ring
  dsimp only [profileDet]
  simp (config := {congrConsts := true}) only [zero_mul,mul_zero,sub_zero,hsum]
  exact mul_ne_zero hC (ne_of_gt (by nlinarith only [sq_nonneg P.a,sq_pos_of_pos hr.1]))

private def profileBound (inner : Bool) (z : ℝ × Sphere) : ℝ :=
  1+|profileC P inner z|+|(profileC P inner z)⁻¹|+|profileCC P inner z|+
    |profileBeta P inner z|+|(profileSigma P inner z)⁻¹|+|(profileDet P inner z)⁻¹|

private theorem uniform_critical_profiles (inner : Bool) :
    ∃ ε B : ℝ,0<ε ∧ ε<1 ∧ 1≤B ∧ ∀ s₀ : ℝ,|s₀|≤ε → ∀ p : Sphere,
      (profileSigma P inner (s₀,p)≠0 ∧ profileC P inner (s₀,p)≠0 ∧ profileDet P inner (s₀,p)≠0) ∧
      profileBound P inner (s₀,p)≤B := by
  let strip : Set (ℝ × Sphere) := {z | |z.1|<size P inner}
  let F : ℝ × Sphere → ℝ := fun z => profileSigma P inner z*profileC P inner z*profileDet P inner z
  have hstrip : IsOpen strip := isOpen_lt (continuous_fst.abs) continuous_const
  have hFc : ContinuousOn F strip := fun z hz =>
    (((profile_continuity P inner z hz).1.mul (profile_continuity P inner z hz).2.1).mul
      (profile_continuity P inner z hz).2.2.2.2).continuousWithinAt
  have hU : IsOpen (strip∩F ⁻¹' {x : ℝ | x≠0}) :=
    hFc.isOpen_inter_preimage hstrip (isOpen_ne_fun continuous_id continuous_const)
  have h0 : ({0}:Set ℝ) ×ˢ (univ:Set Sphere)⊆strip∩F ⁻¹' {x : ℝ | x≠0} := by
    rintro ⟨s₀,p⟩ ⟨hs,hp⟩
    have hs0 : s₀=0 := mem_singleton_iff.mp hs
    subst s₀
    have hn := profiles_at_zero P inner p
    refine ⟨?_,mul_ne_zero (mul_ne_zero hn.1 hn.2.1) hn.2.2⟩
    change |(0:ℝ)|<size P inner
    simpa (config := {congrConsts := false}) only [abs_zero] using size_positive P inner
  obtain ⟨U,V,hUo,hVo,h0U,hSV,hUV⟩ := generalized_tube_lemma
    isCompact_singleton (isCompact_univ : IsCompact (univ:Set Sphere)) hU h0
  have h0mem : (0:ℝ)∈U := h0U (mem_singleton 0)
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds h0mem)
  let ε := min (e/2) (1/2)
  have hε : 0<ε := lt_min (half_pos he) (by norm_num)
  have hclosed : Icc (-ε) ε ×ˢ (univ:Set Sphere)⊆strip∩F ⁻¹' {x : ℝ | x≠0} := by
    rintro ⟨s₀,p⟩ ⟨hs,hp⟩
    apply hUV
    refine ⟨hball ?_,hSV (mem_univ p)⟩
    change dist s₀ 0<e
    rw [Real.dist_eq,sub_zero]
    have hsmall : |s₀|≤ε := abs_le.mpr hs
    have hle : ε≤e/2 := min_le_left _ _
    linarith only [hsmall,hle,he]
  have hG : ContinuousOn (profileBound P inner) (Icc (-ε) ε ×ˢ (univ:Set Sphere)) := by
    intro z hz
    have hu := hclosed hz
    have hp := profile_continuity P inner z hu.1
    have hn : profileSigma P inner z≠0 ∧ profileC P inner z≠0 ∧ profileDet P inner z≠0 := by
      have hf := hu.2
      exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hf).1).1,
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hf).1).2,(mul_ne_zero_iff.mp hf).2⟩
    have hg : ContinuousAt (profileBound P inner) z :=
      (((((continuousAt_const.add hp.2.1.abs).add
      (hp.2.1.inv₀ hn.2.1).abs).add hp.2.2.1.abs).add hp.2.2.2.1.abs).add
      (hp.1.inv₀ hn.1).abs).add (hp.2.2.2.2.inv₀ hn.2.2).abs
    exact hg.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image hG
  refine ⟨ε,max 1 B,hε,lt_of_le_of_lt (min_le_right _ _) (by norm_num),le_max_left _ _,?_⟩
  intro s₀ hs p
  have hz : (s₀,p)∈Icc (-ε) ε ×ˢ (univ:Set Sphere) := ⟨abs_le.mp hs,mem_univ p⟩
  have hf := (hclosed hz).2
  refine ⟨⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hf).1).1,
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hf).1).2,(mul_ne_zero_iff.mp hf).2⟩,?_⟩
  exact (hB (mem_image_of_mem _ hz)).trans (le_max_right _ _)

private theorem profile_match (inner : Bool) (x : Space) :
    profileSigma P inner (s x,x.2)=C2GlobalCarterQuadraticIntegral.localSigma P (.corner (inner,0)) x ∧
    profileC P inner (s x,x.2)= -collarC0 P inner x+2*s x*collarAA P inner x ∧
    profileCC P inner (s x,x.2)=collarCC P inner x ∧
    profileBeta P inner (s x,x.2)=C2GlobalCarterQuadraticIntegral.collarBeta P inner x := by
  cases inner <;>
    dsimp only [profileSigma,profileC,profileCC,profileBeta,profilePoint,collarC0,collarAA,collarCC,
      C2GlobalCarterQuadraticIntegral.localSigma,C2GlobalCarterQuadraticIntegral.localRadius,
      C2GlobalCarterQuadraticIntegral.collarBeta,radialInverse,s,
      C2KerrOuterBifurcation.rr,C2KerrOuterBifurcation.productS,
      C2KerrInnerBifurcation.rr,C2KerrInnerBifurcation.productS,angles] <;>
    simp (config := {congrConsts := false}) only [Matrix.cons_val_zero,Matrix.cons_val_one,
      Bool.false_eq_true_eq_False,ite_false,ite_true,one_mul,neg_neg] <;> trivial

private theorem axial_norm_bound (p : Sphere) :
    ‖axialVector p‖≤1 ∧ ∀ w : Tangent p,|axial p w|≤‖w‖ := by
  have hξ : ‖axialVector p‖^2=q p := by
    rw [←real_inner_self_eq_norm_sq]
    exact (round_axialVector p (axialVector p)).trans (axial_axialVector p)
  have hq : q p≤1 := by rw [q_eq]; nlinarith only [sq_nonneg ((p:E3) 2)]
  have hn : ‖axialVector p‖≤1 := by nlinarith only [hξ,hq,norm_nonneg (axialVector p)]
  refine ⟨hn,fun w => ?_⟩
  calc
    |axial p w|=|inner ℝ (axialVector p:E3) (w:E3)| := by rw [←round_axialVector]; rfl
    _≤‖axialVector p‖*‖w‖ := abs_real_inner_le_norm _ _
    _≤1*‖w‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg w)
    _=‖w‖ := one_mul _

private theorem critical_fiber_bounds (t : Tag) (x : Space)
    (hx : x∈(parameter P (.corner t)).source) (Y : Native x)
    (B K : ℝ) (hB : 1≤B)
    (hprofiles : (profileSigma P t.1 (s x,x.2)≠0 ∧ profileC P t.1 (s x,x.2)≠0 ∧
      profileDet P t.1 (s x,x.2)≠0) ∧ profileBound P t.1 (s x,x.2)≤B)
    (hs : s x≠0) (hsbound : |s x|≤1)
    (hμ : 0≤nativeMass P (parameter P (.corner t) x)
      (mfderiv ProductModel ProductModel (parameter P (.corner t)) x Y))
    (hK : globalK P (parameter P (.corner t) x)
      (mfderiv ProductModel ProductModel (parameter P (.corner t)) x Y)
      (mfderiv ProductModel ProductModel (parameter P (.corner t)) x Y)≤K)
    (hcrit : nativeEnergy P (parameter P (.corner t) x)
      (mfderiv ProductModel ProductModel (parameter P (.corner t)) x Y)-
      C2KerrAttachedTimeFlow.rootOmega P t.1*nativePhi P (parameter P (.corner t) x)
      (mfderiv ProductModel ProductModel (parameter P (.corner t)) x Y)=0) :
    let X := actualProductTangentEquiv x Y
    let L := |K|+1
    let Ba := B*L*B
    let Be := 2*B*Ba*B
    ‖X.2‖≤B*(L+(P.a^2*Ba+B*Be)) ∧ |collarEta x X/s x|≤Be := by
  dsimp only
  let X := actualProductTangentEquiv x Y
  let S := C2GlobalCarterQuadraticIntegral.localSigma P (.corner t) x
  let C := -collarC0 P t.1 x+2*s x*collarAA P t.1 x
  let β := C2GlobalCarterQuadraticIntegral.collarBeta P t.1 x
  let cc := collarCC P t.1 x
  let A := axial x.2 X.2
  let η := collarEta x X
  let W := C2GlobalCarterQuadraticIntegral.angularVector P.a S x X (β*η)
  let Det := C*(S+P.a^2*q x.2)-2*s x*cc*β*q x.2
  let L := |K|+1
  let Ba := B*L*B
  let Be := 2*B*Ba*B
  have hm := profile_match P t.1 x
  have hS : S≠0 := by simpa (config := {congrConsts := false}) only [hm.1] using hprofiles.1.1
  have hC : C≠0 := by simpa (config := {congrConsts := false}) only [hm.2.1] using hprofiles.1.2.1
  have hDet : Det≠0 := by
    have h := hprofiles.1.2.2
    dsimp only [profileDet] at h
    rw [hm.1,hm.2.1,hm.2.2.1,hm.2.2.2] at h
    exact h
  have hcap := hprofiles.2
  dsimp only [profileBound,profileDet] at hcap
  rw [hm.1,hm.2.1,hm.2.2.1,hm.2.2.2] at hcap
  change 1+|C|+|C⁻¹|+|cc|+|β|+|S⁻¹|+|Det⁻¹|≤B at hcap
  have hbC : |C|≤B := by linarith [abs_nonneg C⁻¹,abs_nonneg cc,abs_nonneg β,abs_nonneg S⁻¹,abs_nonneg Det⁻¹]
  have hbCi : |C⁻¹|≤B := by linarith [abs_nonneg C,abs_nonneg cc,abs_nonneg β,abs_nonneg S⁻¹,abs_nonneg Det⁻¹]
  have hbcc : |cc|≤B := by linarith [abs_nonneg C,abs_nonneg C⁻¹,abs_nonneg β,abs_nonneg S⁻¹,abs_nonneg Det⁻¹]
  have hbβ : |β|≤B := by linarith [abs_nonneg C,abs_nonneg C⁻¹,abs_nonneg cc,abs_nonneg S⁻¹,abs_nonneg Det⁻¹]
  have hbSi : |S⁻¹|≤B := by linarith [abs_nonneg C,abs_nonneg C⁻¹,abs_nonneg cc,abs_nonneg β,abs_nonneg Det⁻¹]
  have hbDi : |Det⁻¹|≤B := by linarith [abs_nonneg C,abs_nonneg C⁻¹,abs_nonneg cc,abs_nonneg β,abs_nonneg S⁻¹]
  have hlocal := parameter_metric_return P (.corner t) x hx Y Y
  change 0≤ -metric P (parameter P (.corner t) x)
    (mfderiv ProductModel ProductModel (parameter P (.corner t)) x Y)
    (mfderiv ProductModel ProductModel (parameter P (.corner t)) x Y) at hμ
  rw [hlocal] at hμ
  have hkk := (C2GlobalCarterQuadraticIntegral.actual_global_carter_return P).2.1 (.corner t) x hx Y Y
  rw [hkk] at hK
  dsimp only [C2GlobalCarterQuadraticIntegral.localK,C2GlobalCarterQuadraticIntegral.fiberK,
    C2GlobalCarterQuadraticIntegral.angularShift,C2GlobalCarterQuadraticIntegral.angularPair,localMetric] at hK hμ
  rw [round_positive] at hK
  change ‖W‖^2-P.a^2*(x.2:E3) 2^2*fiberMetric P (.corner t) x X X≤K at hK
  have hn := mul_nonneg (mul_nonneg (sq_nonneg P.a) (sq_nonneg ((x.2:E3) 2))) hμ
  have hw2 : ‖W‖^2≤K := by nlinarith only [hK,hn]
  have hw : ‖W‖≤L := by dsimp only [L]; nlinarith [sq_nonneg (‖W‖-1/2),le_abs_self K]
  have hids := actual_critical_collar_boost_constraint P t x hx Y hcrit
  change C*η+2*s x*cc*A=0 ∧ C*axial x.2 W=Det*A at hids
  have hAsolve : A=C*axial x.2 W/Det := (eq_div_iff hDet).mpr (by nlinarith only [hids.2])
  have hAbound : |A|≤Ba := by
    rw [hAsolve,div_eq_mul_inv,abs_mul,abs_mul]
    have haW := ((axial_norm_bound x.2).2 W).trans hw
    dsimp only [Ba]
    gcongr
  have hηsolve : η/s x= -2*cc*A/C := by
    field_simp [hs,hC]
    nlinarith only [hids.1]
  have hηover : |η/s x|≤Be := by
    rw [hηsolve,div_eq_mul_inv,abs_mul,abs_mul,abs_mul]
    norm_num only [abs_neg]
    dsimp only [Be]
    gcongr
  have hηbound : |η|≤Be := by
    have he : η=s x*(η/s x) := by field_simp [hs]
    rw [he,abs_mul]
    calc
      _≤1*Be := mul_le_mul hsbound hηover (abs_nonneg _) (by positivity)
      _=Be := one_mul _
  have hcoef : |P.a^2*A+β*η|≤P.a^2*Ba+B*Be := by
    calc
      _≤|P.a^2*A|+|β*η| := abs_add_le _ _
      _=P.a^2*|A|+|β| *|η| := by rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg P.a)]
      _≤_ := by gcongr
  have hv : X.2=S⁻¹ • (W-(P.a^2*A+β*η) • axialVector x.2) := by
    dsimp only [W,C2GlobalCarterQuadraticIntegral.angularVector,A]
    rw [add_sub_cancel_right,smul_smul,inv_mul_cancel₀ hS,one_smul]
  refine ⟨?_,hηover⟩
  calc
    ‖X.2‖=|S⁻¹| *‖W-(P.a^2*A+β*η) • axialVector x.2‖ := by rw [hv,norm_smul,Real.norm_eq_abs]
    _≤B*(‖W‖+|(P.a^2*A+β*η)| *‖axialVector x.2‖) := by
      gcongr
      exact (norm_sub_le _ _).trans_eq (by rw [norm_smul,Real.norm_eq_abs])
    _≤B*(L+(P.a^2*Ba+B*Be)) := by
      have hξ := (axial_norm_bound x.2).1
      apply mul_le_mul_of_nonneg_left _ (le_trans (by norm_num) hB)
      apply add_le_add hw
      calc
        _≤|P.a^2*A+β*η| *1 := mul_le_mul_of_nonneg_left hξ (abs_nonneg _)
        _≤P.a^2*Ba+B*Be := by
          simpa (config := {congrConsts := false}) only [mul_one] using hcoef

private theorem lipschitz_left_limit {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    (f : ℝ → F) (b τ : ℝ) (hb : b<τ) (D : NNReal)
    (hf : LipschitzOnWith D f (Ico b τ)) : ∃ y : F,Tendsto f (𝓝[<] τ) (𝓝 y) := by
  haveI : NeBot (𝓝[<] τ) := nhdsLT_neBot τ
  have hS : Ico b τ∈𝓝[<] τ := mem_nhdsLT_iff_exists_Ico_subset.mpr ⟨b,hb,Subset.rfl⟩
  have hC : Cauchy (𝓝[<] τ) := cauchy_nhds.mono nhdsWithin_le_nhds
  have hprod : (𝓝[<] τ) ×ˢ (𝓝[<] τ)≤𝓟 (Ico b τ ×ˢ Ico b τ) := by
    rw [←Filter.prod_principal_principal]
    exact Filter.prod_mono (Filter.le_principal_iff.mpr hS) (Filter.le_principal_iff.mpr hS)
  apply cauchy_map_iff_exists_tendsto.mp
  exact cauchy_map_iff'.mpr (hf.uniformContinuousOn.mono_left (le_inf hC.2 hprod))

private theorem null_coordinate_limits (U V : ℝ → ℝ) (τ ℓ : ℝ)
    (hUV : Tendsto (fun t => U t*V t) (𝓝[<] τ) (𝓝 (0:ℝ)))
    (hlog : Tendsto (fun t => Real.log (U t)-Real.log (V t)) (𝓝[<] τ) (𝓝 ℓ))
    (hU : ∀ᶠ t in 𝓝[<] τ,U t≠0) (hV : ∀ᶠ t in 𝓝[<] τ,V t≠0) :
    Tendsto U (𝓝[<] τ) (𝓝 (0:ℝ)) ∧ Tendsto V (𝓝[<] τ) (𝓝 (0:ℝ)) := by
  have hsqU : Tendsto (fun t => (U t)^2) (𝓝[<] τ) (𝓝 (0:ℝ)) := by
    have h := hUV.abs.mul (Real.continuous_exp.continuousAt.tendsto.comp hlog)
    have he : (fun t => |U t*V t| *Real.exp (Real.log (U t)-Real.log (V t)))
        =ᶠ[𝓝[<] τ](fun t => (U t)^2) := by
      filter_upwards [hU,hV] with t hut hvt
      rw [Real.exp_sub,Real.exp_log_eq_abs hut,Real.exp_log_eq_abs hvt,abs_mul]
      field_simp [abs_ne_zero.mpr hvt] <;>
        simp (config := {congrConsts := false}) only [sq_abs] <;> ring
    simpa (config := {congrConsts := false}) only [abs_zero,zero_mul] using h.congr' he
  have hsqV : Tendsto (fun t => (V t)^2) (𝓝[<] τ) (𝓝 (0:ℝ)) := by
    have hneg : Tendsto (fun t => Real.log (V t)-Real.log (U t)) (𝓝[<] τ) (𝓝 (-ℓ)) := by
      simpa (config := {congrConsts := false}) only [neg_sub] using hlog.neg
    have h := hUV.abs.mul (Real.continuous_exp.continuousAt.tendsto.comp hneg)
    have he : (fun t => |U t*V t| *Real.exp (Real.log (V t)-Real.log (U t)))
        =ᶠ[𝓝[<] τ](fun t => (V t)^2) := by
      filter_upwards [hU,hV] with t hut hvt
      rw [Real.exp_sub,Real.exp_log_eq_abs hvt,Real.exp_log_eq_abs hut,abs_mul]
      field_simp [abs_ne_zero.mpr hut] <;>
        simp (config := {congrConsts := false}) only [sq_abs] <;> ring
    simpa (config := {congrConsts := false}) only [abs_zero,zero_mul] using h.congr' he
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using hsqU.sqrt
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using hsqV.sqrt

/-- Full ACTUAL critical-horizon source POSITION endpoint for BOTH root
families. Every no-contact, fixed EF sheet, actual collar/tag, coefficient,
full-sphere velocity/log-ratio and coordinate limit is earned internally.
Only ordinary native analytic hypotheses, actual finite-affine retention,
actual scalar CASE limits, actual positive base mass and actual critical
energy are inputs. No velocity endpoint or continuation is asserted. -/
theorem actual_native_critical_horizon_endpoint
    (inner : Bool) (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base τ : ℝ) (hbase : base<τ) (hpre : Ico base τ⊆J) (zStar : ℝ)
    (hr : Tendsto (fun t => C2KerrAttachedHausdorff.attachedRadius P (δ t))
      (𝓝[<] τ) (𝓝 (rootRadius P inner)))
    (hz : Tendsto (fun t => C2GlobalNativeRadialBounds.latitude P (δ t)) (𝓝[<] τ) (𝓝 zStar))
    (hμ : 0<C2NativeNoetherConstants.massSquared P δ base)
    (hcrit : C2NativeNoetherConstants.energy P δ base-
      C2KerrAttachedTimeFlow.rootOmega P inner*C2NativeNoetherConstants.axialMomentum P δ base=0) :
    ∃ z : Attached P,Tendsto δ (𝓝[<] τ) (𝓝 z) := by
  haveI : NeBot (𝓝[<] τ) := nhdsLT_neBot τ
  obtain ⟨a,k,q,hbasea,ha,hq,hdata,hsLimit⟩ := actual_critical_horizon_full_collar_tail
    P inner δ J hJ hδ haff base τ hbase hpre hr hμ hcrit
  obtain ⟨ε,B,hε,hεone,hB,hprofiles⟩ := uniform_critical_profiles P inner
  have hsmall : ∀ᶠ t in 𝓝[<] τ,|s (q t)|<ε :=
    Filter.Tendsto.eventually_lt_const (by simpa (config := {congrConsts := false}) only [abs_zero] using hε) hsLimit.abs
  have hall : ∀ᶠ t in 𝓝[<] τ,t∈Ioo a τ ∧ |s (q t)|<ε :=
    (show ∀ᶠ t in 𝓝[<] τ,t∈Ioo a τ from Ioo_mem_nhdsLT ha).and hsmall
  obtain ⟨b,hb,hT⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hall
  have hab : a<b := (hT (left_mem_Ico.mpr hb)).1.1
  let tag : Tag := (inner,k)
  let e := parameter P (.corner tag)
  let K := nativeKReadout P δ base
  let L := |K|+1
  let Ba := B*L*B
  let Be := 2*B*Ba*B
  let Bw := B*(L+(P.a^2*Ba+B*Be))
  let D := Bw+Be+1
  have hB0 : 0≤B := le_trans (by norm_num) hB
  have hD : 0≤D := by dsimp only [D,Bw,Be,Ba,L]; positivity
  have hBw : 0≤Bw := by dsimp only [Bw,Be,Ba,L]; positivity
  have hBe : 0≤Be := by dsimp only [Be,Ba,L]; positivity
  let X (t : ℝ) := actualProductTangentEquiv (q t)
    (mfderiv 𝓘(ℝ,ℝ) ProductModel q t 1)
  let f : ℝ → ℝ × E3 := fun t =>
    (Real.log ((q t).1 0)-Real.log ((q t).1 1),((q t).2:E3))
  let vf : ℝ → ℝ × E3 := fun t => (-collarEta (q t) (X t)/s (q t),((X t).2:E3))
  have hqd : ∀ t∈Ico b τ,MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel q t := fun t ht =>
    (hq.contMDiffAt (isOpen_Ioo.mem_nhds (hT ht).1)).mdifferentiableAt (by norm_num)
  have hsource : ∀ t∈Ico b τ,q t∈e.source := by
    intro t ht
    rw [parameter_source]
    exact (hdata t (hT ht).1).1
  have hpoint : ∀ t∈Ico b τ,e (q t)=δ t := fun t ht => (hdata t (hT ht).1).2.1
  have hpush : ∀ t∈Ico b τ,
      mfderiv ProductModel ProductModel e (q t) (mfderiv 𝓘(ℝ,ℝ) ProductModel q t 1)=nativeVelocity P δ t := by
    intro t ht
    have he : e ∘ q=ᶠ[𝓝 t]δ := by
      filter_upwards [isOpen_Ioo.mem_nhds (hT ht).1] with u hu
      exact (hdata u hu).2.1
    rw [←mfderiv_comp_apply t ((parameter_analyticAt P (.corner tag) (q t) (hsource t ht)).mdifferentiableAt (by simp))
      (hqd t ht),he.mfderiv_eq]
    rfl
  have hnonzero : ∀ t∈Ico b τ,(q t).1 0≠0 ∧ (q t).1 1≠0 := by
    intro t ht
    have hn := (hdata t (hT ht).1).2.2
    constructor
    · intro hzero
      apply hn
      dsimp only [s]
      rw [hzero,zero_mul,neg_zero]
    · intro hzero
      apply hn
      dsimp only [s]
      rw [hzero,mul_zero,neg_zero]
  have hfd : ∀ t∈Ico b τ,HasDerivAt f (vf t) t := by
    intro t ht
    have hu := ((C2KerrAttachedRadius.coordinate_hasMFDerivAt 0 (q t)).comp t (hqd t ht).hasMFDerivAt).hasFDerivAt.hasDerivAt
    have hv := ((C2KerrAttachedRadius.coordinate_hasMFDerivAt 1 (q t)).comp t (hqd t ht).hasMFDerivAt).hasFDerivAt.hasDerivAt
    have hu' : HasDerivAt (fun u => (q u).1 0) ((X t).1 0) t := by
      dsimp only [C2KerrAttachedRadius.coordinate,C2KerrAttachedRadius.coordinateDifferential] at hu
      simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply] using hu
    have hv' : HasDerivAt (fun u => (q u).1 1) ((X t).1 1) t := by
      dsimp only [C2KerrAttachedRadius.coordinate,C2KerrAttachedRadius.coordinateDifferential] at hv
      simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply] using hv
    have he := ((nativeEmbed_hasMFDerivAt (q t)).comp t (hqd t ht).hasMFDerivAt).hasFDerivAt.hasDerivAt
    change HasDerivAt (nativeEmbed ∘ q)
      (nativeEmbedDerivative (q t) (mfderiv 𝓘(ℝ,ℝ) ProductModel q t 1)) t at he
    have hp : HasDerivAt (fun u => ((q u).2:E3)) ((X t).2:E3) t :=
      he.hasFDerivAt.snd.hasDerivAt.congr_deriv (by
        simp (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply,one_smul]
        rfl)
    have hlog := (hu'.log (hnonzero t ht).1).sub (hv'.log (hnonzero t ht).2)
    have hd := hlog.prodMk hp
    apply hd.congr_deriv
    apply Prod.ext
    · dsimp only [vf,collarEta,s]
      field_simp [(hnonzero t ht).1,(hnonzero t ht).2] <;> ring
    · rfl
  have hbound : ∀ t∈Ico b τ,‖vf t‖≤D := by
    intro t ht
    have hbaset : base≤t := hbasea.trans (hab.le.trans ht.1)
    have hclosed : Icc base t⊆J := fun u hu => hpre ⟨hu.1,hu.2.trans_lt ht.2⟩
    have hn := (C2NativeNoetherConstants.actual_native_constants_conserved P δ J hJ hδ haff).2
      base t base (left_mem_Icc.mpr hbaset) hclosed t (right_mem_Icc.mpr hbaset)
    have hk := C2GlobalCarterQuadraticIntegral.actual_native_carter_closed_conservation
      P δ J hJ hδ haff base t base (left_mem_Icc.mpr hbaset) hclosed t (right_mem_Icc.mpr hbaset)
    let Y := mfderiv 𝓘(ℝ,ℝ) ProductModel q t 1
    have hμt : 0≤nativeMass P (e (q t)) (mfderiv ProductModel ProductModel e (q t) Y) := by
      dsimp only [Y]
      rw [hpush t ht,hpoint t ht]
      change 0≤C2NativeNoetherConstants.massSquared P δ t
      rw [hn.1]
      exact hμ.le
    have hKt : globalK P (e (q t)) (mfderiv ProductModel ProductModel e (q t) Y)
        (mfderiv ProductModel ProductModel e (q t) Y)≤K := by
      dsimp only [Y]
      rw [hpush t ht,hpoint t ht]
      exact hk.1.le
    have hct : nativeEnergy P (e (q t)) (mfderiv ProductModel ProductModel e (q t) Y)-
        C2KerrAttachedTimeFlow.rootOmega P inner*nativePhi P (e (q t)) (mfderiv ProductModel ProductModel e (q t) Y)=0 := by
      dsimp only [Y]
      rw [hpush t ht,hpoint t ht]
      change C2NativeNoetherConstants.energy P δ t-
        C2KerrAttachedTimeFlow.rootOmega P inner*C2NativeNoetherConstants.axialMomentum P δ t=0
      rw [hn.2.1,hn.2.2]
      exact hcrit
    have hbds := critical_fiber_bounds P tag (q t) (hsource t ht) Y B K hB
      (hprofiles (s (q t)) (hT ht).2.le (q t).2) (hdata t (hT ht).1).2.2
      ((hT ht).2.le.trans hεone.le) hμt hKt hct
    apply norm_prod_le_iff.mpr
    constructor
    · change |-collarEta (q t) (X t)/s (q t)|≤D
      rw [neg_div,abs_neg]
      exact hbds.2.trans (by dsimp only [D]; linarith only [hBw])
    · exact hbds.1.trans (by dsimp only [D]; linarith only [hBe])
  have hLip : LipschitzOnWith ⟨D,hD⟩ f (Ico b τ) :=
    (convex_Ico b τ).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hfd t ht).hasDerivWithinAt) (fun t ht => hbound t ht)
  obtain ⟨y,hy⟩ := lipschitz_left_limit f b τ hb ⟨D,hD⟩ hLip
  have hS : Ico b τ∈𝓝[<] τ := mem_nhdsLT_iff_exists_Ico_subset.mpr ⟨b,hb,Subset.rfl⟩
  have hUV : Tendsto (fun t => (q t).1 0*(q t).1 1) (𝓝[<] τ) (𝓝 (0:ℝ)) := by
    have h := hsLimit.neg
    dsimp only [s] at h
    simpa (config := {congrConsts := false}) only [neg_neg,neg_zero] using h
  have hU : ∀ᶠ t in 𝓝[<] τ,(q t).1 0≠0 := (show ∀ᶠ t in 𝓝[<] τ,t∈Ico b τ from hS).mono fun t ht => (hnonzero t ht).1
  have hV : ∀ᶠ t in 𝓝[<] τ,(q t).1 1≠0 := (show ∀ᶠ t in 𝓝[<] τ,t∈Ico b τ from hS).mono fun t ht => (hnonzero t ht).2
  have hnull := null_coordinate_limits (fun t => (q t).1 0) (fun t => (q t).1 1) τ y.1 hUV hy.fst_nhds hU hV
  have hplane : Tendsto (fun t => (q t).1) (𝓝[<] τ) (𝓝 (angles 0 0)) := by
    have hcont : Continuous (fun z : ℝ × ℝ => angles z.1 z.2) := by
      dsimp only [angles]
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    have hp := hcont.continuousAt.tendsto.comp (hnull.1.prodMk_nhds hnull.2)
    have he : (fun t => angles ((q t).1 0) ((q t).1 1))=(fun t => (q t).1) := by
      funext t
      ext i
      fin_cases i <;> rfl
    change Tendsto (fun t => angles ((q t).1 0) ((q t).1 1)) (𝓝[<] τ) (𝓝 (angles 0 0)) at hp
    rw [he] at hp
    exact hp
  have hySphere : y.2∈Metric.sphere (0:E3) 1 := by
    have hnorm := hy.snd_nhds.norm
    have hone : Tendsto (fun t => ‖(f t).2‖) (𝓝[<] τ) (𝓝 (1:ℝ)) :=
      tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun t =>
        (mem_sphere_zero_iff_norm.mp (q t).2.property).symm)
    rw [mem_sphere_zero_iff_norm]
    exact tendsto_nhds_unique hnorm hone
  let pStar : Sphere := ⟨y.2,hySphere⟩
  let xStar : Space := (angles 0 0,pStar)
  have hqLimit : Tendsto q (𝓝[<] τ) (𝓝 xStar) :=
    hplane.prodMk_nhds (tendsto_subtype_rng.mpr hy.snd_nhds)
  have hxStar : xStar∈e.source := by
    rw [parameter_source]
    exact (cornerPoint P tag pStar).property
  have heCont : ContinuousAt e xStar := e.continuousOn.continuousAt (e.open_source.mem_nhds hxStar)
  have hcorner : e xStar=Sum.inr (tag,pStar) :=
    (parameter_apply P (.corner tag) (cornerPoint P tag pStar)).trans (fullChart_corner P tag pStar)
  refine ⟨Sum.inr (tag,pStar),?_⟩
  rw [←hcorner]
  apply (heCont.tendsto.comp hqLimit).congr'
  filter_upwards [hS] with t ht
  exact hpoint t ht

end SixBirdsQGGR.Continuum.C2CriticalHorizonEndpoint
end
