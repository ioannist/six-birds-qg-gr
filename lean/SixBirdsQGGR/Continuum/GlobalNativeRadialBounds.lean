import SixBirdsQGGR.Continuum.GlobalCarterQuadraticIntegral
import SixBirdsQGGR.Continuum.KerrFiniteAffineRadialBounds
import SixBirdsQGGR.Continuum.KerrAttachedRadius

/-!
P5380, ORIGINAL V2.C2.FAMILY. SOURCE ONLY / UNCOMPILED / UNCOUNTED.
Whole-sphere pole-free old EF algebra and an independent all-native corner
argument give the actual global radial square. Latitude/Sigma descent is
constructed on the actual quotient and every complete collar. No dense
curve/base assumption, supplied radial identity, constants or source-exit
certificate is an input to the concrete results.
P5366 global Carter remains a pending source dependency at authoring;
NativeNoetherConstants is ACCEPTED P5370 and radial estimates ACCEPTED P5379.
Root alone owns compiler/import/type+value axiom qualification.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2GlobalNativeRadialBounds
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual C2CarterRegularEF C2CarterRegularEF.Patches
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrAttachedHausdorff (attachedRadius)
open C2KerrAllChartLocalConnection C2KerrGlobalCurvatureTensor
open C2KerrNativeEulerCoordinates (Coord)
open C2NativeNoetherConstants (nativeVelocity)
open C2GlobalCarterQuadraticIntegral (globalK globalQ nativeEnergy nativePhi nativeQReadout)
open C2KerrSeparatedPotentials (radialPotential)
open C2KerrFiniteAffineRadialBounds (radialCoefficientBound radialSpeedBound)

variable (P : C2KerrCornerAttachment.Parameters)
abbrev RP := C2KerrPuncturedCollarEmbeddings.regularParameters

/-! The actual latitude descends: both old transitions and all selected
inner/outer EF maps rotate only the first two ambient sphere coordinates. -/
private theorem partner_latitude (t : Tagged (RP P)) :
    (((partner (RP P) t).2.val.2 : E3) 2)=(t.2.val.2:E3) 2 := by
  rcases t with ⟨c,x⟩
  by_cases hD : Delta P.M P.a (x.val.1 1)=0
  · simp (config := {congrConsts := false}) [partner,RP,
      C2KerrPuncturedCollarEmbeddings.regularParameters,hD]
  · simp (config := {congrConsts := false}) [partner,RP,
      C2KerrPuncturedCollarEmbeddings.regularParameters,hD,coordinateChange,
      regularTransition,transition_z]

def oldLatitude : Old P → ℝ := Quotient.lift
  (fun t : Tagged (RP P) => (t.2.val.2:E3) 2) (by
    intro t u h
    change Identified (RP P) t u at h
    rcases h with h | h
    · subst u; rfl
    · subst u; exact (partner_latitude P t).symm)

def latitude : Attached P → ℝ
  | .inl z => oldLatitude P z
  | .inr c => (c.2:E3) 2

private theorem oldLatitude_chart (c : Chart) (x : Regular (RP P)) :
    oldLatitude P (chartInto (RP P) c x)=(x.val.2:E3) 2 := rfl

private theorem latitude_attach (t : Tag) (x : Punctured P t.1) :
    oldLatitude P (attach P t x)=(x.val.2:E3) 2 := by
  rw [attach_rep,oldLatitude_chart]
  unfold rep
  rw [C2KerrPuncturedCollarEmbeddings.regularEFPoint_val]
  have hpoint (inner incoming : Bool) (y : Space) :
      ((C2KerrPuncturedCollarEmbeddings.pointMap P inner incoming y).2:E3) 2=(y.2:E3) 2 := by
    cases inner <;> rfl
  exact hpoint t.1 (C2KerrPuncturedCollarEmbeddings.chosenKind x.val) x.val

private theorem latitude_fullChart (t : Tag) (x : Collar P t.1) :
    latitude P (fullChart P t x)=(x.val.2:E3) 2 := by
  by_cases hc : isCorner x.val
  · simp (config := {congrConsts := false}) only [fullChart,dif_pos hc,latitude]
  · simp (config := {congrConsts := false}) only [fullChart,dif_neg hc,old,latitude]
    exact latitude_attach P t ⟨x.val,x.property,hc⟩

private theorem latitude_parameter (a : Piece) (x : Space)
    (hx : x∈(parameter P a).source) :
    latitude P (parameter P a x)=(x.2:E3) 2 := by
  have hd : x∈domainSet P a := by rwa [←parameter_source]
  rw [parameter_apply P a ⟨x,hd⟩]
  cases a with
  | ef c => rfl
  | corner t => exact latitude_fullChart P t ⟨x,hd⟩

/-- Constructed actual global Sigma; its descent is proved, not assumed. -/
def globalSigma (z : Attached P) : ℝ := (attachedRadius P z)^2+P.a^2*(latitude P z)^2

private theorem sigma_parameter (a : Piece) (x : Space)
    (hx : x∈(parameter P a).source) :
    globalSigma P (parameter P a x)=C2GlobalCarterQuadraticIntegral.localSigma P a x := by
  unfold globalSigma C2GlobalCarterQuadraticIntegral.localSigma
  rw [C2KerrAttachedRadius.radius_parameter_return P a x hx,latitude_parameter P a x hx]
  cases a <;> rfl

private theorem radius_sq_le_sigma (z : Attached P) :
    (attachedRadius P z)^2≤globalSigma P z := by
  unfold globalSigma
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg P.a) (sq_nonneg (latitude P z)))

def radiusDifferential (z : Attached P) (V : GlobalNative P z) : ℝ :=
  mfderiv ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) z V
def nativeMass (z : Attached P) (V : GlobalNative P z) : ℝ := -metric P z V V

/-! All OLD EF tangent vectors are tested directly. No Euler angle,
q-inverse or polar limiting/density argument occurs in this calculation. -/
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
    C2GlobalCarterQuadraticIntegral.angularVector]
  simp (config := {congrConsts := false}) only [Submodule.coe_add,Submodule.coe_smul,
    C2GlobalSphere.round,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    starRingEnd_apply,star_trivial] at *
  rw [hY,hX,hKK]
  ring

private theorem old_fiber_radial (c : Chart) (x : Space) (X : Fiber x)
    (hx : x∈regularSet (RP P)) :
    (rhoSq P.a x)^2*(X.1 1)^2=
      radialPotential P.M P.a (-signedKerr (chartSign c) P.M P.a x X X)
        (-signedKerr (chartSign c) P.M P.a x X (angles 1 0,0))
        (signedKerr (chartSign c) P.M P.a x X (0,axialVector x.2))
        (C2GlobalCarterQuadraticIntegral.fiberK P (.ef c) x X X-
          (signedKerr (chartSign c) P.M P.a x X (0,axialVector x.2)-
            P.a*(-signedKerr (chartSign c) P.M P.a x X (angles 1 0,0)))^2) (x.1 1) := by
  let S := rhoSq P.a x
  let H := kerrH P.M P.a x
  let A := X.1 0-P.a*axial x.2 X.2
  let k := (x.1 1)^2+P.a^2
  let μ := -signedKerr (chartSign c) P.M P.a x X X
  let E := -signedKerr (chartSign c) P.M P.a x X (angles 1 0,0)
  let Φ := signedKerr (chartSign c) P.M P.a x X (0,axialVector x.2)
  let K := C2GlobalCarterQuadraticIntegral.fiberK P (.ef c) x X X
  have hS : S≠0 := ne_of_gt hx
  have hsum : S+P.a^2*q x.2=k := by
    dsimp only [S,k,rhoSq]
    rw [q_eq]
    ring
  have hSH : S*H=2*P.M*x.1 1 := by
    have hS' : rhoSq P.a x≠0 := hS
    dsimp only [H,S,kerrH]
    field_simp [hS'] <;> ring
  have hΔ : Delta P.M P.a (x.1 1)=k-S*H := by
    rw [hSH]
    dsimp only [Delta,k]
    ring
  have hE : E=X.1 0-H*A-chartSign c*X.1 1 := by
    dsimp only [E,signedKerr,A,H]
    simp (config := {congrConsts := false}) [angles,map_zero,C2GlobalSphere.round]
    ring
  have hΦ : Φ= -P.a*q x.2*(H*A+chartSign c*X.1 1)+k*axial x.2 X.2 := by
    have hr : C2GlobalSphere.round x.2 X.2 (axialVector x.2)=axial x.2 X.2 := by
      rw [round_symmetric,round_axialVector]
    dsimp only [Φ,signedKerr]
    rw [hr,axial_axialVector]
    rw [←hsum]
    dsimp only [H,A,S]
    simp (config := {congrConsts := false}) only [PiLp.zero_apply]
    ring
  have hnorm : -μ=H*A^2-(X.1 0)^2+2*chartSign c*A*X.1 1+
      S*C2GlobalSphere.round x.2 X.2 X.2+P.a^2*(axial x.2 X.2)^2 := by
    dsimp only [μ,signedKerr,H,A,S]
    ring
  have hK : K=S^2*C2GlobalSphere.round x.2 X.2 X.2-
      2*P.a*S*A*axial x.2 X.2+P.a^2*A^2*q x.2+
      P.a^2*(x.2:E3) 2^2*μ := by
    dsimp only [K,C2GlobalCarterQuadraticIntegral.fiberK]
    rw [angular_square]
    dsimp only [C2GlobalCarterQuadraticIntegral.localSigma,
      C2GlobalCarterQuadraticIntegral.localRadius,C2GlobalCarterQuadraticIntegral.angularShift,
      fiberMetric,S,rhoSq,A,μ]
    ring
  have hW : E*k-P.a*Φ=Delta P.M P.a (x.1 1)*A-chartSign c*S*X.1 1 := by
    rw [hE,hΦ,hΔ,←hsum]
    dsimp only [A]
    ring
  have hμK : μ*(x.1 1)^2+K=Delta P.M P.a (x.1 1)*A^2-
      2*chartSign c*S*A*X.1 1 := by
    rw [hK,hΔ]
    have hμ : μ= -H*A^2+(X.1 0)^2-2*chartSign c*A*X.1 1-
        S*C2GlobalSphere.round x.2 X.2 X.2-P.a^2*(axial x.2 X.2)^2 := by linarith [hnorm]
    rw [hμ,←hsum]
    dsimp only [S,rhoSq,A]
    ring
  change S^2*(X.1 1)^2=radialPotential P.M P.a μ E Φ (K-(Φ-P.a*E)^2) (x.1 1)
  unfold radialPotential
  have hb : μ*(x.1 1)^2+(Φ-P.a*E)^2+(K-(Φ-P.a*E)^2)=μ*(x.1 1)^2+K := by ring
  rw [hb,hW,hμK]
  calc
    S^2*(X.1 1)^2=(chartSign c)^2*S^2*(X.1 1)^2 := by rw [chartSign_square]; ring
    _=_ := by ring

private theorem old_native_radial (c : Chart) (x : Space)
    (hx : x∈(parameter P (.ef c)).source) (X : Native x) :
    let z := parameter P (.ef c) x
    let V := mfderiv ProductModel ProductModel (parameter P (.ef c)) x X
    (globalSigma P z)^2*(radiusDifferential P z V)^2=
      radialPotential P.M P.a (nativeMass P z V) (nativeEnergy P z V)
        (nativePhi P z V) (globalQ P z V V) (attachedRadius P z) := by
  dsimp only
  have hreg : x∈regularSet (RP P) := by rwa [parameter_source] at hx
  have ht := C2KerrAttachedTimeFlow.generator_oldEF P c x hreg
  have ha := (C2KerrAttachedAxialRotation.rotation_generator_return P).1 (.ef c) x hx
  have hK := (C2GlobalCarterQuadraticIntegral.actual_global_carter_return P).2.1 (.ef c) x hx X X
  have hm : nativeMass P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x X)=
      -signedKerr (chartSign c) P.M P.a x (actualProductTangentEquiv x X)
        (actualProductTangentEquiv x X) := by
    exact congrArg Neg.neg (oldEF_metric_return P c x hreg X X)
  have he : nativeEnergy P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x X)=
      -signedKerr (chartSign c) P.M P.a x (actualProductTangentEquiv x X) (angles 1 0,0) := by
    unfold nativeEnergy
    rw [ht,oldEF_metric_return P c x hreg]
    rw [LinearEquiv.apply_symm_apply]
  have hl : nativePhi P (parameter P (.ef c) x)
      (mfderiv ProductModel ProductModel (parameter P (.ef c)) x X)=
      signedKerr (chartSign c) P.M P.a x (actualProductTangentEquiv x X) (0,axialVector x.2) := by
    unfold nativePhi
    rw [ha,oldEF_metric_return P c x hreg]
    simp (config := {congrConsts := false}) only [C2KerrAttachedAxialRotation.localGenerator,LinearEquiv.apply_symm_apply]
  unfold globalQ radiusDifferential
  rw [hm,he,hl,hK,
    C2KerrAttachedRadius.old_radius_mfderiv P c x hreg X,
    sigma_parameter P (.ef c) x hx,C2KerrAttachedRadius.radius_parameter_return P (.ef c) x hx]
  simp (config := {congrConsts := false}) only [C2GlobalCarterQuadraticIntegral.localK,localMetric,fiberMetric,
    C2KerrAttachedAxialRotation.localGenerator,LinearEquiv.apply_symm_apply]
  simpa (config := {congrConsts := false}) only [pow_two] using old_fiber_radial P c x (actualProductTangentEquiv x X) hreg

/-! At a NEW corner dr is the zero FULL native covector, not merely its
restriction to tangent vectors of the two-sphere. The exact generator
relation kills the other side independently of Q or its corner formula. -/
private theorem corner_generator_relation (t : Tag) (p : Sphere) :
    C2KerrAttachedTimeFlow.generator P (Sum.inr (t,p))=
      (-C2KerrAttachedTimeFlow.rootOmega P t.1) •
        C2KerrAttachedAxialRotation.generator P (Sum.inr (t,p)) := by
  let x := cornerPoint P t p
  have hp : parameter P (.corner t) x.val=Sum.inr (t,p) :=
    (parameter_apply P (.corner t) x).trans (fullChart_corner P t p)
  have hx : x.val∈(parameter P (.corner t)).source := by rw [parameter_source]; exact x.property
  rw [←hp,C2KerrAttachedTimeFlow.generator_parameter P (.corner t) x.val hx,
    (C2KerrAttachedAxialRotation.rotation_generator_return P).1 (.corner t) x.val hx,←map_smul]
  congr 1
  apply (actualProductTangentEquiv x.val).injective
  dsimp only [C2KerrAttachedTimeFlow.localGenerator,
    C2KerrAttachedTimeFlow.localGeneratorFiber,C2KerrAttachedTimeFlow.localScales,
    C2KerrAttachedAxialRotation.localGenerator,x,cornerPoint,angles]
  simp (config := {congrConsts := false})

private theorem root_relations (inner : Bool) :
    Delta P.M P.a (rootRadius P inner)=0 ∧
      C2KerrAttachedTimeFlow.rootOmega P inner*((rootRadius P inner)^2+P.a^2)=P.a := by
  constructor
  · cases inner
    · change Delta P.M P.a (C2KerrOuterBifurcation.outer P)=0
      have hroot := C2KerrOuterBifurcation.outer_R P
      dsimp only [C2KerrOuterBifurcation.R] at hroot
      dsimp only [C2KerrHorizonTransition.Delta]
      nlinarith only [hroot]
    · change Delta P.M P.a (C2KerrInnerBifurcation.center P)=0
      have hroot := C2KerrInnerBifurcation.center_R P
      dsimp only [C2KerrInnerBifurcation.R] at hroot
      dsimp only [C2KerrHorizonTransition.Delta]
      nlinarith only [hroot]
  · cases inner
    · exact div_mul_cancel₀ P.a (ne_of_gt (C2KerrOuterBifurcation.R_positive P _))
    · exact div_mul_cancel₀ P.a (ne_of_gt (C2KerrInnerBifurcation.R_positive P _))

private theorem corner_native_radial (t : Tag) (p : Sphere) (V : GlobalNative P (Sum.inr (t,p))) :
    (globalSigma P (Sum.inr (t,p)))^2*(radiusDifferential P (Sum.inr (t,p)) V)^2=
      radialPotential P.M P.a (nativeMass P (Sum.inr (t,p)) V)
        (nativeEnergy P (Sum.inr (t,p)) V) (nativePhi P (Sum.inr (t,p)) V)
        (globalQ P (Sum.inr (t,p)) V V) (attachedRadius P (Sum.inr (t,p))) := by
  have hdr : radiusDifferential P (Sum.inr (t,p)) V=0 := by
    unfold radiusDifferential
    rw [C2KerrAttachedRadius.corner_critical P t p,ContinuousLinearMap.zero_apply]
  have hE : nativeEnergy P (Sum.inr (t,p)) V=
      C2KerrAttachedTimeFlow.rootOmega P t.1*nativePhi P (Sum.inr (t,p)) V := by
    unfold nativeEnergy nativePhi
    rw [corner_generator_relation P t p,metric_smul_right]
    ring
  rw [hdr,C2KerrAttachedHausdorff.attachedRadius_corner]
  unfold radialPotential
  rw [(root_relations P t.1).1,hE]
  have hW : C2KerrAttachedTimeFlow.rootOmega P t.1*nativePhi P (Sum.inr (t,p)) V*
      ((rootRadius P t.1)^2+P.a^2)-P.a*nativePhi P (Sum.inr (t,p)) V=0 := by
    linear_combination nativePhi P (Sum.inr (t,p)) V*(root_relations P t.1).2
  rw [hW]
  ring

/-- Return 1: actual all-piece Sigma descent and all-native radial square.
Every actual pole/corner and every FULL native tangent is quantified. -/
theorem actual_all_native_radial_identity :
    (∀ a : Piece,∀ x : Space,x∈(parameter P a).source →
      globalSigma P (parameter P a x)=C2GlobalCarterQuadraticIntegral.localSigma P a x) ∧
    (∀ z : Attached P,(attachedRadius P z)^2≤globalSigma P z) ∧
    (∀ z : Attached P,∀ V : GlobalNative P z,
      (globalSigma P z)^2*(radiusDifferential P z V)^2=
        radialPotential P.M P.a (nativeMass P z V) (nativeEnergy P z V)
          (nativePhi P z V) (globalQ P z V V) (attachedRadius P z)) := by
  refine ⟨sigma_parameter P,radius_sq_le_sigma P,?_⟩
  intro z
  cases z with
  | inl q =>
    obtain ⟨c,x,hx⟩ := chartInto_cover (RP P) q
    have hp : parameter P (.ef c) x.val=Sum.inl q :=
      (parameter_apply P (.ef c) x).trans (congrArg (old P) hx)
    rw [←hp]
    intro V
    have hs : x.val∈(parameter P (.ef c)).source := by rw [parameter_source]; exact x.property
    obtain ⟨X,hX⟩ := (parameter_derivative_bijective P (.ef c) x.val hs).2 V
    rw [←hX]
    exact old_native_radial P c x.val hs X
  | inr c => exact corner_native_radial P c.1 c.2

private theorem speed_nonneg (M a μ E Φ Q : ℝ) : 0≤radialSpeedBound M a μ E Φ Q := by
  unfold radialSpeedBound radialCoefficientBound
  positivity

private theorem scalar_speed (M a μ E Φ Q r σ d : ℝ)
    (hr : 1 ≤ |r|) (hσ : r^2≤σ) (hR : σ^2*d^2=radialPotential M a μ E Φ Q r) :
    |d| ≤ radialSpeedBound M a μ E Φ Q := by
  have hr2 : 1≤r^2 := by simpa (config := {congrConsts := false}) only [one_pow,sq_abs] using
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hr 2)
  have hr4 : 0<r^4 := by nlinarith [sq_nonneg (r^2-1)]
  have hσ2 : r^4≤σ^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hσ) (show 0≤σ+r^2 by linarith)]
  have hm := mul_le_mul_of_nonneg_right hσ2 (sq_nonneg d)
  have hbound := C2KerrFiniteAffineRadialBounds.radialPotential_quartic_bound M a μ E Φ Q r hr
  have hprod : r^4*d^2≤r^4*radialCoefficientBound M a μ E Φ Q := by nlinarith [hR]
  have hd2 : d^2≤radialCoefficientBound M a μ E Φ Q := le_of_mul_le_mul_left hprod hr4
  have hC : 0≤radialCoefficientBound M a μ E Φ Q := by unfold radialCoefficientBound; positivity
  unfold radialSpeedBound
  by_contra h
  have hd : radialCoefficientBound M a μ E Φ Q+1 < |d| := lt_of_not_ge h
  nlinarith [sq_abs d,sq_nonneg (|d| - 1)]

/-- Return 2: actual native outside-band speed, including all poles and
new corners. No radial equation or normalization is an input. -/
theorem actual_native_radial_speed (z : Attached P) (V : GlobalNative P z)
    (hr : 1 ≤ |attachedRadius P z|) :
    |radiusDifferential P z V| ≤ radialSpeedBound P.M P.a (nativeMass P z V)
      (nativeEnergy P z V) (nativePhi P z V) (globalQ P z V V) := by
  exact scalar_speed P.M P.a _ _ _ _ _ _ _ hr
    ((actual_all_native_radial_identity P).2.1 z)
    ((actual_all_native_radial_identity P).2.2 z V)

def baseNativeRadialSpeed (δ : ℝ → Attached P) (base : ℝ) : ℝ :=
  radialSpeedBound P.M P.a (C2NativeNoetherConstants.massSquared P δ base)
    (C2NativeNoetherConstants.energy P δ base) (C2NativeNoetherConstants.axialMomentum P δ base)
    (nativeQReadout P δ base)

private theorem radius_curve_derivative (δ : ℝ → Attached P) (t : ℝ)
    (hδ : MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel δ t) :
    HasDerivAt (fun u => attachedRadius P (δ u))
      (radiusDifferential P (δ t) (nativeVelocity P δ t)) t := by
  have hr : MDifferentiableAt ProductModel 𝓘(ℝ,ℝ) (attachedRadius P) (δ t) :=
    (C2KerrAttachedRadius.attachedRadius_analytic P).contMDiffAt.mdifferentiableAt (by simp)
  have hd := (hr.hasMFDerivAt.comp t hδ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  dsimp only [radiusDifferential,nativeVelocity] at hd ⊢
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply] using hd

/-- Return 3: global native affine finite-time radius bound with EARNED
actual base-time constants. No single chart retains the interval; the
curve may cross any poles, horizons and corner families. -/
theorem actual_native_affine_radius_bound
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (base tau : ℝ) (hpre : Ico base tau⊆J) :
    ∀ t∈Ico base tau,|attachedRadius P (δ t)| ≤ max 1 |attachedRadius P (δ base)| +
      (baseNativeRadialSpeed P δ base+1)*(tau-base) := by
  have hK : 0≤baseNativeRadialSpeed P δ base := speed_nonneg _ _ _ _ _ _
  apply C2KerrFiniteAffineRadialBounds.finite_interval_radius_barrier
    (fun t => attachedRadius P (δ t))
    (fun t => radiusDifferential P (δ t) (nativeVelocity P δ t)) base tau
    (baseNativeRadialSpeed P δ base) hK
  · intro t ht
    exact radius_curve_derivative P δ t ((hδ.contMDiffAt (hJ.mem_nhds (hpre ht))).mdifferentiableAt (by norm_num))
  · intro t ht hr
    have hclosed : Icc base t⊆J := fun u hu => hpre ⟨hu.1,lt_of_le_of_lt hu.2 ht.2⟩
    have hn := (C2NativeNoetherConstants.actual_native_constants_conserved P δ J hJ hδ haff).2
      base t base (left_mem_Icc.mpr ht.1) hclosed t (right_mem_Icc.mpr ht.1)
    have hc := C2GlobalCarterQuadraticIntegral.actual_native_carter_closed_conservation
      P δ J hJ hδ haff base t base (left_mem_Icc.mpr ht.1) hclosed t (right_mem_Icc.mpr ht.1)
    have hR := (actual_all_native_radial_identity P).2.2 (δ t) (nativeVelocity P δ t)
    change (globalSigma P (δ t))^2*(radiusDifferential P (δ t) (nativeVelocity P δ t))^2=
      radialPotential P.M P.a (C2NativeNoetherConstants.massSquared P δ t)
        (C2NativeNoetherConstants.energy P δ t) (C2NativeNoetherConstants.axialMomentum P δ t)
        (nativeQReadout P δ t) (attachedRadius P (δ t)) at hR
    rw [hn.1,hn.2.1,hn.2.2,hc.2] at hR
    exact scalar_speed P.M P.a _ _ _ _ _ _ _ hr
      ((actual_all_native_radial_identity P).2.1 (δ t)) hR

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

/-- Return 4: INTERNALLY construct SAME F and earn the global radius bound
on its whole pre-exit interval together with its no-source-point-limit.
No F, conserved constants, geodesic or retained-chart certificate is an input. -/
theorem actual_finite_exit_global_radial_bound [ConnectedSpace M] [T2Space M]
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
      (∀ t∈Ico 0 τ,|attachedRadius P (δ t)| ≤ max 1 |attachedRadius P (δ 0)| +
        (baseNativeRadialSpeed P δ 0+1)*τ) := by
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
  simpa (config := {congrConsts := false}) only [sub_zero] using actual_native_affine_radius_bound P δ J F.lifted.time_open
    F.lifted.native_C2 haff 0 τ (fun t ht => F.before_exit_retained t ht)

end SixBirdsQGGR.Continuum.C2GlobalNativeRadialBounds
end
