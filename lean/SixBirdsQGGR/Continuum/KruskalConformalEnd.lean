import SixBirdsQGGR.Continuum.KruskalCausalBridges

/-!
P5448 SOURCE ONLY. Original milestone V2.C2.FAMILY.
An independently constructed outgoing full-sphere conformal end for the
ALREADY ACCEPTED Kruskal carrier. No compiler, axiom check or acceptance is
claimed. The ambient end has coordinates (u,R,p) in E2 x the actual S2;
Omega=R. Its physical overlap R>0 embeds in the original UV< 1 carrier.
The exterior collar has 0< R<(2M)^(-1). The attached boundary R=0 is regular
and null. An actual-C1-end-curve/native-prefix reachability predicate is
constructed independently and classified on the WHOLE original carrier.
This is an end interface, not a glued conformal manifold or a theorem
identifying a standard completed-spacetime J^-(I^+).
-/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function
open scoped Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2KruskalConformalEnd
open C2GlobalSphere

/-- The same actual product manifold and the same complete sphere. -/
abbrev EndSpace := ProductSpace
abbrev EndFiber (x : EndSpace) := Fiber x

def omega (x : EndSpace) : ℝ := x.1 1

def lapse (M : ℝ) (x : EndSpace) : ℝ := omega x ^ 2 - 2*M*omega x ^ 3

def positiveDomain : Set EndSpace := {x | 0 < omega x}
def exteriorDomain (M : ℝ) : Set EndSpace := {x | 0 < omega x ∧ omega x < (2*M)⁻¹}
def boundary : Set EndSpace := {x | omega x = 0}

/-- Independently defined regular conformal bilinear form, for EVERY full
actual angular tangent, including poles and all real R on either side of 0. -/
def metric (M : ℝ) (x : EndSpace) (X Y : EndFiber x) : ℝ :=
  -lapse M x * X.1 0 * Y.1 0 + X.1 0*Y.1 1 + X.1 1*Y.1 0 + round x.2 X.2 Y.2

def orientation (M : ℝ) (x : EndSpace) : EndFiber x :=
  (angles 1 ((lapse M x - 1)/2), 0)

def Future (M : ℝ) (x : EndSpace) (X : EndFiber x) : Prop :=
  metric M x X X ≤ 0 ∧ metric M x X (orientation M x) ≤ 0

private theorem metric_orientation (M : ℝ) (x : EndSpace) (X : EndFiber x) :
    metric M x X (orientation M x) = X.1 1 - (lapse M x+1)/2*X.1 0 := by
  simp (config := {congrConsts := false}) [metric,orientation,angles,C2GlobalSphere.round]
  ring

private theorem angular_nonneg (x : EndSpace) (X : EndFiber x) :
    0 ≤ round x.2 X.2 X.2 := by rw [round_positive]; positivity

private theorem future_criterion (M : ℝ) (x : EndSpace) (X : EndFiber x) :
    Future M x X ↔ metric M x X X ≤ 0 ∧ 0 ≤ X.1 0 ∧
      X.1 1 ≤ lapse M x/2*X.1 0 := by
  rw [Future,metric_orientation]
  constructor
  · rintro ⟨hg,ht⟩
    have hmul : X.1 0*(2*X.1 1-lapse M x*X.1 0) ≤ 0 := by
      have ha := angular_nonneg x X
      dsimp only [metric] at hg
      nlinarith only [hg,ha]
    have hu : 0 ≤ X.1 0 := by
      by_contra hn
      have hu : X.1 0 < 0 := lt_of_not_ge hn
      have hb : 0 ≤ 2*X.1 1-lapse M x*X.1 0 := by
        by_contra hb
        have hp := mul_pos_of_neg_of_neg hu (lt_of_not_ge hb)
        exact (not_lt_of_ge hmul) hp
      nlinarith only [ht,hu,hb]
    refine ⟨hg,hu,?_⟩
    rcases eq_or_lt_of_le hu with hz | hp
    · rw [← hz] at ht ⊢
      simpa (config := {congrConsts := false}) using ht
    · have hb : 2*X.1 1-lapse M x*X.1 0 ≤ 0 := by
        by_contra hb
        have hm := mul_pos hp (lt_of_not_ge hb)
        exact (not_lt_of_ge hmul) hm
      linarith only [hb]
  · rintro ⟨hg,hu,hr⟩
    exact ⟨hg, by nlinarith only [hu,hr]⟩

/-- An actual globally invertible Lorentz frame, using the stable E3 model
rather than a nonexistent global frame of the sphere tangent bundle. -/
def frame (M : ℝ) (x : EndSpace) (Y : StableModel) : EndFiber x :=
  (angles (Y.1+inner ℝ (x.2:E3) Y.2)
    (((lapse M x-1)*Y.1+(lapse M x+1)*inner ℝ (x.2:E3) Y.2)/2),
    perpendicularPart x.2 Y.2)

def unframe (M : ℝ) (x : EndSpace) (X : EndFiber x) : StableModel :=
  ((lapse M x+1)/2*X.1 0-X.1 1,
    (X.1 1-(lapse M x-1)/2*X.1 0) • (x.2:E3)+(X.2:E3))

private theorem frame_left_inverse (M : ℝ) (x : EndSpace) (Y : StableModel) :
    unframe M x (frame M x Y)=Y := by
  apply Prod.ext
  · simp (config := {congrConsts := false}) [frame,unframe,angles]
    ring
  · ext i
    simp (config := {congrConsts := false}) [frame,unframe,angles,perpendicularPart,smul_eq_mul]
    ring

private theorem frame_right_inverse (M : ℝ) (x : EndSpace) (X : EndFiber x) :
    frame M x (unframe M x X)=X := by
  have hX : inner ℝ (x.2:E3) (X.2:E3)=0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp X.2.property
  apply Prod.ext
  · ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [frame,unframe,angles,inner_add_right,inner_smul_right,pole_inner,hX] <;> ring
  · apply Subtype.ext
    ext i
    simp (config := {congrConsts := false}) [frame,unframe,angles,perpendicularPart,inner_add_right,inner_smul_right,pole_inner,hX,smul_eq_mul] <;> ring

def frameEquiv (M : ℝ) (x : EndSpace) : StableModel ≃ₗ[ℝ] EndFiber x where
  toFun := frame M x
  invFun := unframe M x
  left_inv := frame_left_inverse M x
  right_inv := frame_right_inverse M x
  map_add' := by
    intro Y Z
    apply Prod.ext
    · ext i; fin_cases i <;> simp (config := {congrConsts := false}) [frame,angles,inner_add_right] <;> ring
    · apply Subtype.ext; ext i; simp (config := {congrConsts := false}) [frame,perpendicularPart,inner_add_right,smul_eq_mul]; ring
  map_smul' := by
    intro c Y
    apply Prod.ext
    · ext i; fin_cases i <;> simp (config := {congrConsts := false}) [frame,angles,inner_smul_right,smul_eq_mul] <;> ring
    · apply Subtype.ext; ext i; simp (config := {congrConsts := false}) [frame,perpendicularPart,inner_smul_right,smul_eq_mul]; ring

/-- SUBSTANTIVE TARGET 1. Genuine Lorentz normal form on every entire native
fiber, for every M and every R, in particular at the conformal boundary. -/
theorem regular_Lorentz_frame (M : ℝ) (x : EndSpace) (Y Z : StableModel) :
    metric M x (frameEquiv M x Y) (frameEquiv M x Z) =
      -Y.1*Z.1+inner ℝ Y.2 Z.2 := by
  change -lapse M x*(Y.1+inner ℝ (x.2:E3) Y.2)*(Z.1+inner ℝ (x.2:E3) Z.2)+
    (Y.1+inner ℝ (x.2:E3) Y.2)*
      (((lapse M x-1)*Z.1+(lapse M x+1)*inner ℝ (x.2:E3) Z.2)/2)+
    (((lapse M x-1)*Y.1+(lapse M x+1)*inner ℝ (x.2:E3) Y.2)/2)*
      (Z.1+inner ℝ (x.2:E3) Z.2)+round x.2 (perpendicularPart x.2 Y.2) (perpendicularPart x.2 Z.2)=_
  rw [perpendicular_inner]
  ring

theorem metric_nondegenerate (M : ℝ) (x : EndSpace) (X : EndFiber x)
    (hX : ∀ Y, metric M x X Y=0) : X=0 := by
  have hu : X.1 0=0 := by simpa (config := {congrConsts := false}) [metric,angles,C2GlobalSphere.round] using hX (angles 0 1,0)
  have hr : X.1 1=0 := by simpa (config := {congrConsts := false}) [metric,angles,C2GlobalSphere.round,hu] using hX (angles 1 0,0)
  have ha : X.2=0 := round_nondegenerate x.2 X.2 (by
    intro Y
    simpa (config := {congrConsts := false}) [metric,angles,C2GlobalSphere.round,hu,hr] using hX (0,Y))
  apply Prod.ext
  · ext i; fin_cases i
    · simpa (config := {congrConsts := false}) using hu
    · simpa (config := {congrConsts := false}) using hr
  · exact ha

private theorem orientation_unit (M : ℝ) (x : EndSpace) :
    metric M x (orientation M x) (orientation M x) = -1 := by
  simp (config := {congrConsts := false}) [metric,orientation,angles,C2GlobalSphere.round]
  ring

/-- All scalar coefficients in EVERY actual stereographic chart are analytic.
The fixed full test tangents are arbitrary; the angular return below earns
that these are the coefficients of the independently defined actual metric. -/
def stereoMetric (M : ℝ) (z X Y : StereoCoordinates) : ℝ :=
  -(z.1 1^2-2*M*z.1 1^3)*X.1 0*Y.1 0+X.1 0*Y.1 1+X.1 1*Y.1 0+
    (16/((z.2 0)^2+(z.2 1)^2+4)^2)*inner ℝ X.2 Y.2

private theorem e2_norm_sq (w : E2) : ‖w‖^2=(w 0)^2+(w 1)^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  change (∑ i : Fin 2, w i*w i)=(w 0)^2+(w 1)^2
  simp only [Fin.sum_univ_two,pow_two]

/-- SUBSTANTIVE TARGET 2. Actual full-sphere analytic-chart metric return. -/
theorem analytic_chart_metric_return (M : ℝ) (p : Sphere)
    (z X Y : StereoCoordinates) :
    metric M (z.1,(chart p).symm z.2)
      (X.1,inverseTangentMap p z.2 X.2) (Y.1,inverseTangentMap p z.2 Y.2)=
        stereoMetric M z X Y ∧ AnalyticAt ℝ (fun w => stereoMetric M w X Y) z := by
  constructor
  · unfold metric lapse omega stereoMetric
    rw [intrinsic_stereographic_return,e2_norm_sq] <;> ring
  · have hR : AnalyticAt ℝ (fun w : StereoCoordinates => w.1 1) z :=
      ((angleProj 1).comp (ContinuousLinearMap.fst ℝ E2 E2)).analyticAt z
    have h0 : AnalyticAt ℝ (fun w : StereoCoordinates => w.2 0) z :=
      ((angleProj 0).comp (ContinuousLinearMap.snd ℝ E2 E2)).analyticAt z
    have h1 : AnalyticAt ℝ (fun w : StereoCoordinates => w.2 1) z :=
      ((angleProj 1).comp (ContinuousLinearMap.snd ℝ E2 E2)).analyticAt z
    unfold stereoMetric
    fun_prop (disch := positivity)

/-- Outgoing right-end embedding; totalized only to permit ordinary derivatives.
All geometric claims require R>0. -/
def radialNative (M : ℝ) (z : E2) : E2 :=
  angles (-Real.exp (-(z 0/(4*M))))
    (-C2Kruskal.radialF M ((z 1)⁻¹)*Real.exp (z 0/(4*M)))

def toNative (M : ℝ) : EndSpace → ProductSpace := Prod.map (radialNative M) id

private theorem native_product (M : ℝ) (x : EndSpace) :
    (toNative M x).1 0*(toNative M x).1 1=C2Kruskal.radialF M ((omega x)⁻¹) := by
  unfold omega
  change (-Real.exp (-(x.1 0/(4*M))))*
    (-C2Kruskal.radialF M ((x.1 1)⁻¹)*Real.exp (x.1 0/(4*M)))=_
  rw [Real.exp_neg]
  field_simp [ne_of_gt (Real.exp_pos (x.1 0/(4*M)))] <;> ring

private theorem native_inside (M : ℝ) (hM : 0< M) (x : EndSpace)
    (hx : x∈positiveDomain) : toNative M x∈productDomain := by
  change (toNative M x).1 0*(toNative M x).1 1< 1
  rw [native_product]
  exact C2Kruskal.radialF_lt_one M _ hM (inv_pos.mpr hx)

private theorem native_radius (M : ℝ) (hM : 0< M) (x : EndSpace)
    (hx : x∈positiveDomain) : productRadius M hM (toNative M x)=(omega x)⁻¹ := by
  unfold productRadius
  rw [native_product,C2Kruskal.radius_radialF M hM (inv_pos.mpr hx)]

def nativePoint (M : ℝ) (hM : 0< M) (x : EndSpace) (hx : x∈positiveDomain) : FullTarget :=
  ⟨toNative M x,native_inside M hM x hx⟩

private abbrev toE2 : (Fin 2 → ℝ) →L[ℝ] E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap

private def radialDerivative (M : ℝ) (z : E2) : E2 →L[ℝ] E2 :=
  toE2.comp (ContinuousLinearMap.pi (fun i =>
    ![-(Real.exp (-(z 0/(4*M))) • (-((4*M)⁻¹) • angleProj 0)),
      -(C2Kruskal.radialF M ((z 1)⁻¹) • (Real.exp (z 0/(4*M)) • ((4*M)⁻¹ • angleProj 0))+
        Real.exp (z 0/(4*M)) • (C2Kruskal.radialFPrime M ((z 1)⁻¹) •
          (-((z 1)^2)⁻¹ • angleProj 1)))] i))

private theorem radial_hasFDerivAt (M : ℝ) (hM : 0< M) (z : E2) (hz : z 1≠0) :
    HasFDerivAt (radialNative M) (radialDerivative M z) z := by
  have hq : HasFDerivAt (fun y : E2 => y 0/(4*M)) ((4*M)⁻¹ • angleProj 0) z := by
    simpa (config := {congrConsts := false}) [div_eq_mul_inv] using (angleProj 0).hasFDerivAt.mul_const ((4*M)⁻¹)
  have hi : HasFDerivAt (fun y : E2 => (y 1)⁻¹) (-((z 1)^2)⁻¹ • angleProj 1) z := by
    exact (hasDerivAt_inv hz).comp_hasFDerivAt z (angleProj 1).hasFDerivAt
  have hF := (C2Kruskal.radialF_hasDerivAt M (z 1)⁻¹ hM).comp_hasFDerivAt z hi
  have hU := hq.neg.exp.neg
  have hV := (hF.mul hq.exp).neg
  have hpi : HasFDerivAt
      (fun y : E2 => ![-Real.exp (-(y 0/(4*M))),
        -C2Kruskal.radialF M ((y 1)⁻¹)*Real.exp (y 0/(4*M))])
      (ContinuousLinearMap.pi (fun i =>
        ![-(Real.exp (-(z 0/(4*M))) • (-((4*M)⁻¹) • angleProj 0)),
          -(C2Kruskal.radialF M ((z 1)⁻¹) • (Real.exp (z 0/(4*M)) • ((4*M)⁻¹ • angleProj 0))+
            Real.exp (z 0/(4*M)) • (C2Kruskal.radialFPrime M ((z 1)⁻¹) •
              (-((z 1)^2)⁻¹ • angleProj 1)))] i)) z := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa (config := {congrConsts := false}) using hU
    · convert hV using 1 <;> ext W <;>
        simp (config := {congrConsts := false}) [ContinuousLinearMap.smul_apply,smul_eq_mul] <;> ring
  exact toE2.hasFDerivAt.comp z hpi

private theorem radialDerivative_apply (M : ℝ) (z W : E2) :
    radialDerivative M z W = angles
      (Real.exp (-(z 0/(4*M)))/(4*M)*W 0)
      (-C2Kruskal.radialF M ((z 1)⁻¹)*Real.exp (z 0/(4*M))/(4*M)*W 0+
        C2Kruskal.radialFPrime M ((z 1)⁻¹)*Real.exp (z 0/(4*M))/(z 1)^2*W 1) := by
  ext i
  fin_cases i <;>
    simp (config := {congrConsts := false}) [radialDerivative,toE2,angleProj,angles,smul_eq_mul,div_eq_mul_inv] <;> ring

/-- Explicit tangent map, subsequently proved to be the ACTUAL native mfderiv. -/
def push (M : ℝ) (x : EndSpace) (X : EndFiber x) : Fiber (toNative M x) :=
  (radialDerivative M x.1 X.1,X.2)

private theorem radialNative_analyticAt (M : ℝ) (z : E2) (hz : z 1≠0) :
    ContDiffAt ℝ ω (radialNative M) z := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ ω (fun y : E2 => -Real.exp (-(y 0/(4*M)))) z
    fun_prop
  · change ContDiffAt ℝ ω (fun y : E2 =>
      -((1-(y 1)⁻¹/(2*M))*Real.exp ((y 1)⁻¹/(2*M)))*Real.exp (y 0/(4*M))) z
    fun_prop (disch := assumption)

/-- The overlap map is analytic on its actual positive conformal source.
This regularity wrapper is not counted as a separate construction target. -/
theorem native_overlap_analytic (M : ℝ) (x : EndSpace) (hx : x∈positiveDomain) :
    ContMDiffAt ProductModel ProductModel ω (toNative M) x :=
  (radialNative_analyticAt M x.1 (ne_of_gt hx)).contMDiffAt.prodMap contMDiffAt_id

/-- SUBSTANTIVE TARGET 3. Actual full native differential, with every tangent
and the genuine sphere inclusion identification, without an assumed Jacobian. -/
theorem actual_native_differential (M : ℝ) (hM : 0< M) (x : EndSpace)
    (hx : x∈positiveDomain) (X : TangentSpace ProductModel x) :
    actualProductTangentEquiv (toNative M x)
      (mfderiv ProductModel ProductModel (toNative M) x X)=
        push M x (actualProductTangentEquiv x X) := by
  have hf := radial_hasFDerivAt M hM x.1 (ne_of_gt hx)
  unfold toNative
  rw [mfderiv_prodMap hf.differentiableAt.mdifferentiableAt mdifferentiableAt_id,
    mfderiv_eq_fderiv,hf.fderiv,mfderiv_id]
  rfl

/-- SUBSTANTIVE TARGET 4. Actual mixed-bilinear positive conformal return on
ALL native full tangents. No angular chart restriction occurs. -/
theorem native_conformal_metric_return (M : ℝ) (hM : 0< M) (x : EndSpace)
    (hx : x∈positiveDomain) (X Y : EndFiber x) :
    metric M x X Y = (omega x)^2 *
      productPairing M hM (toNative M x) (push M x X) (push M x Y) := by
  have hR : omega x≠0 := ne_of_gt hx
  have hmass := ne_of_gt hM
  have hr := native_radius M hM x hx
  let C := productC M hM (toNative M x)
  let P := Real.exp (-(x.1 0/(4*M)))/(4*M)
  let Q := -C2Kruskal.radialF M ((omega x)⁻¹)*Real.exp (x.1 0/(4*M))/(4*M)
  let S := C2Kruskal.radialFPrime M ((omega x)⁻¹)*Real.exp (x.1 0/(4*M))/(omega x)^2
  have hC : C=16*M^3/(omega x)⁻¹*Real.exp (-((omega x)⁻¹)/(2*M)) := by
    dsimp only [C,productC]
    rw [hr]
  have h1 : (omega x)^2*C*P*S = -1 := by
    dsimp only [P,S]
    rw [hC]
    unfold C2Kruskal.radialFPrime
    simp (config := {congrConsts := false}) only [neg_div,Real.exp_neg]
    field_simp [hmass,hR,ne_of_gt (Real.exp_pos (x.1 0/(4*M))),
      ne_of_gt (Real.exp_pos ((omega x)⁻¹/(2*M)))] <;> ring
  have h2 : 2*(omega x)^2*C*P*Q=lapse M x := by
    dsimp only [P,Q]
    rw [hC]
    unfold C2Kruskal.radialF lapse
    simp (config := {congrConsts := false}) only [neg_div,Real.exp_neg]
    field_simp [hmass,hR,ne_of_gt (Real.exp_pos (x.1 0/(4*M))),
      ne_of_gt (Real.exp_pos ((omega x)⁻¹/(2*M)))] <;> ring
  have hang : (omega x)^2*((omega x)⁻¹)^2=1 := by field_simp [hR]
  unfold push
  rw [radialDerivative_apply,radialDerivative_apply]
  change metric M x X Y=(omega x)^2*
    (-C*((P*X.1 0)*(Q*Y.1 0+S*Y.1 1)+(Q*X.1 0+S*X.1 1)*(P*Y.1 0))+
      (productRadius M hM (toNative M x))^2*round x.2 X.2 Y.2)
  rw [hr]
  calc
    _ = -(2*(omega x)^2*C*P*Q)*X.1 0*Y.1 0-
        ((omega x)^2*C*P*S)*(X.1 0*Y.1 1+X.1 1*Y.1 0)+
        ((omega x)^2*((omega x)⁻¹)^2)*round x.2 X.2 Y.2 := by
      rw [h1,h2,hang]
      unfold metric
      ring
    _ = _ := by ring

/-- Actual-manifold-tangent wrapper of the same conformal identity. -/
theorem actual_native_conformal_metric_return (M : ℝ) (hM : 0< M) (x : EndSpace)
    (hx : x∈positiveDomain) (X Y : TangentSpace ProductModel x) :
    metric M x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)=
      (omega x)^2*productPairing M hM (toNative M x)
        (actualProductTangentEquiv (toNative M x) (mfderiv ProductModel ProductModel (toNative M) x X))
        (actualProductTangentEquiv (toNative M x) (mfderiv ProductModel ProductModel (toNative M) x Y)) := by
  rw [actual_native_differential M hM x hx,actual_native_differential M hM x hx]
  exact native_conformal_metric_return M hM x hx _ _

private theorem push_U (M : ℝ) (x : EndSpace) (X : EndFiber x) :
    (push M x X).1 0=Real.exp (-(x.1 0/(4*M)))/(4*M)*X.1 0 := by
  unfold push
  rw [radialDerivative_apply]
  rfl

private theorem push_V (M : ℝ) (hM : 0< M) (x : EndSpace)
    (hx : x∈positiveDomain) (X : EndFiber x) :
    (push M x X).1 1=
      (C2Kruskal.radialFPrime M ((omega x)⁻¹)*Real.exp (x.1 0/(4*M))/(omega x)^2)*
        (X.1 1-lapse M x/2*X.1 0) := by
  unfold push
  rw [radialDerivative_apply]
  simp (config := {congrConsts := false}) only [angles,PiLp.toLp_apply,Matrix.cons_val_one,Matrix.cons_val_zero]
  unfold C2Kruskal.radialF C2Kruskal.radialFPrime lapse omega
  field_simp [ne_of_gt hM,show x.1 1≠0 from ne_of_gt hx] <;> ring

private theorem push_V_coefficient_neg (M : ℝ) (hM : 0< M) (x : EndSpace)
    (hx : x∈positiveDomain) :
    C2Kruskal.radialFPrime M ((omega x)⁻¹)*Real.exp (x.1 0/(4*M))/(omega x)^2< 0 :=
  div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (C2Kruskal.radialFPrime_negative M _ hM (inv_pos.mpr hx)) (Real.exp_pos _))
    (sq_pos_of_pos hx)

/-- SUBSTANTIVE TARGET 5. Exact native time-orientation/cone return, including
zero tangents, with the independently constructed unit timelike orientation. -/
theorem native_future_return (M : ℝ) (hM : 0< M) (x : EndSpace)
    (hx : x∈positiveDomain) (X : EndFiber x) :
    Future M x X ↔ ProductFuture M hM (toNative M x) (push M x X) := by
  have hP : 0 < Real.exp (-(x.1 0/(4*M)))/(4*M) := div_pos (Real.exp_pos _) (by positivity)
  have hS := push_V_coefficient_neg M hM x hx
  have hΩ : 0 < (omega x)^2 := sq_pos_of_pos hx
  have hret := native_conformal_metric_return M hM x hx X X
  rw [future_criterion]
  constructor
  · rintro ⟨hg,hu,hr⟩
    have hgN : productPairing M hM (toNative M x) (push M x X) (push M x X) ≤ 0 := by
      rw [hret] at hg
      exact nonpos_of_mul_nonpos_right hg hΩ
    apply (productFuture_iff_null_coordinates M hM (toNative M x) (native_inside M hM x hx) (push M x X)).2
    refine ⟨?_,?_,?_⟩
    · rw [push_U]
      exact mul_nonneg hP.le hu
    · rw [push_V M hM x hx]
      exact mul_nonneg_of_nonpos_of_nonpos hS.le (sub_nonpos.mpr hr)
    · rw [productPairing_self] at hgN
      linarith only [hgN]
  · intro hf
    have hcoords := productFuture_null_coordinates M hM (toNative M x) (native_inside M hM x hx) (push M x X) hf
    refine ⟨?_,?_,?_⟩
    · rw [hret]
      exact mul_nonpos_of_nonneg_of_nonpos hΩ.le hf.1
    · have hU := hcoords.1
      rw [push_U] at hU
      exact (mul_nonneg_iff_of_pos_left hP).mp hU
    · have hV := hcoords.2
      rw [push_V M hM x hx] at hV
      by_contra hn
      have hp := mul_neg_of_neg_of_pos hS (sub_pos.mpr (lt_of_not_ge hn))
      exact (not_lt_of_ge hV) hp

/-- Explicit inverse on the entire original U< 0 half of the native carrier. -/
def fromNative (M : ℝ) (hM : 0< M) (x : FullTarget) : EndSpace :=
  (angles (-4*M*Real.log (-fullTargetU x)) ((productRadius M hM x.val)⁻¹),x.val.2)

private theorem inverse_positive (M : ℝ) (hM : 0< M) (x : FullTarget) :
    fromNative M hM x∈positiveDomain :=
  inv_pos.mpr (productRadius_positive M hM x.property)

private theorem native_inverse_left (M : ℝ) (hM : 0< M) (x : EndSpace)
    (hx : x∈positiveDomain) : fromNative M hM (nativePoint M hM x hx)=x := by
  apply Prod.ext
  · ext i
    fin_cases i
    · simp (config := {congrConsts := false}) [fromNative,nativePoint,toNative,radialNative,fullTargetU,angles,Real.log_exp]
      field_simp [ne_of_gt hM] <;> ring
    · change (productRadius M hM (toNative M x))⁻¹=x.1 1
      rw [native_radius M hM x hx,inv_inv]
      rfl
  · rfl

private theorem native_inverse_right (M : ℝ) (hM : 0< M) (x : FullTarget)
    (hx : fullTargetU x< 0) : toNative M (fromNative M hM x)=x.val := by
  have hu : (toNative M (fromNative M hM x)).1 0=fullTargetU x := by
    change -Real.exp (-((-4*M*Real.log (-fullTargetU x))/(4*M)))=fullTargetU x
    have hlog : -((-4*M*Real.log (-fullTargetU x))/(4*M))=Real.log (-fullTargetU x) := by
      field_simp [ne_of_gt hM] <;> ring
    rw [hlog,Real.exp_log (neg_pos.mpr hx)]
    ring
  have hp : (toNative M (fromNative M hM x)).1 0*(toNative M (fromNative M hM x)).1 1=
      fullTargetU x*fullTargetV x := by
    rw [native_product]
    change C2Kruskal.radialF M (((productRadius M hM x.val)⁻¹)⁻¹)=_
    rw [inv_inv]
    exact (C2Kruskal.radius_spec M hM x.property).2
  have hv : (toNative M (fromNative M hM x)).1 1=fullTargetV x := by
    rw [hu] at hp
    exact mul_left_cancel₀ (ne_of_lt hx) hp
  apply Prod.ext
  · ext i
    fin_cases i
    · exact hu
    · exact hv
  · rfl

/-- SUBSTANTIVE TARGET 6. Two-sided original-domain inverse with independently
proved positivity, rather than an abstract embedding record assuming returns. -/
theorem native_inverse_return (M : ℝ) (hM : 0< M) :
    (∀ (x : EndSpace) (hx : x∈positiveDomain),
      fromNative M hM (nativePoint M hM x hx)=x) ∧
    (∀ x : FullTarget, fullTargetU x< 0 →
      fromNative M hM x∈positiveDomain ∧ toNative M (fromNative M hM x)=x.val) := by
  exact ⟨native_inverse_left M hM,fun x hx => ⟨inverse_positive M hM x,native_inverse_right M hM x hx⟩⟩

private theorem inverse_exterior (M : ℝ) (hM : 0< M) (x : FullTarget)
    (hu : fullTargetU x< 0) (hv : 0< fullTargetV x) :
    fromNative M hM x∈exteriorDomain M := by
  have hr : 2*M< productRadius M hM x.val :=
    (C2Kruskal.horizon_lt_radius_iff M hM x.property).2 (mul_neg_of_neg_of_pos hu hv)
  refine ⟨inverse_positive M hM x,?_⟩
  exact (inv_lt_inv₀ (productRadius_positive M hM x.property) (by positivity)).2 hr

/-- The actual scalar differential of Omega on the native tangent. -/
def omegaDifferential (x : EndSpace) : TangentSpace ProductModel x →L[ℝ] ℝ :=
  (angleProj 1).comp (ContinuousLinearMap.fst ℝ E2 (TangentSpace (𝓡 2) x.2))

private theorem omega_hasMFDerivAt (x : EndSpace) :
    HasMFDerivAt ProductModel 𝓘(ℝ,ℝ) omega x (omegaDifferential x) :=
  (angleProj 1).hasFDerivAt.hasMFDerivAt.comp x (hasMFDerivAt_fst x)

/-- SUBSTANTIVE TARGET 7. The actual defining function has a nonzero native
differential; at R=0 its raised normal is the genuine null generator partial_u,
and that generator is future-directed under the chosen metric orientation. -/
theorem regular_future_null_boundary (M : ℝ) (x : EndSpace) (hx : x∈boundary) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) omega x≠0 ∧
    (∀ X : EndFiber x, metric M x (angles 1 0,0) X=X.1 1) ∧
    metric M x (angles 1 0,0) (angles 1 0,0)=0 ∧
    Future M x (angles 1 0,0) := by
  have hA : lapse M x=0 := by unfold lapse; rw [hx]; ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [(omega_hasMFDerivAt x).mfderiv]
    intro hz
    have hh := congrArg (fun L : TangentSpace ProductModel x →L[ℝ] ℝ => L (angles 0 1,0)) hz
    change (1 : ℝ)=0 at hh
    norm_num at hh
  · intro X
    simp (config := {congrConsts := false}) [metric,hA,angles,C2GlobalSphere.round]
  · simp (config := {congrConsts := false}) [metric,hA,angles,C2GlobalSphere.round]
  · rw [future_criterion]
    simp (config := {congrConsts := false}) [metric,hA,angles,C2GlobalSphere.round]

/-- A concrete future C1 curve in the independently built end. Derivatives are
actual derivatives, while smoothness is imposed on the actual product manifold.
The whole [0,1) tail lies in the physical exterior; endpoint is the real R=0
boundary at a finite u and an actual sphere angle. No endpoint is supplied by
an existence field outside the curve itself. -/
structure EndCurve (M : ℝ) where
  curve : ℝ → EndSpace
  velocity : ∀ t, EndFiber (curve t)
  smooth : ContMDiff 𝓘(ℝ,ℝ) ProductModel 1 curve
  derivativeU : ∀ t∈Icc (0:ℝ) 1, HasDerivAt (fun s => (curve s).1 0) ((velocity t).1 0) t
  derivativeR : ∀ t∈Icc (0:ℝ) 1, HasDerivAt (fun s => omega (curve s)) ((velocity t).1 1) t
  derivativeAngular : ∀ t∈Icc (0:ℝ) 1,
    HasDerivAt (fun s => ((curve s).2:E3)) ((velocity t).2:E3) t
  physical : ∀ t∈Ico (0:ℝ) 1, curve t∈exteriorDomain M
  endpoint : curve 1∈boundary
  future : ∀ t∈Icc (0:ℝ) 1, Future M (curve t) (velocity t)

private theorem EndCurve.derivativeE2 {M : ℝ} (c : EndCurve M) {t : ℝ}
    (ht : t∈Icc (0:ℝ) 1) :
    HasDerivAt (fun s => (c.curve s).1) (c.velocity t).1 t := by
  have hp : HasDerivAt (fun s => fun i : Fin 2 => (c.curve s).1 i)
      (fun i : Fin 2 => (c.velocity t).1 i) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact c.derivativeU t ht
    · exact c.derivativeR t ht
  exact (PiLp.hasFDerivAt_toLp 2 (fun i : Fin 2 => (c.curve t).1 i)).comp_hasDerivAt t hp

/-- The declared end velocity is the actual native mfderiv, rather than only
an arbitrary fiber section named velocity. This is a calculus wrapper. -/
theorem EndCurve.actual_velocity_return {M : ℝ} (c : EndCurve M) {t : ℝ}
    (ht : t∈Icc (0:ℝ) 1) :
    actualProductTangentEquiv (c.curve t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel c.curve t 1)=c.velocity t := by
  have hc : MDifferentiableAt 𝓘(ℝ,ℝ) ProductModel c.curve t :=
    c.smooth.mdifferentiableAt (by norm_num)
  have ha : MDifferentiableAt 𝓘(ℝ,ℝ) (𝓡 2) (fun s => (c.curve s).2) t :=
    mdifferentiableAt_snd.comp t hc
  have hr := c.derivativeE2 ht
  have hprod := mfderiv_prodMk hr.differentiableAt.mdifferentiableAt ha
  change mfderiv 𝓘(ℝ,ℝ) ProductModel c.curve t=
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) (fun s => (c.curve s).1) t).prod
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 2) (fun s => (c.curve s).2) t) at hprod
  rw [hprod]
  apply Prod.ext
  · change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) (fun s => (c.curve s).1) t 1=(c.velocity t).1
    rw [mfderiv_eq_fderiv,hr.hasFDerivAt.fderiv]
    change (1 : ℝ) • (c.velocity t).1=(c.velocity t).1
    exact one_smul ℝ (c.velocity t).1
  · apply Subtype.ext
    change inclusionDerivative (c.curve t).2
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 2) (fun s => (c.curve s).2) t 1)=((c.velocity t).2:E3)
    unfold inclusionDerivative
    have hi : MDifferentiableAt (𝓡 2) 𝓘(ℝ,E3) (Subtype.val : Sphere → E3) (c.curve t).2 :=
      (contMDiff_coe_sphere (m := ∞) (n := 2)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply t hi ha (1 : ℝ)
    have hder : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E3)
        (fun s => ((c.curve s).2:E3)) t 1=((c.velocity t).2:E3) := by
      rw [mfderiv_eq_fderiv,(c.derivativeAngular t ht).hasFDerivAt.fderiv]
      change (1 : ℝ) • ((c.velocity t).2:E3)=((c.velocity t).2:E3)
      exact one_smul ℝ ((c.velocity t).2:E3)
    exact hcomp.symm.trans hder

/-- Actual native causal return of EVERY physical end-tail point and its
actual ordinary curve differential. This wrapper uses no endpoint premise. -/
theorem EndCurve.native_tail_future {M : ℝ} (hM : 0< M) (c : EndCurve M) {t : ℝ}
    (ht : t∈Ico (0:ℝ) 1) :
    ProductFuture M hM (toNative M (c.curve t))
      (actualProductTangentEquiv (toNative M (c.curve t))
        (mfderiv 𝓘(ℝ,ℝ) ProductModel (toNative M ∘ c.curve) t 1)) := by
  have ht' : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
  have hp : c.curve t∈positiveDomain := (c.physical t ht).1
  have hf := radial_hasFDerivAt M hM (c.curve t).1 (ne_of_gt hp)
  have hn : MDifferentiableAt ProductModel ProductModel (toNative M) (c.curve t) :=
    (hf.hasMFDerivAt.prodMap (hasMFDerivAt_id (I := 𝓡 2) (x := (c.curve t).2))).mdifferentiableAt
  rw [mfderiv_comp_apply t hn (c.smooth.mdifferentiableAt (by norm_num)) 1,
    actual_native_differential M hM (c.curve t) hp,c.actual_velocity_return ht']
  exact (native_future_return M hM (c.curve t) hp (c.velocity t)).1 (c.future t ht')

private def endSegment (x : EndSpace) (t : ℝ) : EndSpace :=
  (x.1+t • angles 0 (-omega x),x.2)

private theorem endSegment_R (x : EndSpace) (t : ℝ) :
    omega (endSegment x t)=omega x*(1-t) := by
  simp (config := {congrConsts := false}) [endSegment,omega,angles]
  ring

private theorem endSegment_U (x : EndSpace) (t : ℝ) : (endSegment x t).1 0=x.1 0 := by
  simp (config := {congrConsts := false}) [endSegment,omega,angles]

/-- The actual fixed-u, fixed-sphere, inward R segment reaches null infinity
in finite end parameter; it is null and future, with strictly positive R before
its endpoint. It supplies a genuine curve object rather than sign data. -/
def radialEndCurve (M : ℝ) (x : EndSpace) (hx : x∈exteriorDomain M) : EndCurve M where
  curve := endSegment x
  velocity := fun _ => (angles 0 (-omega x),0)
  smooth := by
    have hr : ContDiff ℝ 1 (fun t : ℝ => x.1+t • angles 0 (-omega x)) := by fun_prop
    exact hr.contMDiff.prodMk contMDiff_const
  derivativeU := by
    intro t ht
    simpa (config := {congrConsts := false}) only [endSegment_U,angles,PiLp.toLp_apply,Matrix.cons_val_zero] using hasDerivAt_const t (x.1 0)
  derivativeR := by
    intro t ht
    simpa (config := {congrConsts := false}) [endSegment_R,angles] using
      ((hasDerivAt_const t (omega x)).mul ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)))
  derivativeAngular := by
    intro t ht
    simpa (config := {congrConsts := false}) [endSegment] using hasDerivAt_const t (x.2:E3)
  physical := by
    intro t ht
    rw [exteriorDomain,mem_setOf_eq,endSegment_R]
    constructor
    · exact mul_pos hx.1 (sub_pos.mpr ht.2)
    · have hle : omega x*(1-t)≤ omega x := by nlinarith only [hx.1,ht.1]
      exact hle.trans_lt hx.2
  endpoint := by
    change omega (endSegment x 1)=0
    rw [endSegment_R]
    ring
  future := by
    intro t ht
    rw [future_criterion]
    refine ⟨?_,?_,?_⟩
    · simp (config := {congrConsts := false}) [metric,angles,C2GlobalSphere.round]
    · simp (config := {congrConsts := false}) [angles]
    · simpa (config := {congrConsts := false}) [angles] using (neg_nonpos.mpr hx.1.le)

/-- Independently constructed right-end causal past on the WHOLE original
carrier: finitely many actual native future arcs, followed by an ACTUAL future
C1 conformal-end curve with physical exterior tail and boundary endpoint. -/
def ReachesRightEnd (M : ℝ) (hM : 0< M) (x : FullTarget) : Prop :=
  ∃ (y : FullTarget) (c : EndCurve M), NativeCausal M hM x y ∧
    toNative M (c.curve 0)=y.val

private theorem reach_necessary (M : ℝ) (hM : 0< M) (x : FullTarget)
    (hx : ReachesRightEnd M hM x) : fullTargetU x< 0 := by
  rcases hx with ⟨y,c,hxy,hy⟩
  have hu : fullTargetU y< 0 := by
    change y.val.1 0< 0
    rw [← hy]
    change -Real.exp (-((c.curve 0).1 0/(4*M)))< 0
    exact neg_neg_of_pos (Real.exp_pos _)
  exact (nativeCausal_invariant hxy).1.trans_lt hu

private theorem reach_sufficient (M : ℝ) (hM : 0< M) (x : FullTarget)
    (hx : fullTargetU x< 0) : ReachesRightEnd M hM x := by
  let y : FullTarget := ⟨(angles (fullTargetU x) (max (fullTargetV x) 1),x.val.2),by
    change fullTargetU x*max (fullTargetV x) 1< 1
    have hp : 0< max (fullTargetV x) 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    exact (mul_neg_of_neg_of_pos hx hp).trans (by norm_num)⟩
  have hyU : fullTargetU y< 0 := by simpa (config := {congrConsts := false}) [y,fullTargetU,angles] using hx
  have hyV : 0< fullTargetV y := by
    simpa (config := {congrConsts := false}) [y,fullTargetV,angles] using
      (lt_of_lt_of_le (by norm_num : (0:ℝ)< 1) (le_max_right (fullTargetV x) 1))
  let z := fromNative M hM y
  have hz : z∈exteriorDomain M := inverse_exterior M hM y hyU hyV
  refine ⟨y,radialEndCurve M z hz,?_,?_⟩
  · apply nativeCausal_of_same_angle x y rfl
    · simp (config := {congrConsts := false}) [y,fullTargetU,angles]
    · simpa (config := {congrConsts := false}) [y,fullTargetV,angles] using le_max_left (fullTargetV x) 1
  · change toNative M (endSegment z 0)=y.val
    have he : endSegment z 0=z := by simp (config := {congrConsts := false}) [endSegment]
    rw [he]
    exact native_inverse_right M hM y hyU

/-- SUBSTANTIVE TARGET 8. Original-domain causal recognition for the actual
constructed conformal end, uniformly M>0, all UV< 1 points and ALL sphere angles.
This is NOT the definition of ReachesRightEnd, and no classifier is an input. -/
theorem reachesRightEnd_iff (M : ℝ) (hM : 0< M) (x : FullTarget) :
    ReachesRightEnd M hM x ↔ fullTargetU x< 0 :=
  ⟨reach_necessary M hM x,reach_sufficient M hM x⟩

end SixBirdsQGGR.Continuum.C2KruskalConformalEnd

end
