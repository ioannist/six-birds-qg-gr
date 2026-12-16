import SixBirdsQGGR.Continuum.KerrCornerAttachment
import SixBirdsQGGR.Continuum.KerrOuterLorentzNeighborhood

/-! P5131 SOURCE ONLY; original V2.C2.FAMILY. Actual countable EF signs,
actual overlap cone comparisons, and a whole-sphere corner refinement.
No global field/gluing/metric-descent endpoint is assumed or asserted.
Root owns compilation and exported axioms. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Module
open scoped BigOperators Topology Manifold RealInnerProductSpace ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrActualTimeOrientation
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual C2CarterRegularEF C2CarterRegularEF.Patches

/-- This is the sign of the ACTUAL signed EF metric. -/
def efSign (incoming : Bool) : ℝ := if incoming then 1 else -1

theorem efSign_square (incoming : Bool) : (efSign incoming)^2=1 := by
  cases incoming <;> norm_num [efSign]

theorem efSign_other (b : Region) (c : Chart) : efSign (other b c).1 = -efSign c.1 := by
  rcases c with ⟨i,k,s⟩
  cases i <;> dsimp only [efSign,other] <;> norm_num

theorem change_parameter_other (b : Region) (c : Chart) :
    potential (other b c)-potential c = -efSign c.1 := by
  rw [potential_other]
  cases c.1 <;> norm_num [efSign]

def blockSign (b : Region) : ℝ := if b=.middle then -1 else 1

/-- The existing sheet sign is used literally, including every integer tag. -/
theorem sign_cocycle (b : Region) (c : Chart) :
    orientationSign (other b c)=blockSign b*orientationSign c :=
  orientation_incidence b c

theorem signs_product (b : Region) (c : Chart) :
    orientationSign c*orientationSign (other b c)=blockSign b := by
  rw [sign_cocycle]
  calc
    orientationSign c * (blockSign b * orientationSign c) =
        blockSign b * (orientationSign c)^2 := by ring
    _ = blockSign b := by rw [orientationSign_square,mul_one]

/-- Actual independent bilinear form, not a tensor-record assumption. -/
theorem signedKerr_smul (s M a b c : ℝ) (x : Space) (u v : Fiber x) :
    signedKerr s M a x (b • u) (c • v)=b*c*signedKerr s M a x u v := by
  dsimp only [signedKerr,C2GlobalSphere.round]
  simp (config := {congrConsts := false}) [inner_smul_left,inner_smul_right,smul_eq_mul]
  ring

def efOrientation (Q : C2CarterRegularEF.Parameters) (c : Chart) (x : Space) : Fiber x :=
  orientationSign c • Null.orientation x.2 (kerrH Q.M Q.a x) (efSign c.1)

theorem efOrientation_unit (Q : C2CarterRegularEF.Parameters) (c : Chart) (x : Space)
    (hx : x∈regularSet Q) :
    signedKerr (efSign c.1) Q.M Q.a x (efOrientation Q c x) (efOrientation Q c x)= -1 := by
  unfold efOrientation
  rw [signedKerr_smul,signed_orientation_unit_regular Q _ (efSign_square c.1) x hx]
  nlinarith [orientationSign_square c]

/-- This sign computation includes the entire negative-r block III. -/
theorem block_delta_sign (Q : C2CarterRegularEF.Parameters) (b : Region)
    (x : Regular Q) (hx : x∈blockDomain Q b) :
    0 < blockSign b*Delta Q.M Q.a (x.val.1 1) := by
  rw [Delta_factor Q.M Q.a _ Q.hsub]
  have ho := C2KerrTarget.horizon_radii_distinct Q.M Q.a Q.hsub
  cases b
  · change 0 < (1:ℝ)*((x.val.1 1-rp Q.M Q.a)*(x.val.1 1-rm Q.M Q.a))
    simpa (config := {congrConsts := false}) only [one_mul] using mul_pos (sub_pos.mpr hx) (sub_pos.mpr (lt_trans ho hx))
  · change 0 < (-1:ℝ)*((x.val.1 1-rp Q.M Q.a)*(x.val.1 1-rm Q.M Q.a))
    have hn := mul_neg_of_neg_of_pos (sub_neg.mpr hx.2) (sub_pos.mpr hx.1)
    linarith
  · change 0 < (1:ℝ)*((x.val.1 1-rp Q.M Q.a)*(x.val.1 1-rm Q.M Q.a))
    simpa (config := {congrConsts := false}) only [one_mul] using mul_pos_of_neg_of_neg
      (sub_neg.mpr (lt_trans hx ho)) (sub_neg.mpr hx)

/-- Both directions of the ACTUAL transition comparison, with the sign
parameter earned from the source EF kind. No r>0 assumption enters. -/
theorem transition_orientation_pairing_both (Q : C2CarterRegularEF.Parameters)
    (incoming : Bool) (x : Space) (hx : x∈regularSet Q)
    (hD : Delta Q.M Q.a (x.1 1)≠0) :
    signedKerr (-efSign incoming) Q.M Q.a (transition (-efSign incoming) Q.M Q.a x)
      (transitionTangent (-efSign incoming) Q.M Q.a x
        (Null.orientation x.2 (kerrH Q.M Q.a x) (efSign incoming)))
      (Null.orientation (transition (-efSign incoming) Q.M Q.a x).2
        (kerrH Q.M Q.a (transition (-efSign incoming) Q.M Q.a x)) (-efSign incoming)) =
      -(orientationNumerator Q.M Q.a x/(rhoSq Q.a x*Delta Q.M Q.a (x.1 1))) := by
  have hS : rhoSq Q.a x≠0 := ne_of_gt hx
  have hH : kerrH Q.M Q.a (transition (-efSign incoming) Q.M Q.a x)=kerrH Q.M Q.a x := rfl
  unfold signedKerr
  rw [transition_axial]
  simp (config := {congrConsts := false}) only [Null.orientation,transitionTangent,angles,
    Matrix.cons_val_zero,Matrix.cons_val_one,map_zero,C2GlobalSphere.round,Submodule.coe_zero,
    inner_zero_right,mul_zero,zero_mul,add_zero,zero_add]
  rw [hH,q_eq]
  unfold orientationNumerator kerrH rhoSq timeSlope angleSlope Delta at *
  generalize hsEq : (x.1 1)^2+Q.a^2*((x.2:E3) 2)^2=sigma0 at hS ⊢
  generalize hdEq : (x.1 1)^2-2*Q.M*x.1 1+Q.a^2=delta0 at hD ⊢
  cases incoming <;> simp (config := {congrConsts := false}) only [efSign,Bool.false_eq_true,if_false,if_true]
  all_goals field_simp [hS,hD]
  all_goals subst sigma0; subst delta0; ring

/-- Strict cone compatibility on EVERY declared old cross-copy overlap.
The transported reference and target reference have negative actual pairing. -/
theorem old_overlap_pairing_negative (Q : C2CarterRegularEF.Parameters)
    (b : Region) (c : Chart) (x : Regular Q) (hx : x∈blockDomain Q b) :
    signedKerr (efSign (other b c).1) Q.M Q.a
      (transition (potential (other b c)-potential c) Q.M Q.a x.val)
      (orientationSign c • transitionTangent (potential (other b c)-potential c) Q.M Q.a x.val
        (Null.orientation x.val.2 (kerrH Q.M Q.a x.val) (efSign c.1)))
      (efOrientation Q (other b c)
        (transition (potential (other b c)-potential c) Q.M Q.a x.val)) < 0 := by
  rw [change_parameter_other]
  dsimp only [efOrientation]
  rw [efSign_other]
  rw [signedKerr_smul,transition_orientation_pairing_both Q c.1 x.val x.property
    (block_delta_ne Q b x hx),signs_product]
  have hn := orientationNumerator_positive_regular Q x.val x.property
  have hd := block_delta_sign Q b x hx
  have hs : 0 < rhoSq Q.a x.val := x.property
  have hb : (blockSign b)^2=1 := by cases b <;> norm_num [blockSign]
  have hDn : Delta Q.M Q.a (x.val.1 1)≠0 := block_delta_ne Q b x hx
  have he : blockSign b * (-(orientationNumerator Q.M Q.a x.val /
        (rhoSq Q.a x.val*Delta Q.M Q.a (x.val.1 1)))) =
      -(orientationNumerator Q.M Q.a x.val /
        (rhoSq Q.a x.val*(blockSign b*Delta Q.M Q.a (x.val.1 1)))) := by
    cases b <;> simp only [blockSign,reduceCtorEq,if_false,if_true] <;> field_simp [ne_of_gt hs,hDn] <;> ring
  rw [he]
  exact neg_lt_zero.mpr (div_pos hn (mul_pos hs hd))

/-! Null-coframe selection, independent of an angular frame or Killing field. -/

/-- Elementary two-null-coordinate cone selection. -/
theorem scalar_cone_selection (l n q σ : ℝ) (hq : 0≤ q)
    (ht : 2*l*n+q< 0) (hσ : σ^2=1) :
    σ*(n-l/2)< 0 ↔ 0< σ*l := by
  have hln : l*n< 0 := by nlinarith
  have hprod : (σ*l)*(σ*n)< 0 := by
    have he : (σ*l)*(σ*n)=l*n := by
      calc
        (σ*l)*(σ*n)=σ^2*(l*n) := by ring
        _=l*n := by rw [hσ,one_mul]
    rw [he]
    exact hln
  constructor
  · intro hp
    by_contra hn
    have hl : σ*l≤ 0 := le_of_not_gt hn
    have hne : σ*l≠0 := by intro hz; rw [hz,zero_mul] at hprod; exact (lt_irrefl 0) hprod
    have hl' : σ*l< 0 := lt_of_le_of_ne hl hne
    have hn' : 0< σ*n := (mul_neg_iff.mp hprod).resolve_left (by intro h; linarith [h.1]) |>.2
    nlinarith
  · intro hl
    have hn : σ*n< 0 := (mul_neg_iff.mp hprod).resolve_right (by intro h; linarith [h.1]) |>.2
    nlinarith

/-- For every actual timelike vector, positivity of the signed genuine
null covector is EXACTLY negative pairing with the signed unit reference. -/
theorem signed_cone_selection (Q : C2CarterRegularEF.Parameters) (s σ : ℝ)
    (hs : s^2=1) (hσ : σ^2=1) (x : Space) (hx : x∈regularSet Q)
    (u : Fiber x) (hu : signedKerr s Q.M Q.a x u u< 0) :
    signedKerr s Q.M Q.a x u (σ • Null.orientation x.2 (kerrH Q.M Q.a x) s)< 0 ↔
      0< σ*Null.L x.2 (twist Q.a x) u := by
  let l := Null.L x.2 (twist Q.a x) u
  let n := Null.N x.2 (twist Q.a x) (kerrH Q.M Q.a x) s u
  have hq : 0≤(rho Q.a x)^2*C2GlobalSphere.round x.2 u.2 u.2 := by
    rw [round_positive]
    positivity
  have ht : 2*l*n+(rho Q.a x)^2*C2GlobalSphere.round x.2 u.2 u.2< 0 := by
    rw [signed_null_return_regular Q s x hx] at hu
    dsimp only [Null.pairing] at hu
    change l*n+n*l+(rho Q.a x)^2*C2GlobalSphere.round x.2 u.2 u.2< 0 at hu
    nlinarith
  have he : signedKerr s Q.M Q.a x u (σ • Null.orientation x.2 (kerrH Q.M Q.a x) s)=σ*(n-l/2) := by
    rw [signed_null_return_regular Q s x hx]
    unfold Null.pairing Null.N Null.L Null.orientation
    simp (config := {congrConsts := false}) [Null.angles_zero,angles,C2GlobalSphere.round,
      inner_smul_right,smul_eq_mul]
    dsimp [n,l,Null.N,Null.L]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
  rw [he]
  exact scalar_cone_selection l n _ σ hq ht hσ

/-! Root-specific corner amplitudes. They are regular at the entire corner
sphere; no singular EF time or logarithm occurs in an amplitude. -/
abbrev Parameters := C2KerrCornerAttachment.Parameters
variable (P : Parameters)

def cornerDirection (inner : Bool) (x : Space) : Fiber x :=
  (angles 1 (if inner then -1 else 1),0)

def outerAmplitude (incoming : Bool) (x : Space) : ℝ :=
  C2KerrOuterBifurcation.L P x.2+
    P.a*C2KerrOuterBifurcation.b1 P (C2KerrOuterBifurcation.rr P x)*q x.2*
      C2KerrOuterBifurcation.ecoord incoming x.1*(x.1 1+x.1 0)/
      (2*C2KerrOuterBifurcation.R P (C2KerrOuterBifurcation.rr P x)*
        C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.rr P x))

def innerAmplitude (incoming : Bool) (x : Space) : ℝ :=
  C2KerrInnerBifurcation.L P x.2-
    P.a*efSign incoming*C2KerrInnerBifurcation.b1 P (C2KerrInnerBifurcation.rr P x)*q x.2*
      C2KerrInnerBifurcation.ecoord incoming x.1*(x.1 1-x.1 0)/
      (2*C2KerrInnerBifurcation.R P (C2KerrInnerBifurcation.rr P x)*
        C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.rr P x))

def amplitude (inner incoming : Bool) (x : Space) : ℝ :=
  if inner then innerAmplitude P incoming x else outerAmplitude P incoming x

theorem root_L_positive (inner : Bool) (p : Sphere) :
    0 < (if inner then C2KerrInnerBifurcation.L P p else C2KerrOuterBifurcation.L P p) := by
  cases inner
  · have hR := ne_of_gt (C2KerrOuterBifurcation.R_positive P (C2KerrOuterBifurcation.outer P))
    change (C2KerrOuterBifurcation.outer P)^2+P.a^2≠0 at hR
    have he : C2KerrOuterBifurcation.L P p =
        C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.outer P) p /
          C2KerrOuterBifurcation.R P (C2KerrOuterBifurcation.outer P) := by
      unfold C2KerrOuterBifurcation.L
      rw [q_eq]
      unfold C2KerrOuterBifurcation.omega
        C2KerrOuterBifurcation.Sigma C2KerrOuterBifurcation.R
      field_simp [hR]
      ring
    rw [he]
    exact div_pos (C2KerrOuterBifurcation.Sigma_positive P _
      (C2KerrOuterBifurcation.radii_positive P).2 p) (C2KerrOuterBifurcation.R_positive P _)
  · have hR := ne_of_gt (C2KerrInnerBifurcation.R_positive P (C2KerrInnerBifurcation.center P))
    change (C2KerrInnerBifurcation.center P)^2+P.a^2≠0 at hR
    have he : C2KerrInnerBifurcation.L P p =
        C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.center P) p /
          C2KerrInnerBifurcation.R P (C2KerrInnerBifurcation.center P) := by
      unfold C2KerrInnerBifurcation.L
      rw [q_eq]
      unfold C2KerrInnerBifurcation.omega
        C2KerrInnerBifurcation.Sigma C2KerrInnerBifurcation.R
      field_simp [hR]
      ring
    rw [he]
    exact div_pos (C2KerrInnerBifurcation.Sigma_positive P _
      (C2KerrInnerBifurcation.radii_positive P).2 p) (C2KerrInnerBifurcation.R_positive P _)

theorem amplitude_corner_positive (inner incoming : Bool) (p : Sphere) :
    0< amplitude P inner incoming (angles 0 0,p) := by
  simpa (config := {congrConsts := false}) [amplitude,outerAmplitude,innerAmplitude,
    C2KerrOuterBifurcation.ecoord,C2KerrInnerBifurcation.ecoord,angles] using root_L_positive P inner p

/-- The angular coframe is measured on the actual EF pushforward, not an
arbitrary coordinate substitution. The singular factor is isolated. -/
theorem outer_push_L (incoming : Bool) (x : Space)
    (hx : x∈C2KerrOuterBifurcation.efOverlap P incoming) :
    Null.L (C2KerrOuterBifurcation.efPoint P incoming x).2
      (twist P.a (C2KerrOuterBifurcation.efPoint P incoming x))
      (C2KerrOuterBifurcation.efTangent P incoming x (cornerDirection false x)) =
      efSign incoming/(C2KerrOuterBifurcation.kappa P*
        C2KerrOuterBifurcation.ecoord incoming x.1)*outerAmplitude P incoming x := by
  have hk := ne_of_gt (C2KerrOuterBifurcation.kappa_positive P)
  have hr := (C2KerrOuterBifurcation.radius_collar P _ hx.1).2.1
  have hri := ne_of_gt (sub_pos.mpr hr)
  have hR := ne_of_gt (C2KerrOuterBifurcation.R_positive P (C2KerrOuterBifurcation.rr P x))
  have hE := ne_of_gt (C2KerrOuterBifurcation.E_positive P (C2KerrOuterBifurcation.rr P x))
  have hc := hx.2
  change C2KerrOuterBifurcation.dt P incoming x.1 (angles 1 1)-P.a*
    axial (sphereRotate (C2KerrOuterBifurcation.efPhase P incoming x.1) x.2)
      (tangentRotate (C2KerrOuterBifurcation.efPhase P incoming x.1) x.2
        (0+C2KerrOuterBifurcation.dphase P incoming x.1 (angles 1 1) • axialVector x.2)) = _
  rw [tangentRotate_axial,map_add,map_smul,axial_axialVector,map_zero]
  simp (config := {congrConsts := false}) only [zero_add,smul_eq_mul]
  unfold C2KerrOuterBifurcation.dt C2KerrOuterBifurcation.dphase C2KerrOuterBifurcation.dr
    outerAmplitude C2KerrOuterBifurcation.L
  dsimp only [C2KerrOuterBifurcation.dt]
  cases incoming <;> simp (config := {congrConsts := false}) only
    [efSign,C2KerrOuterBifurcation.esign,C2KerrOuterBifurcation.ecoord,
      C2KerrOuterBifurcation.efRadius,C2KerrOuterBifurcation.rr,
      C2KerrOuterBifurcation.sCoord,C2KerrOuterBifurcation.productS,
      angles,Matrix.cons_val_zero,Matrix.cons_val_one,Bool.false_eq_true,if_false,if_true] at *
  all_goals generalize hrEq : C2KerrOuterBifurcation.radius P (-(x.1 0*x.1 1))=r at hri hR hE ⊢
  all_goals field_simp [hk,hri,hR,hE,hc]
  all_goals ring

theorem inner_push_L (incoming : Bool) (x : Space)
    (hx : x∈C2KerrInnerBifurcation.efOverlap P incoming) :
    Null.L (C2KerrInnerBifurcation.efPoint P incoming x).2
      (twist P.a (C2KerrInnerBifurcation.efPoint P incoming x))
      (C2KerrInnerBifurcation.efTangent P incoming x (cornerDirection true x)) =
      -1/(C2KerrInnerBifurcation.kappa P*
        C2KerrInnerBifurcation.ecoord incoming x.1)*innerAmplitude P incoming x := by
  have hk := C2KerrInnerBifurcation.kappa_ne_zero P
  have hr := (C2KerrInnerBifurcation.radius_collar P _ hx.1).2.1
  have hri := ne_of_lt (sub_neg.mpr hr)
  have hR := ne_of_gt (C2KerrInnerBifurcation.R_positive P (C2KerrInnerBifurcation.rr P x))
  have hE := ne_of_gt (C2KerrInnerBifurcation.E_positive P (C2KerrInnerBifurcation.rr P x))
  have hc := hx.2
  change C2KerrInnerBifurcation.dt P incoming x.1 (angles 1 (-1))-P.a*
    axial (sphereRotate (C2KerrInnerBifurcation.efPhase P incoming x.1) x.2)
      (tangentRotate (C2KerrInnerBifurcation.efPhase P incoming x.1) x.2
        (0+C2KerrInnerBifurcation.dphase P incoming x.1 (angles 1 (-1)) • axialVector x.2)) = _
  rw [tangentRotate_axial,map_add,map_smul,axial_axialVector,map_zero]
  simp (config := {congrConsts := false}) only [zero_add,smul_eq_mul]
  unfold C2KerrInnerBifurcation.dt C2KerrInnerBifurcation.dphase C2KerrInnerBifurcation.dr
    innerAmplitude C2KerrInnerBifurcation.L
  dsimp only [C2KerrInnerBifurcation.dt]
  cases incoming <;> simp (config := {congrConsts := false}) only
    [efSign,C2KerrInnerBifurcation.esign,C2KerrInnerBifurcation.ecoord,
      C2KerrInnerBifurcation.efRadius,C2KerrInnerBifurcation.rr,
      C2KerrInnerBifurcation.sCoord,C2KerrInnerBifurcation.productS,
      angles,Matrix.cons_val_zero,Matrix.cons_val_one,Bool.false_eq_true,if_false,if_true] at *
  all_goals generalize hrEq : C2KerrInnerBifurcation.radius P (-(x.1 0*x.1 1))=r at hri hR hE ⊢
  all_goals field_simp [hk,hri,hR,hE,hc]
  all_goals ring

/-- Exact orientation signs of ALL eight literal root/sign/kind labels. -/
theorem label_orientation_sign (inner : Bool) (k : ℤ) (incoming positive : Bool) :
    orientationSign (C2KerrPuncturedCollarEmbeddings.label inner k incoming positive)=
      if inner then C2KerrPuncturedCollarEmbeddings.branchSign positive
      else efSign incoming*C2KerrPuncturedCollarEmbeddings.branchSign positive := by
  cases inner <;> cases incoming <;> cases positive <;>
    dsimp only [C2KerrPuncturedCollarEmbeddings.label,C2KerrOuterEFCharts.inLabel,
      C2KerrOuterEFCharts.outLabel,C2KerrInnerEFCharts.inLabel,C2KerrInnerEFCharts.outLabel,
      orientationSign,sheetSign,efSign,C2KerrPuncturedCollarEmbeddings.branchSign] <;> norm_num

theorem branch_ratio_positive (positive : Bool) (w : ℝ)
    (hw : 0< C2KerrPuncturedCollarEmbeddings.branchSign positive*w) :
    0< C2KerrPuncturedCollarEmbeddings.branchSign positive/w := by
  cases positive
  · change 0<(-1:ℝ)*w at hw
    change 0<(-1:ℝ)/w
    exact div_pos_of_neg_of_neg (by norm_num) (by linarith)
  · change 0<(1:ℝ)*w at hw
    change 0<(1:ℝ)/w
    exact div_pos (by norm_num) (by linarith)

/-- No positive/negative coordinate branch is silently discarded. -/
theorem outer_signed_push_L_positive (k : ℤ) (incoming positive : Bool) (x : Space)
    (hx : x∈C2KerrOuterBifurcation.efOverlap P incoming)
    (hbranch : 0< C2KerrPuncturedCollarEmbeddings.branchSign positive*
      C2KerrOuterBifurcation.ecoord incoming x.1)
    (hA : 0< outerAmplitude P incoming x) :
    0< orientationSign (C2KerrPuncturedCollarEmbeddings.label false k incoming positive)*
      Null.L (C2KerrOuterBifurcation.efPoint P incoming x).2
        (twist P.a (C2KerrOuterBifurcation.efPoint P incoming x))
        (C2KerrOuterBifurcation.efTangent P incoming x (cornerDirection false x)) := by
  rw [label_orientation_sign,outer_push_L P incoming x hx]
  have he : (efSign incoming*C2KerrPuncturedCollarEmbeddings.branchSign positive)*
      (efSign incoming/(C2KerrOuterBifurcation.kappa P*
        C2KerrOuterBifurcation.ecoord incoming x.1)*outerAmplitude P incoming x)=
      (C2KerrPuncturedCollarEmbeddings.branchSign positive/
        C2KerrOuterBifurcation.ecoord incoming x.1)*
      (outerAmplitude P incoming x/C2KerrOuterBifurcation.kappa P) := by
    cases incoming <;> simp (config := {congrConsts := false}) only [efSign,Bool.false_eq_true,if_false,if_true]
    all_goals (field_simp [ne_of_gt (C2KerrOuterBifurcation.kappa_positive P),hx.2] <;> ring)
  change 0<(efSign incoming*C2KerrPuncturedCollarEmbeddings.branchSign positive)*_
  rw [he]
  exact mul_pos (branch_ratio_positive positive _ hbranch)
    (div_pos hA (C2KerrOuterBifurcation.kappa_positive P))

theorem inner_signed_push_L_positive (k : ℤ) (incoming positive : Bool) (x : Space)
    (hx : x∈C2KerrInnerBifurcation.efOverlap P incoming)
    (hbranch : 0< C2KerrPuncturedCollarEmbeddings.branchSign positive*
      C2KerrInnerBifurcation.ecoord incoming x.1)
    (hA : 0< innerAmplitude P incoming x) :
    0< orientationSign (C2KerrPuncturedCollarEmbeddings.label true k incoming positive)*
      Null.L (C2KerrInnerBifurcation.efPoint P incoming x).2
        (twist P.a (C2KerrInnerBifurcation.efPoint P incoming x))
        (C2KerrInnerBifurcation.efTangent P incoming x (cornerDirection true x)) := by
  rw [label_orientation_sign,inner_push_L P incoming x hx]
  change 0< C2KerrPuncturedCollarEmbeddings.branchSign positive*
    (-1/(C2KerrInnerBifurcation.kappa P*C2KerrInnerBifurcation.ecoord incoming x.1)*
      innerAmplitude P incoming x)
  have he : C2KerrPuncturedCollarEmbeddings.branchSign positive*
      (-1/(C2KerrInnerBifurcation.kappa P*C2KerrInnerBifurcation.ecoord incoming x.1)*
        innerAmplitude P incoming x)=
      (C2KerrPuncturedCollarEmbeddings.branchSign positive/
        C2KerrInnerBifurcation.ecoord incoming x.1)*
      (innerAmplitude P incoming x/(-C2KerrInnerBifurcation.kappa P)) := by
    field_simp [C2KerrInnerBifurcation.kappa_ne_zero P,hx.2] <;> ring
  rw [he]
  exact mul_pos (branch_ratio_positive positive _ hbranch)
    (div_pos hA (neg_pos.mpr (C2KerrInnerBifurcation.kappa_negative P)))

/-- Amplitudes are continuous at the entire corner sphere. Their formulas
are regular there; no selected-coordinate denominator occurs. -/
theorem amplitude_continuous_corner (inner incoming : Bool) (p : Sphere) :
    ContinuousAt (amplitude P inner incoming) (angles 0 0,p) := by
  have h0 : Continuous (fun x : Space => x.1 0) :=
    (angleProj 0).continuous.comp continuous_fst
  have h1 : Continuous (fun x : Space => x.1 1) :=
    (angleProj 1).continuous.comp continuous_fst
  have hq : Continuous (fun x : Space => q x.2) := by
    have he (i : Fin 3) : Continuous (fun x : Space => (x.2:E3) i) :=
      (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) i).continuous.comp
        (continuous_subtype_val.comp continuous_snd)
    exact ((he 0).pow 2).add ((he 1).pow 2)
  have hs : ContinuousAt (fun x : Space => -(x.1 0*x.1 1)) (angles 0 0,p) :=
    (h0.mul h1).neg.continuousAt
  have he (i : Bool) : ContinuousAt (fun x : Space => if i then x.1 1 else x.1 0) (angles 0 0,p) := by
    cases i
    · exact h0.continuousAt
    · exact h1.continuousAt
  cases inner
  · have hr : ContinuousAt (C2KerrOuterBifurcation.rr P) (angles 0 0,p) := by
      have hi : ContinuousAt (C2KerrOuterBifurcation.radius P) (-((angles 0 0) 0*(angles 0 0) 1)) := by
        simpa (config := {congrConsts := false}) [angles] using
          (C2KerrOuterBifurcation.radius_analytic_zero P).continuousAt
      exact hi.comp' (f := fun y : Space => -(y.1 0*y.1 1)) hs
    have hR : ContinuousAt (fun x : Space => C2KerrOuterBifurcation.R P
        (C2KerrOuterBifurcation.rr P x)) (angles 0 0,p) := (hr.pow 2).add continuousAt_const
    have hE : ContinuousAt (fun x : Space => C2KerrOuterBifurcation.E P
        (C2KerrOuterBifurcation.rr P x)) (angles 0 0,p) := by
      have hi : ContinuousAt (C2KerrOuterBifurcation.E P) (C2KerrOuterBifurcation.rr P (angles 0 0,p)) := by
        rw [show (angles 0 0,p)=C2KerrOuterBifurcation.corner p from rfl,C2KerrOuterBifurcation.rr_corner]
        exact (C2KerrOuterBifurcation.E_analytic P _ (C2KerrOuterBifurcation.radii_order P)).continuousAt
      exact hi.comp hr
    have hb : ContinuousAt (fun x : Space => C2KerrOuterBifurcation.b1 P
        (C2KerrOuterBifurcation.rr P x)) (angles 0 0,p) :=
      continuousAt_const.mul (hr.add continuousAt_const)
    have hL : ContinuousAt (fun x : Space => C2KerrOuterBifurcation.L P x.2) (angles 0 0,p) :=
      continuousAt_const.sub (continuousAt_const.mul hq.continuousAt)
    have hnum : ContinuousAt (fun x : Space => P.a*C2KerrOuterBifurcation.b1 P (C2KerrOuterBifurcation.rr P x)*
        q x.2*C2KerrOuterBifurcation.ecoord incoming x.1*(x.1 1+x.1 0)) (angles 0 0,p) :=
      ((((continuousAt_const.mul hb).mul hq.continuousAt).mul (he incoming)).mul (h1.add h0).continuousAt)
    have hden : 2*C2KerrOuterBifurcation.R P (C2KerrOuterBifurcation.rr P (angles 0 0,p))*
        C2KerrOuterBifurcation.E P (C2KerrOuterBifurcation.rr P (angles 0 0,p))≠0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt (C2KerrOuterBifurcation.R_positive P _)))
        (ne_of_gt (C2KerrOuterBifurcation.E_positive P _))
    exact hL.add (hnum.div ((continuousAt_const.mul hR).mul hE) hden)
  · have hr : ContinuousAt (C2KerrInnerBifurcation.rr P) (angles 0 0,p) := by
      have hi : ContinuousAt (C2KerrInnerBifurcation.radius P) (-((angles 0 0) 0*(angles 0 0) 1)) := by
        simpa (config := {congrConsts := false}) [angles] using
          (C2KerrInnerBifurcation.radius_analytic_zero P).continuousAt
      exact hi.comp' (f := fun y : Space => -(y.1 0*y.1 1)) hs
    have hR : ContinuousAt (fun x : Space => C2KerrInnerBifurcation.R P
        (C2KerrInnerBifurcation.rr P x)) (angles 0 0,p) := (hr.pow 2).add continuousAt_const
    have hE : ContinuousAt (fun x : Space => C2KerrInnerBifurcation.E P
        (C2KerrInnerBifurcation.rr P x)) (angles 0 0,p) := by
      have hi : ContinuousAt (C2KerrInnerBifurcation.E P) (C2KerrInnerBifurcation.rr P (angles 0 0,p)) := by
        rw [show (angles 0 0,p)=C2KerrInnerBifurcation.corner p from rfl,C2KerrInnerBifurcation.rr_corner]
        exact (C2KerrInnerBifurcation.E_analytic P _ (C2KerrInnerBifurcation.radii_order P)).continuousAt
      exact hi.comp hr
    have hb : ContinuousAt (fun x : Space => C2KerrInnerBifurcation.b1 P
        (C2KerrInnerBifurcation.rr P x)) (angles 0 0,p) :=
      continuousAt_const.mul (hr.add continuousAt_const)
    have hL : ContinuousAt (fun x : Space => C2KerrInnerBifurcation.L P x.2) (angles 0 0,p) :=
      continuousAt_const.sub (continuousAt_const.mul hq.continuousAt)
    have hnum : ContinuousAt (fun x : Space => P.a*efSign incoming*C2KerrInnerBifurcation.b1 P (C2KerrInnerBifurcation.rr P x)*
        q x.2*C2KerrInnerBifurcation.ecoord incoming x.1*(x.1 1-x.1 0)) (angles 0 0,p) :=
      ((((continuousAt_const.mul hb).mul hq.continuousAt).mul (he incoming)).mul (h1.sub h0).continuousAt)
    have hden : 2*C2KerrInnerBifurcation.R P (C2KerrInnerBifurcation.rr P (angles 0 0,p))*
        C2KerrInnerBifurcation.E P (C2KerrInnerBifurcation.rr P (angles 0 0,p))≠0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt (C2KerrInnerBifurcation.R_positive P _)))
        (ne_of_gt (C2KerrInnerBifurcation.E_positive P _))
    exact hL.sub (hnum.div ((continuousAt_const.mul hR).mul hE) hden)

/-- A genuine smaller OPEN orientation domain, contained in the actual
attachment collar and in the proved local timelike neighborhood. Taking
interior never extends the constant direction to an unbounded full collar. -/
def seedRaw (inner : Bool) : Set Space :=
  C2KerrCornerAttachment.collarSet P inner ∩
    (if inner then C2KerrInnerBifurcation.neighborhood P
      else C2KerrOuterLorentzNeighborhood.neighborhood P) ∩
    {x | 0< amplitude P inner false x ∧ 0< amplitude P inner true x}
def seedSet (inner : Bool) : Set Space := interior (seedRaw P inner)

theorem seedSet_open (inner : Bool) : IsOpen (seedSet P inner) := isOpen_interior

theorem seedSet_spec (inner : Bool) (x : Space) (hx : x∈seedSet P inner) :
    x∈seedRaw P inner := interior_subset hx

/-- Every point of each entire corner sphere lies in the smaller domain. -/
theorem corner_mem_seed (inner : Bool) (p : Sphere) : (angles 0 0,p)∈seedSet P inner := by
  apply mem_interior_iff_mem_nhds.mpr
  have hc : C2KerrCornerAttachment.collarSet P inner ∈ 𝓝 (angles 0 0,p) :=
    (C2KerrCornerAttachment.collar_open P inner).mem_nhds
      (C2KerrCornerAttachment.cornerPoint P (inner,0) p).property
  have hn : (if inner then C2KerrInnerBifurcation.neighborhood P
      else C2KerrOuterLorentzNeighborhood.neighborhood P) ∈ 𝓝 (angles 0 0,p) := by
    cases inner
    · exact (C2KerrOuterLorentzNeighborhood.neighborhood_open P).mem_nhds
        (C2KerrOuterLorentzNeighborhood.whole_corner_in_neighborhood P p)
    · exact (C2KerrInnerBifurcation.neighborhood_open P).mem_nhds
        (C2KerrInnerBifurcation.whole_corner_in_neighborhood P p)
  have hA (incoming : Bool) : ∀ᶠ x in 𝓝 (angles 0 0,p),0< amplitude P inner incoming x :=
    (amplitude_continuous_corner P inner incoming p).tendsto.eventually
      (Ioi_mem_nhds (amplitude_corner_positive P inner incoming p))
  exact Filter.inter_mem (Filter.inter_mem hc hn) ((hA false).and (hA true))

theorem seed_timelike (inner : Bool) (x : Space) (hx : x∈seedSet P inner) :
    (if inner then C2KerrInnerBifurcation.metric P x (cornerDirection true x) (cornerDirection true x)
      else C2KerrOuterBifurcation.metric P x (cornerDirection false x) (cornerDirection false x))< 0 := by
  have hn := (seedSet_spec P inner x hx).1.2
  cases inner
  · exact C2KerrOuterLorentzNeighborhood.neighborhood_orientation_timelike P x hn
  · exact C2KerrInnerBifurcation.neighborhood_orientation_timelike P x hn

/-- The whole actual Attached carrier is covered by old EF images and the
smaller corner orientation domains. The full attachment topology is retained. -/
theorem orientation_cover (z : C2KerrCornerAttachment.Attached P) :
    (∃ c : Chart,∃ x : Regular (C2KerrPuncturedCollarEmbeddings.regularParameters P),
      C2KerrCornerAttachment.old P (chartInto (C2KerrPuncturedCollarEmbeddings.regularParameters P) c x)=z) ∨
    ∃ t : C2KerrCornerAttachment.Tag,∃ x : C2KerrCornerAttachment.Collar P t.1,
      x.val∈seedSet P t.1 ∧ C2KerrCornerAttachment.fullChart P t x=z := by
  cases z with
  | inl q =>
    obtain ⟨⟨c,x⟩,rfl⟩ := Quotient.exists_rep q
    exact Or.inl ⟨c,x,rfl⟩
  | inr tp =>
    rcases tp with ⟨t,p⟩
    exact Or.inr ⟨t,C2KerrCornerAttachment.cornerPoint P t p,
      corner_mem_seed P t.1 p,C2KerrCornerAttachment.fullChart_corner P t p⟩

/-- Actual root-specific differential acting on the local timelike seed. -/
def cornerPush : (inner incoming : Bool) → (x : Space) →
    Fiber (C2KerrPuncturedCollarEmbeddings.pointMap P inner incoming x)
  | false,incoming,x => C2KerrOuterBifurcation.efTangent P incoming x (cornerDirection false x)
  | true,incoming,x => C2KerrInnerBifurcation.efTangent P incoming x (cornerDirection true x)

/-- Strict compatible cone selection on EVERY root-specific signed EF
patch intersecting the seed domain, including both nonzero root axes.
All integer corner tags and all four sign/kind choices are retained. -/
theorem corner_EF_pairing_negative (inner : Bool) (k : ℤ) (incoming positive : Bool)
    (x : Space) (hx : x∈seedSet P inner)
    (hp : x∈(C2KerrPuncturedCollarEmbeddings.patch P inner incoming positive).source) :
    signedKerr (efSign incoming) P.M P.a
      (C2KerrPuncturedCollarEmbeddings.pointMap P inner incoming x)
      (cornerPush P inner incoming x)
      (efOrientation (C2KerrPuncturedCollarEmbeddings.regularParameters P)
        (C2KerrPuncturedCollarEmbeddings.label inner k incoming positive)
        (C2KerrPuncturedCollarEmbeddings.pointMap P inner incoming x))< 0 := by
  let Q := C2KerrPuncturedCollarEmbeddings.regularParameters P
  let c := C2KerrPuncturedCollarEmbeddings.label inner k incoming positive
  have hy : C2KerrPuncturedCollarEmbeddings.pointMap P inner incoming x∈regularSet Q := by
    have hm := (C2KerrPuncturedCollarEmbeddings.patch P inner incoming positive).map_source hp
    rw [C2KerrPuncturedCollarEmbeddings.patch_apply] at hm
    exact C2KerrPuncturedCollarEmbeddings.target_subset_regular P inner incoming positive hm
  have hbranch := ((C2KerrPuncturedCollarEmbeddings.source_description P inner incoming positive x).mp hp).2
  have ht : signedKerr (efSign incoming) P.M P.a
      (C2KerrPuncturedCollarEmbeddings.pointMap P inner incoming x)
      (cornerPush P inner incoming x) (cornerPush P inner incoming x)< 0 := by
    have hn := seed_timelike P inner x hx
    cases inner
    · change x∈C2KerrOuterEFCharts.source P incoming positive at hp
      change signedKerr (C2KerrOuterBifurcation.esign incoming) P.M P.a
        (C2KerrOuterBifurcation.efPoint P incoming x)
        (C2KerrOuterBifurcation.efTangent P incoming x (cornerDirection false x))
        (C2KerrOuterBifurcation.efTangent P incoming x (cornerDirection false x))<0
      change C2KerrOuterBifurcation.metric P x (cornerDirection false x) (cornerDirection false x)<0 at hn
      rw [C2KerrOuterBifurcation.efPoint_metric_return P incoming x
        (C2KerrOuterEFCharts.source_overlap P incoming positive x hp)]
      exact hn
    · change x∈C2KerrInnerEFCharts.source P incoming positive at hp
      change signedKerr (C2KerrInnerBifurcation.esign incoming) P.M P.a
        (C2KerrInnerBifurcation.efPoint P incoming x)
        (C2KerrInnerBifurcation.efTangent P incoming x (cornerDirection true x))
        (C2KerrInnerBifurcation.efTangent P incoming x (cornerDirection true x))<0
      change C2KerrInnerBifurcation.metric P x (cornerDirection true x) (cornerDirection true x)<0 at hn
      rw [C2KerrInnerBifurcation.efPoint_metric_return P incoming x
        (C2KerrInnerEFCharts.source_overlap P incoming positive x hp)]
      exact hn
  unfold efOrientation
  rw [C2KerrPuncturedCollarEmbeddings.label_kind]
  apply (signed_cone_selection Q (efSign incoming) (orientationSign c)
    (efSign_square incoming) (orientationSign_square c) _ hy _ ht).mpr
  have hA := (seedSet_spec P inner x hx).2
  cases inner
  · exact outer_signed_push_L_positive P k incoming positive x
      (C2KerrOuterEFCharts.source_overlap P incoming positive x hp) hbranch
      (by
        cases incoming
        · exact hA.1
        · exact hA.2)
  · exact inner_signed_push_L_positive P k incoming positive x
      (C2KerrInnerEFCharts.source_overlap P incoming positive x hp) hbranch
      (by
        cases incoming
        · exact hA.1
        · exact hA.2)

/-- These directions are genuine native product-manifold vectors. -/
def nativeCornerDirection (inner : Bool) (x : Space) : TangentSpace ProductModel x :=
  if inner then C2KerrInnerBifurcation.nativeOrientation x
  else C2KerrOuterLorentzNeighborhood.nativeOrientation x

theorem nativeCornerDirection_return (inner : Bool) (x : Space) :
    actualProductTangentEquiv x (nativeCornerDirection inner x)=cornerDirection inner x := by
  cases inner
  · exact C2KerrOuterLorentzNeighborhood.nativeOrientation_return x
  · exact C2KerrInnerBifurcation.nativeOrientation_return x

theorem nativeCornerDirectionSection_continuous (inner : Bool) :
    Continuous (fun x : Space => (⟨x,nativeCornerDirection inner x⟩ : TangentBundle ProductModel Space)) := by
  cases inner
  · exact C2KerrOuterLorentzNeighborhood.nativeOrientationSection_continuous
  · exact C2KerrInnerBifurcation.nativeOrientationSection_continuous

/-- Exact native derivative return used by the metric-descent consumer. -/
theorem native_cornerPush_return (inner incoming : Bool) (x : Space)
    (hp : x∈(if inner then C2KerrInnerBifurcation.efOverlap P incoming
      else C2KerrOuterBifurcation.efOverlap P incoming)) :
    actualProductTangentEquiv (C2KerrPuncturedCollarEmbeddings.pointMap P inner incoming x)
      (mfderiv ProductModel ProductModel
        (C2KerrPuncturedCollarEmbeddings.pointMap P inner incoming) x
        (nativeCornerDirection inner x))=cornerPush P inner incoming x := by
  cases inner
  · change x∈C2KerrOuterBifurcation.efOverlap P incoming at hp
    change actualProductTangentEquiv (C2KerrOuterBifurcation.efPoint P incoming x)
      (mfderiv ProductModel ProductModel (C2KerrOuterBifurcation.efPoint P incoming) x
        (nativeCornerDirection false x))=
      C2KerrOuterBifurcation.efTangent P incoming x (cornerDirection false x)
    rw [C2KerrOuterBifurcation.efPoint_actual_mfderiv P incoming x hp,
      nativeCornerDirection_return]
  · change x∈C2KerrInnerBifurcation.efOverlap P incoming at hp
    change actualProductTangentEquiv (C2KerrInnerBifurcation.efPoint P incoming x)
      (mfderiv ProductModel ProductModel (C2KerrInnerBifurcation.efPoint P incoming) x
        (nativeCornerDirection true x))=
      C2KerrInnerBifurcation.efTangent P incoming x (cornerDirection true x)
    rw [C2KerrInnerBifurcation.efPoint_actual_mfderiv P incoming x hp,
      nativeCornerDirection_return]

/-! A pointwise Lorentz-cone law. The auxiliary scalar coordinates are
returned to the ACTUAL metric by the independently earned null-frame law.
They are not used as a replacement tangent carrier or a smooth global frame. -/
def coordinatePair (y z : Null.Coord) : ℝ :=
  -y 0*z 0+y 1*z 1+y 2*z 2+y 3*z 3
def spatial (y : Null.Coord) : E3 := vec3 (y 1) (y 2) (y 3)

theorem coordinatePair_negative_iff (y z : Null.Coord)
    (hy : coordinatePair y y< 0) (hz : coordinatePair z z< 0) :
    coordinatePair y z< 0 ↔ 0< y 0*z 0 := by
  have hn (u : Null.Coord) (hu : coordinatePair u u< 0) : ‖spatial u‖< |u 0| := by
    have he : ‖spatial u‖^2=(u 1)^2+(u 2)^2+(u 3)^2 := vec3_norm_sq _ _ _
    unfold coordinatePair at hu
    nlinarith [sq_abs (u 0),norm_nonneg (spatial u),abs_nonneg (u 0)]
  have hny := hn y hy
  have hnz := hn z hz
  have hty : 0< |y 0| := lt_of_le_of_lt (norm_nonneg _) hny
  have htz : 0< |z 0| := lt_of_le_of_lt (norm_nonneg _) hnz
  have hprod : ‖spatial y‖*‖spatial z‖< |y 0*z 0| := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hny.le (norm_nonneg _))
      (mul_lt_mul_of_pos_left hnz hty)
  have hnonzero : y 0*z 0≠0 :=
    mul_ne_zero (abs_pos.mp hty) (abs_pos.mp htz)
  have hinner := abs_real_inner_le_norm (spatial y) (spatial z)
  have hb := abs_le.mp hinner
  have he : coordinatePair y z = -(y 0*z 0)+inner ℝ (spatial y) (spatial z) := by
    simp (config := {congrConsts := false}) only [spatial,inner_vec3]
    unfold coordinatePair
    ring
  rw [he]
  constructor
  · intro hp
    by_contra hnp
    have hneg : y 0*z 0< 0 := lt_of_le_of_ne (le_of_not_gt hnp) hnonzero
    rw [abs_of_neg hneg] at hprod
    linarith
  · intro hp
    rw [abs_of_pos hp] at hprod
    linarith

theorem coordinatePair_transitive (u v w : Null.Coord)
    (hu : coordinatePair u u< 0) (hv : coordinatePair v v< 0) (hw : coordinatePair w w< 0)
    (huv : coordinatePair u v< 0) (hvw : coordinatePair v w< 0) :
    coordinatePair u w< 0 := by
  apply (coordinatePair_negative_iff u w hu hw).mpr
  have h1 := (coordinatePair_negative_iff u v hu hv).mp huv
  have h2 := (coordinatePair_negative_iff v w hv hw).mp hvw
  have hp := mul_pos h1 h2
  have he : (u 0*v 0)*(v 0*w 0)=(v 0)^2*(u 0*w 0) := by ring
  rw [he] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

theorem signedKerr_unframe (Q : C2CarterRegularEF.Parameters) (s : ℝ) (hs : s^2=1)
    (x : Space) (hx : x∈regularSet Q) (u v : Fiber x) :
    signedKerr s Q.M Q.a x u v = coordinatePair
      (Null.unframe x.2 (twist Q.a x) (kerrH Q.M Q.a x) (rho Q.a x) s u)
      (Null.unframe x.2 (twist Q.a x) (kerrH Q.M Q.a x) (rho Q.a x) s v) := by
  have hR : 0< rho Q.a x := Real.sqrt_pos.mpr hx
  have h := Null.frame_pairing x.2 (twist Q.a x) (kerrH Q.M Q.a x) (rho Q.a x) s hR hs
    (Null.unframe x.2 (twist Q.a x) (kerrH Q.M Q.a x) (rho Q.a x) s u)
    (Null.unframe x.2 (twist Q.a x) (kerrH Q.M Q.a x) (rho Q.a x) s v)
  rw [Null.frame_right_inverse _ _ _ _ _ hR hs,
    Null.frame_right_inverse _ _ _ _ _ hR hs] at h
  rw [signed_null_return_regular Q s x hx]
  exact h

/-- Pointwise transitivity is the needed constructive adapter from a direct
corner label to ANY equivalent old representative. It uses actual metrics. -/
theorem signed_cone_transitive (Q : C2CarterRegularEF.Parameters) (s : ℝ) (hs : s^2=1)
    (x : Space) (hx : x∈regularSet Q) (u v w : Fiber x)
    (hu : signedKerr s Q.M Q.a x u u< 0)
    (hv : signedKerr s Q.M Q.a x v v< 0)
    (hw : signedKerr s Q.M Q.a x w w< 0)
    (huv : signedKerr s Q.M Q.a x u v< 0)
    (hvw : signedKerr s Q.M Q.a x v w< 0) :
    signedKerr s Q.M Q.a x u w< 0 := by
  simp (config := {congrConsts := false}) only [signedKerr_unframe Q s hs x hx] at hu hv hw huv hvw ⊢
  exact coordinatePair_transitive _ _ _ hu hv hw huv hvw

/-- Native old EF orientation section, with genuine zero angular vector. -/
def nativeEFOrientation (Q : C2CarterRegularEF.Parameters) (c : Chart) (x : Space) :
    TangentSpace ProductModel x :=
  (orientationSign c • angles 1 (-efSign c.1*kerrH Q.M Q.a x/2),0)

theorem nativeEFOrientation_return (Q : C2CarterRegularEF.Parameters) (c : Chart) (x : Space) :
    actualProductTangentEquiv x (nativeEFOrientation Q c x)=efOrientation Q c x := by
  unfold nativeEFOrientation efOrientation Null.orientation
  change (orientationSign c • angles 1 (-efSign c.1*kerrH Q.M Q.a x/2),
    manifoldTangentEquiv x.2 0)=_
  change (orientationSign c • angles 1 (-efSign c.1*kerrH Q.M Q.a x/2),
    manifoldTangentEquiv x.2 0) =
      (orientationSign c • angles 1 (-efSign c.1*kerrH Q.M Q.a x/2),orientationSign c • (0 : Tangent x.2))
  rw [map_zero,smul_zero]

theorem nativeEFOrientationSection_continuous (Q : C2CarterRegularEF.Parameters) (c : Chart) :
    Continuous (fun x : Regular Q =>
      (⟨x.val,nativeEFOrientation Q c x.val⟩ : TangentBundle ProductModel Space)) := by
  have hr : Continuous (fun x : Regular Q => x.val.1 1) :=
    (angleProj 1).continuous.comp (continuous_fst.comp continuous_subtype_val)
  have hS : Continuous (fun x : Regular Q => rhoSq Q.a x.val) :=
    (rhoSq_continuous Q.a).comp continuous_subtype_val
  have hH : Continuous (fun x : Regular Q => kerrH Q.M Q.a x.val) :=
    (continuous_const.mul hr).div hS (fun x => ne_of_gt x.property)
  have hv : Continuous (fun x : Regular Q =>
      angles 1 (-efSign c.1*kerrH Q.M Q.a x.val/2)) := by
    unfold angles
    apply toE2.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact (continuous_const.mul hH).div_const 2
  let rad : Regular Q → TangentBundle 𝓘(ℝ,E2) E2 := fun x =>
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E2)).symm
      (x.val.1,orientationSign c • angles 1 (-efSign c.1*kerrH Q.M Q.a x.val/2))
  let ang : Regular Q → TangentBundle (𝓡 2) Sphere := fun x => ⟨x.val.2,0⟩
  have hrad : Continuous rad :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E2)).symm.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_const.smul hv))
  have hang : Continuous ang := by
    let sphereTangents : Sphere → Type := fun q => TangentSpace (𝓡 2) q
    have hz : Continuous (Bundle.zeroSection E2 sphereTangents) :=
      (Bundle.contMDiff_zeroSection (𝕜:=ℝ) (B:=Sphere) (F:=E2)
        (E:=sphereTangents) (IB:=𝓡 2) (n:=∞)).continuous
    exact hz.comp (continuous_snd.comp continuous_subtype_val)
  have hi : Continuous (equivTangentBundleProd 𝓘(ℝ,E2) E2 (𝓡 2) Sphere).symm :=
    (contMDiff_equivTangentBundleProd_symm (I:=𝓘(ℝ,E2)) (I':=𝓡 2) (n:=∞)).continuous
  exact hi.comp (hrad.prodMk hang)

/-- Linearity is earned through the ACTUAL derivative, not assumed of the
candidate transitionTangent formula. -/
theorem actual_transitionTangent_smul (Q : C2CarterRegularEF.Parameters) (ε : ℝ)
    (x : Space) (hD : Delta Q.M Q.a (x.1 1)≠0) (b : ℝ) (u : Fiber x) :
    transitionTangent ε Q.M Q.a x (b • u)=b • transitionTangent ε Q.M Q.a x u := by
  have h := transition_actual_mfderiv_regular Q ε x hD
    (b • (actualProductTangentEquiv x).symm u)
  simp (config := {congrConsts := false}) only [map_smul,LinearEquiv.apply_symm_apply] at h
  rw [transition_actual_mfderiv_regular Q ε x hD,LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The old cross-copy comparison on actual native manifold derivatives. -/
theorem native_old_overlap_pairing_negative (Q : C2CarterRegularEF.Parameters)
    (b : Region) (c : Chart) (x : Regular Q) (hx : x∈blockDomain Q b) :
    let ε := potential (other b c)-potential c
    let y := transition ε Q.M Q.a x.val
    signedKerr (efSign (other b c).1) Q.M Q.a y
      (actualProductTangentEquiv y (mfderiv ProductModel ProductModel
        (transition ε Q.M Q.a) x.val (nativeEFOrientation Q c x.val)))
      (actualProductTangentEquiv y (nativeEFOrientation Q (other b c) y))< 0 := by
  dsimp only
  rw [transition_actual_mfderiv_regular Q _ x.val (block_delta_ne Q b x hx),
    nativeEFOrientation_return,nativeEFOrientation_return]
  unfold efOrientation
  rw [actual_transitionTangent_smul Q _ x.val (block_delta_ne Q b x hx)]
  exact old_overlap_pairing_negative Q b c x hx

end SixBirdsQGGR.Continuum.C2KerrActualTimeOrientation
end
