import SixBirdsQGGR.Continuum.KerrAttachedMetric

/-! P5148 SOURCE ONLY. ORIGINAL V2.C2.FAMILY: pointwise ACTUAL native
Lorentz frames, with the full bilinear return. No continuous frame is
claimed. No signature/nondegeneracy/Jacobian endpoint is an input field.
Root owns all compiler/import/axiom qualification. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Module
open scoped Classical Manifold ContDiff RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2KerrAttachedLorentzianSignature
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2CarterRegularEF C2CarterRegularEF.Patches C2KerrCornerAttachment
open C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
variable (P : C2KerrCornerAttachment.Parameters)
abbrev Coord := Fin 4 → ℝ
def minkowski (u v : Coord) : ℝ := -u 0*v 0+u 1*v 1+u 2*v 2+u 3*v 3

/-! Explicit two-dimensional square completion. All denominators and
normalization signs are earned from independent scalar inequalities. -/
def schur (A B C : ℝ) : ℝ := C-B^2/A
theorem schur_positive (A B C : ℝ) (hA : 0< A) (hdet : 0< A*C-B^2) : 0< schur A B C := by
  have he : A*schur A B C=A*C-B^2 := by
    unfold schur
    field_simp [ne_of_gt hA] <;> ring
  apply pos_of_mul_pos_right (he.symm ▸ hdet) hA.le

def triangular (A B C : ℝ) (w : E2) : E2 :=
  angles (w 0/Real.sqrt A-(B/A)*(w 1/Real.sqrt (schur A B C)))
    (w 1/Real.sqrt (schur A B C))
def triangularInverse (A B C : ℝ) (w : E2) : E2 :=
  angles (Real.sqrt A*(w 0+(B/A)*w 1)) (Real.sqrt (schur A B C)*w 1)
def triangularEquiv (A B C : ℝ) (hA : 0< A) (hdet : 0< A*C-B^2) : E2 ≃ₗ[ℝ] E2 where
  toFun := triangular A B C
  invFun := triangularInverse A B C
  left_inv w := by
    have ha := ne_of_gt (Real.sqrt_pos.mpr hA)
    have hd := ne_of_gt (Real.sqrt_pos.mpr (schur_positive A B C hA hdet))
    ext i
    rcases (show i=0 ∨ i=1 from by fin_cases i <;> simp) with rfl | rfl <;> simp (config := {congrConsts := false}) only [triangular,triangularInverse,angles,Matrix.cons_val_zero',Matrix.cons_val_succ',Matrix.cons_val_zero,Matrix.cons_val_one]
      <;> field_simp [ne_of_gt hA,ha,hd] <;> ring
  right_inv w := by
    have ha := ne_of_gt (Real.sqrt_pos.mpr hA)
    have hd := ne_of_gt (Real.sqrt_pos.mpr (schur_positive A B C hA hdet))
    ext i
    rcases (show i=0 ∨ i=1 from by fin_cases i <;> simp) with rfl | rfl <;> simp (config := {congrConsts := false}) only [triangular,triangularInverse,angles,Matrix.cons_val_zero',Matrix.cons_val_succ',Matrix.cons_val_zero,Matrix.cons_val_one]
      <;> field_simp [ne_of_gt hA,ha,hd] <;> ring
  map_add' u v := by
    ext i; fin_cases i <;> simp (config := {congrConsts := false}) [triangular,angles] <;> ring
  map_smul' r u := by
    ext i; fin_cases i <;> simp (config := {congrConsts := false}) [triangular,angles,smul_eq_mul] <;> ring

theorem triangular_pairing (A B C : ℝ) (hA : 0< A) (hdet : 0< A*C-B^2) (u v : E2) :
    A*(triangular A B C u) 0*(triangular A B C v) 0+
      B*((triangular A B C u) 0*(triangular A B C v) 1+
        (triangular A B C u) 1*(triangular A B C v) 0)+
      C*(triangular A B C u) 1*(triangular A B C v) 1=u 0*v 0+u 1*v 1 := by
  have hD := schur_positive A B C hA hdet
  have ha := ne_of_gt (Real.sqrt_pos.mpr hA)
  have hd := ne_of_gt (Real.sqrt_pos.mpr hD)
  have hnormalize (q : ℝ) (hq : 0 < q) (a b : ℝ) :
      q*(a/Real.sqrt q)*(b/Real.sqrt q)=a*b := by
    have hqne := ne_of_gt (Real.sqrt_pos.mpr hq)
    calc
      _=(Real.sqrt q*Real.sqrt q)*(a/Real.sqrt q)*(b/Real.sqrt q) := by
        rw [Real.mul_self_sqrt hq.le]
      _=a*b := by field_simp [hqne] <;> ring
  have hcomplete (x y : E2) :
      A*x 0*y 0+B*(x 0*y 1+x 1*y 0)+C*x 1*y 1=
        A*(x 0+(B/A)*x 1)*(y 0+(B/A)*y 1)+schur A B C*x 1*y 1 := by
    unfold schur
    field_simp [ne_of_gt hA] <;> ring
  rw [hcomplete]
  have hfirst (w : E2) : (triangular A B C w) 0+(B/A)*(triangular A B C w) 1=w 0/Real.sqrt A := by
    simp (config := {congrConsts := false}) only [triangular,angles,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  rw [hfirst,hfirst]
  change A*(u 0/Real.sqrt A)*(v 0/Real.sqrt A)+
    schur A B C*(u 1/Real.sqrt (schur A B C))*(v 1/Real.sqrt (schur A B C))=_
  rw [hnormalize A hA,hnormalize (schur A B C) hD]

/-! The angular normalization uses the ACTUAL tangent plane and axial
covector. Its two scalar coordinates are returned to those carriers. -/
def axialCoefficients (p : Sphere) : E2 :=
  angles (axial p ((tangentEuclideanEquiv p).symm (angles 1 0)))
    (axial p ((tangentEuclideanEquiv p).symm (angles 0 1)))
theorem axial_coordinates (p : Sphere) (w : E2) :
    axial p ((tangentEuclideanEquiv p).symm w)=axialCoefficients p 0*w 0+axialCoefficients p 1*w 1 := by
  have hw : w=w 0 • angles 1 0+w 1 • angles 0 1 := by
    ext i; fin_cases i <;> simp (config := {congrConsts := false}) [angles]
  conv_lhs => rw [hw]
  simp (config := {congrConsts := false}) only [map_add,map_smul,smul_eq_mul,axialCoefficients,angles,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring
theorem round_coordinates (p : Sphere) (u v : E2) :
    round p ((tangentEuclideanEquiv p).symm u) ((tangentEuclideanEquiv p).symm v)=u 0*v 0+u 1*v 1 := by
  have h := (tangentEuclideanEquiv p).symm.inner_map_map u v
  change inner ℝ ((tangentEuclideanEquiv p).symm u) ((tangentEuclideanEquiv p).symm v)=_
  rw [h]
  simp (config := {congrConsts := false}) [PiLp.inner_apply,Fin.sum_univ_succ]
  ring
def angularA (sigma beta : ℝ) (p : Sphere) : ℝ := sigma+beta*(axialCoefficients p 0)^2
def angularB (beta : ℝ) (p : Sphere) : ℝ := beta*axialCoefficients p 0*axialCoefficients p 1
def angularC (sigma beta : ℝ) (p : Sphere) : ℝ := sigma+beta*(axialCoefficients p 1)^2
theorem angularA_positive (sigma beta : ℝ) (hSigma : 0 < sigma) (hBeta : 0 ≤ beta) (p : Sphere) : 0 < angularA sigma beta p :=
  add_pos_of_pos_of_nonneg hSigma (mul_nonneg hBeta (sq_nonneg _))
theorem angular_det_positive (sigma beta : ℝ) (hSigma : 0 < sigma) (hBeta : 0 ≤ beta) (p : Sphere) :
    0 < angularA sigma beta p*angularC sigma beta p-(angularB beta p)^2 := by
  have he : angularA sigma beta p*angularC sigma beta p-(angularB beta p)^2=
      sigma^2+sigma*beta*((axialCoefficients p 0)^2+(axialCoefficients p 1)^2) := by
    unfold angularA angularB angularC; ring
  rw [he]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hSigma)
    (mul_nonneg (mul_nonneg hSigma.le hBeta) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
def angularEquiv (sigma beta : ℝ) (hSigma : 0 < sigma) (hBeta : 0 ≤ beta) (p : Sphere) : E2 ≃ₗ[ℝ] Tangent p :=
  (triangularEquiv (angularA sigma beta p) (angularB beta p) (angularC sigma beta p)
    (angularA_positive sigma beta hSigma hBeta p) (angular_det_positive sigma beta hSigma hBeta p)).trans
      (tangentEuclideanEquiv p).symm.toLinearEquiv
theorem angular_pairing (sigma beta : ℝ) (hSigma : 0 < sigma) (hBeta : 0 ≤ beta) (p : Sphere) (u v : E2) :
    sigma*round p (angularEquiv sigma beta hSigma hBeta p u) (angularEquiv sigma beta hSigma hBeta p v)+
      beta*axial p (angularEquiv sigma beta hSigma hBeta p u)*axial p (angularEquiv sigma beta hSigma hBeta p v)=u 0*v 0+u 1*v 1 := by
  change sigma*round p ((tangentEuclideanEquiv p).symm _) ((tangentEuclideanEquiv p).symm _)+
    beta*axial p ((tangentEuclideanEquiv p).symm _)*axial p ((tangentEuclideanEquiv p).symm _)=_
  rw [round_coordinates,axial_coordinates,axial_coordinates]
  have h := triangular_pairing (angularA sigma beta p) (angularB beta p) (angularC sigma beta p)
    (angularA_positive sigma beta hSigma hBeta p) (angular_det_positive sigma beta hSigma hBeta p) u v
  let U := triangular (angularA sigma beta p) (angularB beta p) (angularC sigma beta p) u
  let V := triangular (angularA sigma beta p) (angularB beta p) (angularC sigma beta p) v
  change sigma*(U 0*V 0+U 1*V 1)+
    beta*(axialCoefficients p 0*U 0+axialCoefficients p 1*U 1)*
      (axialCoefficients p 0*V 0+axialCoefficients p 1*V 1)=u 0*v 0+u 1*v 1
  calc
    _=angularA sigma beta p*U 0*V 0+
      angularB beta p*(U 0*V 1+U 1*V 0)+angularC sigma beta p*U 1*V 1 := by
      unfold angularA angularB angularC
      ring
    _=u 0*v 0+u 1*v 1 := h

def radialScale (s c : ℝ) : ℝ := Real.sqrt (2*s*c)
def radial (s c : ℝ) (w : E2) : E2 :=
  angles ((w 0+w 1)/radialScale s c) (s*(w 0-w 1)/radialScale s c)
def radialInverse (s c : ℝ) (w : E2) : E2 :=
  angles (radialScale s c*(w 0+s*w 1)/2) (radialScale s c*(w 0-s*w 1)/2)
theorem radialScale_positive (s c : ℝ) (hsc : 0 < s*c) : 0 < radialScale s c :=
  Real.sqrt_pos.mpr (by nlinarith)
def radialEquiv (s c : ℝ) (hs : s^2=1) (hsc : 0 < s*c) : E2 ≃ₗ[ℝ] E2 where
  toFun := radial s c
  invFun := radialInverse s c
  left_inv w := by
    have hd := ne_of_gt (radialScale_positive s c hsc)
    rcases sq_eq_one_iff.mp hs with h | h <;> subst s <;>
      ext i <;> rcases (show i=0 ∨ i=1 from by fin_cases i <;> simp) with rfl | rfl <;> simp (config := {congrConsts := false}) only [radial,radialInverse,angles,Matrix.cons_val_zero',Matrix.cons_val_succ',Matrix.cons_val_zero,Matrix.cons_val_one]
        <;> field_simp [hd] <;> ring
  right_inv w := by
    have hd := ne_of_gt (radialScale_positive s c hsc)
    rcases sq_eq_one_iff.mp hs with h | h <;> subst s <;>
      ext i <;> rcases (show i=0 ∨ i=1 from by fin_cases i <;> simp) with rfl | rfl <;> simp (config := {congrConsts := false}) only [radial,radialInverse,angles,Matrix.cons_val_zero',Matrix.cons_val_succ',Matrix.cons_val_zero,Matrix.cons_val_one]
        <;> field_simp [hd] <;> ring
  map_add' u v := by
    ext i; fin_cases i <;> simp (config := {congrConsts := false}) [radial,angles] <;> ring
  map_smul' r u := by
    ext i; fin_cases i <;> simp (config := {congrConsts := false}) [radial,angles,smul_eq_mul] <;> ring
theorem radial_pairing (s c : ℝ) (hs : s^2=1) (hsc : 0 < s*c) (u v : E2) :
    -c*((radial s c u) 0*(radial s c v) 1+(radial s c u) 1*(radial s c v) 0)=
      -u 0*v 0+u 1*v 1 := by
  have hd := ne_of_gt (radialScale_positive s c hsc)
  have hp : 0 < 2*s*c := by nlinarith
  have hsq : radialScale s c*radialScale s c=2*s*c := Real.mul_self_sqrt hp.le
  calc
    _=((2*s*c)/(radialScale s c*radialScale s c))*(-u 0*v 0+u 1*v 1) := by
      simp (config := {congrConsts := false}) only [radial,angles,Matrix.cons_val_zero,Matrix.cons_val_one]
      field_simp [hd]
      ring
    _=-u 0*v 0+u 1*v 1 := by rw [hsq,div_self (ne_of_gt hp),one_mul]

def splitCoordinates : Coord ≃ₗ[ℝ] E2 × E2 where
  toFun u := (angles (u 0) (u 1),angles (u 2) (u 3))
  invFun w := ![w.1 0,w.1 1,w.2 0,w.2 1]
  left_inv u := by ext i; fin_cases i <;> rfl
  right_inv w := by
    apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
  map_add' u v := by
    apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
  map_smul' r u := by
    apply Prod.ext <;> ext i <;> fin_cases i <;> rfl

/-! Actual root-dependent coefficients and signs, not a root swap under
outer hypotheses. The inner c0 is negative, and its radial sign is -1. -/
def cornerC (inner : Bool) (p : Sphere) : ℝ :=
  if inner then C2KerrInnerBifurcation.c0 P (C2KerrInnerBifurcation.center P) p
    else C2KerrOuterBifurcation.c0 P (C2KerrOuterBifurcation.outer P) p
def cornerSigma (inner : Bool) (p : Sphere) : ℝ :=
  if inner then C2KerrInnerBifurcation.Sigma P (C2KerrInnerBifurcation.center P) p
    else C2KerrOuterBifurcation.Sigma P (C2KerrOuterBifurcation.outer P) p
def cornerBeta (inner : Bool) (p : Sphere) : ℝ :=
  if inner then P.a^2*(1+C2KerrInnerBifurcation.HH P (C2KerrInnerBifurcation.center P) p)
    else P.a^2*(1+C2KerrOuterBifurcation.HH P (C2KerrOuterBifurcation.outer P) p)
def radialSign (inner : Bool) : ℝ := if inner then -1 else 1
theorem radialSign_square (inner : Bool) : (radialSign inner)^2=1 := by
  cases inner <;> norm_num [radialSign]
theorem corner_signed_c_positive (inner : Bool) (p : Sphere) : 0 < radialSign inner*cornerC P inner p := by
  cases inner
  · simpa (config := {congrConsts := false}) only [radialSign,cornerC,if_false,Bool.false_eq_true,one_mul] using
      C2KerrOuterBifurcation.c0_positive P _ (C2KerrOuterBifurcation.radii_order P) p
  · have h := C2KerrInnerBifurcation.c0_negative P _
      (C2KerrInnerBifurcation.radii_positive P).2 (C2KerrInnerBifurcation.radii_order P) p
    simpa (config := {congrConsts := false}) only [radialSign,cornerC,if_true,neg_one_mul] using neg_pos.mpr h
theorem cornerSigma_positive (inner : Bool) (p : Sphere) : 0 < cornerSigma P inner p := by
  cases inner
  · exact C2KerrOuterBifurcation.Sigma_positive P _ (C2KerrOuterBifurcation.radii_positive P).2 p
  · exact C2KerrInnerBifurcation.Sigma_positive P _ (C2KerrInnerBifurcation.radii_positive P).2 p
theorem cornerBeta_nonnegative (inner : Bool) (p : Sphere) : 0 ≤ cornerBeta P inner p := by
  cases inner
  · have hH : 0 < C2KerrOuterBifurcation.HH P (C2KerrOuterBifurcation.outer P) p :=
      div_pos (mul_pos (mul_pos (by norm_num) P.hM) (C2KerrOuterBifurcation.radii_positive P).2)
        (cornerSigma_positive P false p)
    change 0 ≤ P.a^2*(1+C2KerrOuterBifurcation.HH P _ p)
    positivity
  · have hH : 0 < C2KerrInnerBifurcation.HH P (C2KerrInnerBifurcation.center P) p :=
      div_pos (mul_pos (mul_pos (by norm_num) P.hM) (C2KerrInnerBifurcation.radii_positive P).2)
        (cornerSigma_positive P true p)
    change 0 ≤ P.a^2*(1+C2KerrInnerBifurcation.HH P _ p)
    positivity

abbrev cornerPointNative (p : Sphere) : Space := (angles 0 0,p)
theorem corner_metric_normal (t : Tag) (p : Sphere) (X Y : Fiber (cornerPointNative p)) :
    fiberMetric P (.corner t) (cornerPointNative p) X Y=
      -cornerC P t.1 p*(X.1 0*Y.1 1+X.1 1*Y.1 0)+
        cornerSigma P t.1 p*round p X.2 Y.2+cornerBeta P t.1 p*axial p X.2*axial p Y.2 := by
  cases h : t.1
  · simpa (config := {congrConsts := false}) only [fiberMetric,cornerC,cornerSigma,cornerBeta,h,if_false,Bool.false_eq_true] using
      C2KerrOuterBifurcation.metric_corner P p X Y
  · simpa (config := {congrConsts := false}) only [fiberMetric,cornerC,cornerSigma,cornerBeta,h,if_true] using
      C2KerrInnerBifurcation.metric_corner P p X Y

def cornerFiberFrame (inner : Bool) (p : Sphere) : Coord ≃ₗ[ℝ] Fiber (cornerPointNative p) :=
  splitCoordinates.trans
    ((radialEquiv (radialSign inner) (cornerC P inner p) (radialSign_square inner)
      (corner_signed_c_positive P inner p)).prodCongr
      (angularEquiv (cornerSigma P inner p) (cornerBeta P inner p)
        (cornerSigma_positive P inner p) (cornerBeta_nonnegative P inner p) p))

theorem cornerFiberFrame_pairing (t : Tag) (p : Sphere) (u v : Coord) :
    fiberMetric P (.corner t) (cornerPointNative p) (cornerFiberFrame P t.1 p u) (cornerFiberFrame P t.1 p v)=minkowski u v := by
  rw [corner_metric_normal]
  have hr := radial_pairing (radialSign t.1) (cornerC P t.1 p) (radialSign_square t.1)
    (corner_signed_c_positive P t.1 p) (angles (u 0) (u 1)) (angles (v 0) (v 1))
  have ha := angular_pairing (cornerSigma P t.1 p) (cornerBeta P t.1 p)
    (cornerSigma_positive P t.1 p) (cornerBeta_nonnegative P t.1 p) p
    (angles (u 2) (u 3)) (angles (v 2) (v 3))
  let R := radial (radialSign t.1) (cornerC P t.1 p)
  let A := angularEquiv (cornerSigma P t.1 p) (cornerBeta P t.1 p)
    (cornerSigma_positive P t.1 p) (cornerBeta_nonnegative P t.1 p) p
  change -cornerC P t.1 p*
    (R (angles (u 0) (u 1)) 0*R (angles (v 0) (v 1)) 1+
      R (angles (u 0) (u 1)) 1*R (angles (v 0) (v 1)) 0)+
    cornerSigma P t.1 p*round p (A (angles (u 2) (u 3))) (A (angles (v 2) (v 3)))+
    cornerBeta P t.1 p*axial p (A (angles (u 2) (u 3)))*
      axial p (A (angles (v 2) (v 3)))=minkowski u v
  dsimp only [R,A]
  simp (config := {congrConsts := false}) only [angles,Matrix.cons_val_zero',
    Matrix.cons_val_succ',Matrix.cons_val_zero,Matrix.cons_val_one] at hr ha ⊢
  unfold minkowski
  linear_combination hr+ha

def cornerNativeFrame (inner : Bool) (p : Sphere) : Coord ≃ₗ[ℝ] Native (cornerPointNative p) :=
  (cornerFiberFrame P inner p).trans (actualProductTangentEquiv (cornerPointNative p)).symm
theorem cornerNativeFrame_pairing (t : Tag) (p : Sphere) (u v : Coord) :
    localMetric P (.corner t) (cornerPointNative p) (cornerNativeFrame P t.1 p u) (cornerNativeFrame P t.1 p v)=minkowski u v := by
  simp (config := {congrConsts := false}) only [localMetric,cornerNativeFrame,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact cornerFiberFrame_pairing P t p u v

/-! Old points need only the unchanged signed null frame, whose two
inverses and complete pairing are already accepted on rhoSq>0. -/
abbrev regularParameters := C2KerrPuncturedCollarEmbeddings.regularParameters P
def oldNativeFrame (c : Chart) (x : Regular (regularParameters P)) : Coord ≃ₗ[ℝ] Native x.val :=
  (Null.frameEquiv x.val.2 (twist P.a x.val) (kerrH P.M P.a x.val) (rho P.a x.val)
    (chartSign c) (Real.sqrt_pos.mpr x.property) (chartSign_square c)).trans
      (actualProductTangentEquiv x.val).symm
theorem oldNativeFrame_pairing (c : Chart) (x : Regular (regularParameters P)) (u v : Coord) :
    localMetric P (.ef c) x.val (oldNativeFrame P c x u) (oldNativeFrame P c x v)=minkowski u v := by
  simp (config := {congrConsts := false}) only [localMetric,fiberMetric,oldNativeFrame,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  change signedKerr (chartSign c) (regularParameters P).M (regularParameters P).a x.val _ _=minkowski u v
  rw [signed_null_return_regular (regularParameters P) (chartSign c) x.val x.property]
  exact Null.frame_pairing x.val.2 (twist P.a x.val) (kerrH P.M P.a x.val) (rho P.a x.val)
    (chartSign c) (Real.sqrt_pos.mpr x.property) (chartSign_square c) u v

/-- Actual native parameter differential, already earned as an equivalence
from the two actual analytic directions. No supplied tangent map. -/
def pushFrame (a : Piece) (x : Space) (hx : x∈(parameter P a).source)
    (L : Coord ≃ₗ[ℝ] Native x) : Coord ≃ₗ[ℝ] GlobalNative P (parameter P a x) :=
  L.trans ((parameter_mDifferentiable P a).mfderiv hx).toLinearEquiv
theorem pushFrame_metric_return (a : Piece) (x : Space) (hx : x∈(parameter P a).source)
    (L : Coord ≃ₗ[ℝ] Native x) (u v : Coord) :
    metric P (parameter P a x) (pushFrame P a x hx L u) (pushFrame P a x hx L v)=localMetric P a x (L u) (L v) :=
  parameter_metric_return P a x hx (L u) (L v)

/-- Pointwise actual Lorentzian signature on the ENTIRE attached native
carrier: precisely one negative and three positive diagonal entries,
with the complete bilinear return. No continuous global frame is claimed. -/
theorem exists_global_lorentz_frame (z : Attached P) :
    ∃ F : Coord ≃ₗ[ℝ] TangentSpace ProductModel z,
      ∀ u v : Coord,metric P z (F u) (F v)=minkowski u v := by
  cases z with
  | inl q =>
    obtain ⟨c,x,hq⟩ := chartInto_cover (regularParameters P) q
    have hx : x.val∈(parameter P (.ef c)).source := by
      rw [parameter_source]; exact x.property
    have hp : parameter P (.ef c) x.val=Sum.inl q :=
      (parameter_apply P (.ef c) x).trans (congrArg (old P) hq)
    refine ⟨pushFrame P (.ef c) x.val hx (oldNativeFrame P c x),?_⟩
    intro u v
    rw [←hp,pushFrame_metric_return]
    exact oldNativeFrame_pairing P c x u v
  | inr tp =>
    rcases tp with ⟨t,p⟩
    let x := C2KerrCornerAttachment.cornerPoint P t p
    have hx : x.val∈(parameter P (.corner t)).source := by
      rw [parameter_source]; exact x.property
    have hp : parameter P (.corner t) x.val=Sum.inr (t,p) :=
      (parameter_apply P (.corner t) x).trans (fullChart_corner P t p)
    refine ⟨pushFrame P (.corner t) x.val hx (cornerNativeFrame P t.1 p),?_⟩
    intro u v
    rw [←hp,pushFrame_metric_return]
    exact cornerNativeFrame_pairing P t p u v

/-- A chosen pointwise frame, with no continuity assertion or use in a
global trivialization. The existential construction above earns its value. -/
def globalFrame (z : Attached P) : Coord ≃ₗ[ℝ] TangentSpace ProductModel z :=
  Classical.choose (exists_global_lorentz_frame P z)
theorem globalFrame_pairing (z : Attached P) (u v : Coord) :
    metric P z (globalFrame P z u) (globalFrame P z v)=
      -u 0*v 0+u 1*v 1+u 2*v 2+u 3*v 3 :=
  Classical.choose_spec (exists_global_lorentz_frame P z) u v

end SixBirdsQGGR.Continuum.C2KerrAttachedLorentzianSignature
end
