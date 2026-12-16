import SixBirdsQGGR.Continuum.GlobalSphereVolume
import SixBirdsQGGR.Continuum.KerrTargets


/-! P5018 SOURCE ONLY; root owns all compiler/axiom checks.
An actual full-S² null coframe, not a coordinate-matrix replacement for S².
All parameters below are pointwise real numbers and an actual angular covector.
No signature, nondegeneracy, determinant, or target theorem is a record field.
The only sign premise is s²=1 and the only angular-scale premise is R>0.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Module MeasureTheory
open scoped BigOperators Topology ContDiff Classical Manifold RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2KerrVaidya.Null
open C2GlobalSphere

abbrev Space := ProductSpace
abbrev Coord := Fin 4 → ℝ
@[simp] theorem angles_zero : angles 0 0=0 := by ext i; fin_cases i <;> rfl
theorem inner_angles (a b c d : ℝ) :
    inner ℝ (angles a b) (angles c d)=a*c+b*d := by
  simp (config := {congrConsts := false}) [angles,PiLp.inner_apply,Fin.sum_univ_succ] <;> ring
@[reducible] def domain : Set Space := {x | 0 < x.1 1}
theorem domain_open : IsOpen domain :=
  isOpen_lt continuous_const ((angleProj 1).continuous.comp continuous_fst)
def targetOpen : TopologicalSpace.Opens Space := ⟨domain, domain_open⟩
abbrev Target := targetOpen
theorem target_is_analytic_manifold : IsManifold ProductModel ω Target := inferInstance
theorem target_dimension (x : Target) : finrank ℝ (TangentSpace ProductModel x)=4 := by
  change finrank ℝ (TangentSpace ProductModel (x : Space))=4
  exact actual_product_dimension x

def timeLinear (s : ℝ) : E2 →L[ℝ] ℝ := angleProj 0-s • angleProj 1
def timeFunction (s : ℝ) (x : Space) : ℝ := timeLinear s x.1
theorem timeFunction_smooth (s : ℝ) : ContMDiff ProductModel 𝓘(ℝ,ℝ) ∞ (timeFunction s) :=
  (timeLinear s).contMDiff.comp contMDiff_fst

theorem inverseDerivative_vector_smooth (p : Sphere) (d : E2) :
    ContDiff ℝ ∞ (fun w => inverseDerivative p w d) := by
  have hd := (contDiff_infty_iff_fderiv.mp (ambientInverse_smooth p)).2
  have he : (fun w => inverseDerivative p w d)=
      (fun w => fderiv ℝ (ambientInverse p) w d) := by
    funext w
    rw [(inverse_hasFDerivAt p w).fderiv]
  rw [he]
  exact hd.clm_apply contDiff_const

def L (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ) (u : E2 × Tangent p) : ℝ := u.1 0-b u.2
def N (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ) (H s : ℝ) (u : E2 × Tangent p) : ℝ :=
  s*u.1 1-b u.2-(1-H)/2*L p b u
def pairing (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ) (H R s : ℝ)
    (u v : E2 × Tangent p) : ℝ :=
  L p b u*N p b H s v+N p b H s u*L p b v+R^2*C2GlobalSphere.round p u.2 v.2
theorem pairing_symmetric (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ)
    (H R s : ℝ) (u v : E2 × Tangent p) :
    pairing p b H R s u v=pairing p b H R s v u := by
  rw [pairing,pairing,round_symmetric p u.2 v.2]
  ring

def angularFrame (p : Sphere) (R : ℝ) (y : Coord) : Tangent p :=
  R⁻¹ • (tangentEuclideanEquiv p).symm (angles (y 2) (y 3))
def frame (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ) (H R s : ℝ) (y : Coord) : E2 × Tangent p :=
  let w := angularFrame p R y
  (angles (y 0+y 1+b w)
    (s*((y 1-y 0)/2+b w+(1-H)/2*(y 0+y 1))),w)
def unframe (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ) (H R s : ℝ)
    (u : E2 × Tangent p) : Coord :=
  ![L p b u/2-N p b H s u,L p b u/2+N p b H s u,
    R*(tangentEuclideanEquiv p u.2) 0,R*(tangentEuclideanEquiv p u.2) 1]

theorem angularFrame_add (p : Sphere) (R : ℝ) (y z : Coord) :
    angularFrame p R (y+z)=angularFrame p R y+angularFrame p R z := by
  have h : angles ((y+z) 2) ((y+z) 3)=angles (y 2) (y 3)+angles (z 2) (z 3) := by
    ext i
    fin_cases i <;> rfl
  simp (config := {congrConsts := false}) only [angularFrame,h,map_add,smul_add]
theorem angularFrame_smul (p : Sphere) (R c : ℝ) (y : Coord) :
    angularFrame p R (c • y)=c • angularFrame p R y := by
  have h : angles ((c • y) 2) ((c • y) 3)=c • angles (y 2) (y 3) := by
    ext i
    fin_cases i <;> rfl
  simp (config := {congrConsts := false}) only [angularFrame,h,map_smul,smul_comm R⁻¹ c]

theorem L_frame (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ) (H R s : ℝ) (y : Coord) :
    L p b (frame p b H R s y)=y 0+y 1 := by simp (config := {congrConsts := false}) [L,frame,angles]
theorem N_frame (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ) (H R s : ℝ)
    (hs : s^2=1) (y : Coord) : N p b H s (frame p b H R s y)=(y 1-y 0)/2 := by
  rcases sq_eq_one_iff.mp hs with hsign | hsign
  all_goals
    subst s
    rw [N,L_frame]
    simp (config := {congrConsts := false}) only [frame,angles,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring

theorem angular_frame_pairing (p : Sphere) (R : ℝ) (hR : 0<R) (y z : Coord) :
    R^2*C2GlobalSphere.round p (angularFrame p R y) (angularFrame p R z)=y 2*z 2+y 3*z 3 := by
  have he := (tangentEuclideanEquiv p).symm.inner_map_map
    (angles (y 2) (y 3)) (angles (z 2) (z 3))
  change R^2*inner ℝ (angularFrame p R y) (angularFrame p R z)=_
  simp (config := {congrConsts := false}) only [angularFrame,inner_smul_left,inner_smul_right,
    starRingEnd_apply,star_trivial,he]
  simp (config := {congrConsts := false}) [angles,PiLp.inner_apply,Fin.sum_univ_succ]
  field_simp [ne_of_gt hR]
  <;> ring

theorem frame_pairing (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ)
    (H R s : ℝ) (hR : 0<R) (hs : s^2=1) (y z : Coord) :
    pairing p b H R s (frame p b H R s y) (frame p b H R s z)=
      -y 0*z 0+y 1*z 1+y 2*z 2+y 3*z 3 := by
  simp (config := {congrConsts := false}) only [pairing,L_frame,N_frame p b H R s hs]
  change (y 0+y 1)*((z 1-z 0)/2)+((y 1-y 0)/2)*(z 0+z 1)+
    R^2*C2GlobalSphere.round p (angularFrame p R y) (angularFrame p R z)=_
  rw [angular_frame_pairing p R hR]
  ring

theorem frame_left_inverse (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ)
    (H R s : ℝ) (hR : 0<R) (hs : s^2=1) (y : Coord) :
    unframe p b H R s (frame p b H R s y)=y := by
  ext i
  fin_cases i
  · change L p b (frame p b H R s y)/2-N p b H s (frame p b H R s y)=y 0
    rw [L_frame,N_frame p b H R s hs]
    ring
  · change L p b (frame p b H R s y)/2+N p b H s (frame p b H R s y)=y 1
    rw [L_frame,N_frame p b H R s hs]
    ring
  · change R*((tangentEuclideanEquiv p) (angularFrame p R y)) 0=y 2
    simp (config := {congrConsts := false}) [angularFrame,map_smul,angles,ne_of_gt hR]
  · change R*((tangentEuclideanEquiv p) (angularFrame p R y)) 1=y 3
    simp (config := {congrConsts := false}) [angularFrame,map_smul,angles,ne_of_gt hR]
theorem frame_right_inverse (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ)
    (H R s : ℝ) (hR : 0<R) (hs : s^2=1) (u : E2 × Tangent p) :
    frame p b H R s (unframe p b H R s u)=u := by
  have ha : angularFrame p R (unframe p b H R s u)=u.2 := by
    apply (tangentEuclideanEquiv p).injective
    ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [angularFrame,unframe,angles,map_smul,ne_of_gt hR]
  dsimp only [frame]
  rw [ha]
  apply Prod.ext
  · ext i
    fin_cases i <;>
      simp (config := {congrConsts := false}) [unframe,L,N,angles] <;>
      ring_nf <;> simp (config := {congrConsts := false}) [hs] <;> ring
  · rfl

/-- An earned LINEAR equivalence, in addition to the two explicit inverses.
No smooth dependence of the chosen angular orthonormal basis is asserted. -/
def frameEquiv (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ)
    (H R s : ℝ) (hR : 0<R) (hs : s^2=1) : Coord ≃ₗ[ℝ] E2 × Tangent p where
  toFun := frame p b H R s
  invFun := unframe p b H R s
  left_inv := frame_left_inverse p b H R s hR hs
  right_inv := frame_right_inverse p b H R s hR hs
  map_add' := by
    intro y z
    apply Prod.ext
    · ext i
      fin_cases i <;> simp (config := {congrConsts := false}) [frame,angularFrame_add,map_add,angles] <;> ring
    · exact angularFrame_add p R y z
  map_smul' := by
    intro c y
    apply Prod.ext
    · ext i
      fin_cases i <;> simp (config := {congrConsts := false}) [frame,angularFrame_smul,map_smul,angles,smul_eq_mul] <;> ring
    · exact angularFrame_smul p R c y

def basisVector (i : Fin 4) : Coord := Pi.single i 1
theorem actual_Lorentz_Gram (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ)
    (H R s : ℝ) (hR : 0<R) (hs : s^2=1) :
    (fun i j : Fin 4 => pairing p b H R s (frame p b H R s (basisVector i))
      (frame p b H R s (basisVector j)))=
        Matrix.diagonal (fun i : Fin 4 => if i=0 then -1 else 1) := by
  have hb (i j : Fin 4) : basisVector i j = (if j.val=i.val then (1 : ℝ) else 0) := by
    delta basisVector
    rw [Pi.single_apply]
    simp (config := {congrConsts := false}) only [Fin.ext_iff]
  ext i j
  rw [frame_pairing p b H R s hR hs]
  simp (config := {congrConsts := false}) only [hb,Matrix.diagonal_apply,Fin.ext_iff]
  fin_cases i <;> fin_cases j <;> norm_num
theorem pairing_nondegenerate (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ)
    (H R s : ℝ) (hR : 0<R) (hs : s^2=1) (u : E2 × Tangent p)
    (hu : ∀ v,pairing p b H R s u v=0) : u=0 := by
  have hz : unframe p b H R s u=0 := by
    ext i
    have h := hu (frame p b H R s (basisVector i))
    rw [←frame_right_inverse p b H R s hR hs u,frame_pairing p b H R s hR hs] at h
    fin_cases i <;> simpa (config := {congrConsts := false}) [basisVector,Pi.single_apply] using h
  rw [←frame_right_inverse p b H R s hR hs u,hz]
  exact (frameEquiv p b H R s hR hs).map_zero

/-- Explicit orientation; its formula uses no discontinuous angular frame. -/
def orientation (p : Sphere) (H s : ℝ) : E2 × Tangent p := (angles 1 (-s*H/2),0)
theorem orientation_unit (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ)
    (H R s : ℝ) (hs : s^2=1) :
    pairing p b H R s (orientation p H s) (orientation p H s)= -1 := by
  simp (config := {congrConsts := false}) [pairing,L,N,orientation,angles,C2GlobalSphere.round]
  ring_nf
  simp (config := {congrConsts := false}) [hs] <;> ring
def Future (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ) (H R s : ℝ)
    (u : E2 × Tangent p) : Prop :=
  pairing p b H R s u u≤0 ∧ pairing p b H R s u (orientation p H s)≤0
theorem orientation_future (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ)
    (H R s : ℝ) (hs : s^2=1) : Future p b H R s (orientation p H s) := by
  constructor <;> rw [orientation_unit p b H R s hs] <;> norm_num

/-- Gradient of t=v-s*r, verified against EVERY actual angular tangent. -/
def timeGradient (p : Sphere) (H s : ℝ) : E2 × Tangent p := (angles (-1) (s*H),0)
theorem timeGradient_return (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ)
    (H R s : ℝ) (hs : s^2=1) (u : E2 × Tangent p) :
    pairing p b H R s (timeGradient p H s) u=u.1 0-s*u.1 1 := by
  simp (config := {congrConsts := false}) [pairing,L,N,timeGradient,angles,C2GlobalSphere.round]
  ring_nf
  simp (config := {congrConsts := false}) [hs] <;> ring
theorem timeGradient_norm (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ)
    (H R s : ℝ) (hs : s^2=1) :
    pairing p b H R s (timeGradient p H s) (timeGradient p H s)= -(1+H) := by
  rw [timeGradient_return p b H R s hs]
  simp (config := {congrConsts := false}) [timeGradient,angles]
  ring_nf
  simp (config := {congrConsts := false}) [hs] <;> ring
theorem timeGradient_timelike (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ)
    (H R s : ℝ) (hs : s^2=1) (hH : 0≤H) :
    pairing p b H R s (timeGradient p H s) (timeGradient p H s)<0 := by
  rw [timeGradient_norm p b H R s hs]
  linarith

/- Determinant in the ACTUAL pointwise C2GlobalSphere.round-orthonormal angular basis.
The angular covector's two coefficients are arbitrary; twists do not change
the earned density. Chart-density/measure transport is a separate bridge. -/
def productBasis (p : Sphere) (i : Fin 4) : E2 × Tangent p :=
  (angles (basisVector i 0) (basisVector i 1),
    (tangentEuclideanEquiv p).symm (angles (basisVector i 2) (basisVector i 3)))
def metricMatrix (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ) (H R s : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => pairing p b H R s (productBasis p i) (productBasis p j)
def coefficientArray (H R s B C : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![H-1,s,-H*B,-H*C],
    ![s,0,-s*B,-s*C],
    ![-H*B,-s*B,R^2+(1+H)*B^2,(1+H)*B*C],
    ![-H*C,-s*C,(1+H)*B*C,R^2+(1+H)*C ^ 2]]
theorem metricMatrix_formula (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ) (H R s : ℝ) :
    metricMatrix p b H R s=coefficientArray H R s
      (b ((tangentEuclideanEquiv p).symm (angles 1 0)))
      (b ((tangentEuclideanEquiv p).symm (angles 0 1))) := by
  run_tac Lean.logInfo "METRIC:BEGIN"
  have he (u v : E2) : C2GlobalSphere.round p ((tangentEuclideanEquiv p).symm u)
      ((tangentEuclideanEquiv p).symm v)=inner ℝ u v :=
    (tangentEuclideanEquiv p).symm.inner_map_map u v
  run_tac Lean.logInfo "METRIC:ROUND_DONE"
  have hb (i j : Fin 4) : basisVector i j = (if j.val=i.val then (1 : ℝ) else 0) := by
    delta basisVector
    rw [Pi.single_apply]
    simp (config := {congrConsts := false}) only [Fin.ext_iff]
  run_tac Lean.logInfo "METRIC:BASIS_DONE"
  have hv0 : ((0 : Fin 4) : ℕ)=0 := rfl
  have hv1 : ((1 : Fin 4) : ℕ)=1 := rfl
  have hv2 : ((2 : Fin 4) : ℕ)=2 := rfl
  have hv3 : ((3 : Fin 4) : ℕ)=3 := rfl
  have ha0 (a c : ℝ) : angles a c 0=a := rfl
  have ha1 (a c : ℝ) : angles a c 1=c := rfl
  have hc (i : Fin 4) :
      b ((tangentEuclideanEquiv p).symm (angles (if 2=i.val then 1 else 0) (if 3=i.val then 1 else 0))) =
        (if 2=i.val then b ((tangentEuclideanEquiv p).symm (angles 1 0)) else 0) +
        (if 3=i.val then b ((tangentEuclideanEquiv p).symm (angles 0 1)) else 0) := by
    fin_cases i <;> norm_num [angles_zero]
  ext i j
  run_tac Lean.logInfo "METRIC:EXT_DONE"
  simp (config := {congrConsts := false}) only [metricMatrix,productBasis,pairing,N,L,hb,ha0,ha1,he,inner_angles,angles_zero,map_zero,hv0,hv1,hv2,hv3]
  run_tac Lean.logInfo "METRIC:EXPANDED"
  conv_lhs => simp (config := {congrConsts := false}) only [hc]
  run_tac Lean.logInfo "METRIC:COEFFICIENTS_DONE"
  fin_cases i <;> fin_cases j
  · change _ = H-1
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = s
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = -H*(b ((tangentEuclideanEquiv p).symm (angles 1 0)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = -H*(b ((tangentEuclideanEquiv p).symm (angles 0 1)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = s
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = 0
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = -s*(b ((tangentEuclideanEquiv p).symm (angles 1 0)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = -s*(b ((tangentEuclideanEquiv p).symm (angles 0 1)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = -H*(b ((tangentEuclideanEquiv p).symm (angles 1 0)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = -s*(b ((tangentEuclideanEquiv p).symm (angles 1 0)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = R^2+(1+H)*(b ((tangentEuclideanEquiv p).symm (angles 1 0)))^2
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = (1+H)*(b ((tangentEuclideanEquiv p).symm (angles 1 0)))*(b ((tangentEuclideanEquiv p).symm (angles 0 1)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = -H*(b ((tangentEuclideanEquiv p).symm (angles 0 1)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = -s*(b ((tangentEuclideanEquiv p).symm (angles 0 1)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = (1+H)*(b ((tangentEuclideanEquiv p).symm (angles 1 0)))*(b ((tangentEuclideanEquiv p).symm (angles 0 1)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = R^2+(1+H)*(b ((tangentEuclideanEquiv p).symm (angles 0 1)))^2
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring

theorem coefficientArray_det (H R s B C : ℝ) :
    (coefficientArray H R s B C).det= -s^2*R^4 := by
  simp (config := {congrConsts := false}) [coefficientArray,Matrix.det_succ_row_zero,Matrix.det_fin_three,
    Matrix.det_fin_two,Fin.sum_univ_succ,Fin.succAbove]
  ring
theorem metricMatrix_det (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ)
    (H R s : ℝ) (hs : s^2=1) : (metricMatrix p b H R s).det= -(R^2)^2 := by
  rw [metricMatrix_formula,coefficientArray_det,hs]
  ring
theorem metric_volume_density (p : Sphere) (b : Tangent p →ₗ[ℝ] ℝ)
    (H R s : ℝ) (hs : s^2=1) :
    Real.sqrt |(metricMatrix p b H R s).det|=R^2 := by
  rw [metricMatrix_det p b H R s hs,abs_neg,abs_sq,Real.sqrt_sq_eq_abs,abs_of_nonneg (sq_nonneg R)]

/-- Actual stereographic-coordinate pullback. The angular tangent is the
already proved derivative of the genuine sphere inclusion parametrization. -/
def stereoBasis (p : Sphere) (w : E2) (i : Fin 4) :
    E2 × Tangent ((chart p).symm w) :=
  (angles (basisVector i 0) (basisVector i 1),
    inverseTangentMap p w (angles (basisVector i 2) (basisVector i 3)))
def stereoMetricMatrix (p : Sphere) (w : E2)
    (b : Tangent ((chart p).symm w) →ₗ[ℝ] ℝ) (H R s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => pairing _ b H R s (stereoBasis p w i) (stereoBasis p w j)
def coefficientArrayQ (H Q s B C : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![H-1,s,-H*B,-H*C],
    ![s,0,-s*B,-s*C],
    ![-H*B,-s*B,Q+(1+H)*B^2,(1+H)*B*C],
    ![-H*C,-s*C,(1+H)*B*C,Q+(1+H)*C ^ 2]]
theorem coefficientArrayQ_det (H Q s B C : ℝ) :
    (coefficientArrayQ H Q s B C).det= -s^2*Q^2 := by
  simp (config := {congrConsts := false}) [coefficientArrayQ,Matrix.det_succ_row_zero,Matrix.det_fin_three,
    Matrix.det_fin_two,Fin.sum_univ_succ,Fin.succAbove]
  ring
theorem stereoMetricMatrix_formula (p : Sphere) (w : E2)
    (b : Tangent ((chart p).symm w) →ₗ[ℝ] ℝ) (H R s : ℝ) :
    stereoMetricMatrix p w b H R s=coefficientArrayQ H (R^2*C2GlobalSphereVolume.lambda w) s
      (b (inverseTangentMap p w (angles 1 0)))
      (b (inverseTangentMap p w (angles 0 1))) := by
  run_tac Lean.logInfo "STEREO:BEGIN"
  have he (u v : E2) : C2GlobalSphere.round ((chart p).symm w)
      (inverseTangentMap p w u) (inverseTangentMap p w v)=
      C2GlobalSphereVolume.lambda w*inner ℝ u v := intrinsic_stereographic_return p w u v
  run_tac Lean.logInfo "STEREO:ROUND_DONE"
  have hb (i j : Fin 4) : basisVector i j = (if j.val=i.val then (1 : ℝ) else 0) := by
    delta basisVector
    rw [Pi.single_apply]
    simp (config := {congrConsts := false}) only [Fin.ext_iff]
  run_tac Lean.logInfo "STEREO:BASIS_DONE"
  have hv0 : ((0 : Fin 4) : ℕ)=0 := rfl
  have hv1 : ((1 : Fin 4) : ℕ)=1 := rfl
  have hv2 : ((2 : Fin 4) : ℕ)=2 := rfl
  have hv3 : ((3 : Fin 4) : ℕ)=3 := rfl
  have ha0 (a c : ℝ) : angles a c 0=a := rfl
  have ha1 (a c : ℝ) : angles a c 1=c := rfl
  have hc (i : Fin 4) :
      b (inverseTangentMap p w (angles (if 2=i.val then 1 else 0) (if 3=i.val then 1 else 0))) =
        (if 2=i.val then b (inverseTangentMap p w (angles 1 0)) else 0) +
        (if 3=i.val then b (inverseTangentMap p w (angles 0 1)) else 0) := by
    fin_cases i <;> norm_num [angles_zero]
  ext i j
  run_tac Lean.logInfo "STEREO:EXT_DONE"
  simp (config := {congrConsts := false}) only [stereoMetricMatrix,stereoBasis,pairing,N,L,hb,ha0,ha1,he,inner_angles,angles_zero,map_zero,hv0,hv1,hv2,hv3]
  run_tac Lean.logInfo "STEREO:EXPANDED"
  conv_lhs => simp (config := {congrConsts := false}) only [hc]
  run_tac Lean.logInfo "STEREO:COEFFICIENTS_DONE"
  fin_cases i <;> fin_cases j
  · change _ = H-1
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = s
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = -H*(b (inverseTangentMap p w (angles 1 0)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = -H*(b (inverseTangentMap p w (angles 0 1)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = s
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = 0
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = -s*(b (inverseTangentMap p w (angles 1 0)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = -s*(b (inverseTangentMap p w (angles 0 1)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = -H*(b (inverseTangentMap p w (angles 1 0)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = -s*(b (inverseTangentMap p w (angles 1 0)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = R^2*C2GlobalSphereVolume.lambda w+(1+H)*(b (inverseTangentMap p w (angles 1 0)))^2
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = (1+H)*(b (inverseTangentMap p w (angles 1 0)))*(b (inverseTangentMap p w (angles 0 1)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = -H*(b (inverseTangentMap p w (angles 0 1)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = -s*(b (inverseTangentMap p w (angles 0 1)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = (1+H)*(b (inverseTangentMap p w (angles 1 0)))*(b (inverseTangentMap p w (angles 0 1)))
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring
  · change _ = R^2*C2GlobalSphereVolume.lambda w+(1+H)*(b (inverseTangentMap p w (angles 0 1)))^2
    norm_num only [hv0,hv1,hv2,hv3,ite_true,ite_false] <;> ring

theorem stereoMetricMatrix_det (p : Sphere) (w : E2)
    (b : Tangent ((chart p).symm w) →ₗ[ℝ] ℝ) (H R s : ℝ) (hs : s^2=1) :
    (stereoMetricMatrix p w b H R s).det= -(R^2*C2GlobalSphereVolume.lambda w)^2 := by
  rw [stereoMetricMatrix_formula,coefficientArrayQ_det,hs]
  ring
theorem stereo_metric_volume_density (p : Sphere) (w : E2)
    (b : Tangent ((chart p).symm w) →ₗ[ℝ] ℝ) (H R s : ℝ) (hs : s^2=1) :
    Real.sqrt |(stereoMetricMatrix p w b H R s).det|=R^2*C2GlobalSphereVolume.lambda w := by
  rw [stereoMetricMatrix_det p w b H R s hs,abs_neg,abs_sq,Real.sqrt_sq_eq_abs,
    abs_of_nonneg (mul_nonneg (sq_nonneg R) (C2GlobalSphereVolume.lambda_pos w).le)]

end SixBirdsQGGR.Continuum.C2KerrVaidya.Null

end


/-! P5018 SOURCE ONLY; no compiler/axiom acceptance.
Actual full-sphere Kerr (r>0, arbitrary fixed a, M>0) and outgoing
mass-varying spherical target (r>0, u∈ℝ, actual entire S²).
The local return to existing KerrTargets uses its ACTUAL Euler derivative.
The outgoing model is an explicit candidate, not an identification with the
original proposal's unspecified evaporating spacetime. No Ricci, Einstein,
Hawking, maximal-extension, event-horizon, patch-cover or C2 theorem is claimed.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Module MeasureTheory
open scoped BigOperators Topology ContDiff Classical Manifold RealInnerProductSpace ENNReal
namespace SixBirdsQGGR.Continuum.C2KerrVaidya
open C2GlobalSphere

abbrev Space := C2KerrVaidya.Null.Space
abbrev Target := C2KerrVaidya.Null.Target
abbrev domain := C2KerrVaidya.Null.domain

/-- Smooth global axial covector: σ=ω₀ dω₁−ω₁ dω₀.
It vanishes at both poles and has no angular-coordinate singularities. -/
def axial (p : Sphere) : Tangent p →ₗ[ℝ] ℝ where
  toFun := fun w => (p:E3) 0*(w:E3) 1-(p:E3) 1*(w:E3) 0
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp (config := {congrConsts := false}) [smul_eq_mul]; ring
theorem axial_Euler_return (x u : E2) :
    axial (eulerMap x) (eulerTangentMap x u)=(Real.sin (x 0))^2*u 1 := by
  change (eulerAmbient x) 0*(eulerDerivative x u) 1-
    (eulerAmbient x) 1*(eulerDerivative x u) 0=_
  rw [eulerDerivative_apply]
  simp (config := {congrConsts := false}) only [eulerAmbient,vec3,Matrix.cons_val_zero,Matrix.cons_val_one]
  linear_combination (Real.sin (x 0))^2*u 1*(Real.sin_sq_add_cos_sq (x 1))

def rhoSq (a : ℝ) (x : Space) : ℝ := (x.1 1)^2+a^2*((x.2:E3) 2)^2
def rho (a : ℝ) (x : Space) : ℝ := Real.sqrt (rhoSq a x)
def kerrH (M a : ℝ) (x : Space) : ℝ := 2*M*x.1 1/rhoSq a x
def twist (a : ℝ) (x : Space) : Tangent x.2 →ₗ[ℝ] ℝ := a • axial x.2
theorem rhoSq_positive (a : ℝ) (x : Space) (hx : x∈domain) : 0<rhoSq a x := by
  have hr := sq_pos_of_pos (show (0 : ℝ)<x.1 1 from hx)
  have ha := mul_nonneg (sq_nonneg a) (sq_nonneg ((x.2:E3) 2))
  dsimp [rhoSq]
  linarith
theorem rho_positive (a : ℝ) (x : Space) (hx : x∈domain) : 0<rho a x :=
  Real.sqrt_pos.mpr (rhoSq_positive a x hx)
theorem rho_square (a : ℝ) (x : Space) (hx : x∈domain) : (rho a x)^2=rhoSq a x :=
  Real.sq_sqrt (rhoSq_positive a x hx).le
theorem kerrH_positive (M a : ℝ) (hM : 0<M) (x : Space) (hx : x∈domain) :
    0<kerrH M a x := div_pos (mul_pos (by linarith) hx) (rhoSq_positive a x hx)

/-- Independent expanded global ingoing Kerr metric in the (-+++) convention.
σ is the ACTUAL axial covector, h the ACTUAL C2GlobalSphere.round sphere metric. -/
def kerr (M a : ℝ) (x : Space) (u v : C2GlobalSphere.Fiber x) : ℝ :=
  -(1-kerrH M a x)*u.1 0*v.1 0+(u.1 0*v.1 1+u.1 1*v.1 0)-
    a*(axial x.2 u.2*v.1 1+u.1 1*axial x.2 v.2)-
    a*kerrH M a x*(axial x.2 u.2*v.1 0+u.1 0*axial x.2 v.2)+
    rhoSq a x*C2GlobalSphere.round x.2 u.2 v.2+
    a^2*(1+kerrH M a x)*axial x.2 u.2*axial x.2 v.2
theorem kerr_null_return (M a : ℝ) (x : Space) (hx : x∈domain) (u v : C2GlobalSphere.Fiber x) :
    kerr M a x u v=C2KerrVaidya.Null.pairing x.2 (twist a x) (kerrH M a x) (rho a x) 1 u v := by
  unfold kerr C2KerrVaidya.Null.pairing C2KerrVaidya.Null.N C2KerrVaidya.Null.L
  rw [rho_square a x hx]
  simp (config := {congrConsts := false}) only [twist,LinearMap.smul_apply,smul_eq_mul]
  ring
def kerrFrame (M a : ℝ) (x : Space) : C2KerrVaidya.Null.Coord → C2GlobalSphere.Fiber x :=
  C2KerrVaidya.Null.frame x.2 (twist a x) (kerrH M a x) (rho a x) 1
theorem kerr_frame_pairing (M a : ℝ) (x : Space) (hx : x∈domain) (y z : C2KerrVaidya.Null.Coord) :
    kerr M a x (kerrFrame M a x y) (kerrFrame M a x z)=
      -y 0*z 0+y 1*z 1+y 2*z 2+y 3*z 3 := by
  rw [kerr_null_return M a x hx]
  exact C2KerrVaidya.Null.frame_pairing _ _ _ _ _ (rho_positive a x hx) (by norm_num) y z
theorem kerr_nondegenerate (M a : ℝ) (x : Space) (hx : x∈domain) (u : C2GlobalSphere.Fiber x)
    (hu : ∀ v,kerr M a x u v=0) : u=0 := by
  apply C2KerrVaidya.Null.pairing_nondegenerate x.2 (twist a x) (kerrH M a x) (rho a x) 1 (rho_positive a x hx) (by norm_num) u
  intro v
  rw [←kerr_null_return M a x hx]
  exact hu v
def kerrOrientation (M a : ℝ) (x : Space) : C2GlobalSphere.Fiber x := C2KerrVaidya.Null.orientation x.2 (kerrH M a x) 1
theorem kerr_orientation_unit (M a : ℝ) (x : Space) (hx : x∈domain) :
    kerr M a x (kerrOrientation M a x) (kerrOrientation M a x)= -1 := by
  rw [kerr_null_return M a x hx]
  exact C2KerrVaidya.Null.orientation_unit _ _ _ _ _ (by norm_num)
theorem kerr_temporal_covector (M a : ℝ) (x : Space) (hx : x∈domain) (u : C2GlobalSphere.Fiber x) :
    kerr M a x (C2KerrVaidya.Null.timeGradient x.2 (kerrH M a x) 1) u=u.1 0-u.1 1 := by
  rw [kerr_null_return M a x hx]
  simpa (config := {congrConsts := false}) using C2KerrVaidya.Null.timeGradient_return x.2 (twist a x) (kerrH M a x) (rho a x) 1 (by norm_num) u
theorem kerr_temporal_norm (M a : ℝ) (x : Space) (hx : x∈domain) :
    kerr M a x (C2KerrVaidya.Null.timeGradient x.2 (kerrH M a x) 1)
      (C2KerrVaidya.Null.timeGradient x.2 (kerrH M a x) 1)= -(1+kerrH M a x) := by
  rw [kerr_null_return M a x hx]
  exact C2KerrVaidya.Null.timeGradient_norm _ _ _ _ _ (by norm_num)
theorem kerr_temporal_timelike (M a : ℝ) (hM : 0<M) (x : Space) (hx : x∈domain) :
    kerr M a x (C2KerrVaidya.Null.timeGradient x.2 (kerrH M a x) 1)
      (C2KerrVaidya.Null.timeGradient x.2 (kerrH M a x) 1)<0 := by
  rw [kerr_temporal_norm M a x hx]
  linarith [kerrH_positive M a hM x hx]
theorem kerr_volume_density (M a : ℝ) (x : Space) (hx : x∈domain) :
    Real.sqrt |(C2KerrVaidya.Null.metricMatrix x.2 (twist a x) (kerrH M a x) (rho a x) 1).det|=rhoSq a x := by
  rw [C2KerrVaidya.Null.metric_volume_density _ _ _ _ _ (by norm_num),rho_square a x hx]

def EulerPoint (x : C2KerrTarget.Coord) : Space :=
  (angles (x 0) (x 1),eulerMap (angles (x 2) (x 3)))
def EulerTangent (x u : C2KerrTarget.Coord) : C2GlobalSphere.Fiber (EulerPoint x) :=
  (angles (u 0) (u 1),eulerTangentMap (angles (x 2) (x 3)) (angles (u 2) (u 3)))
theorem kerr_Euler_rho_return (a : ℝ) (x : C2KerrTarget.Coord) :
    rhoSq a (EulerPoint x)=C2KerrTarget.sigma a x := rfl
/-- Full bilinear return to the ALREADY PAID coordinate Kerr target. The
angular map is the existing actual inclusion derivative of the Euler map. -/
theorem kerr_Euler_metric_return (M a : ℝ) (x : C2KerrTarget.Coord)
    (hx : x∈C2KerrTarget.regularSet) (u v : C2KerrTarget.Coord) :
    kerr M a (EulerPoint x) (EulerTangent x u) (EulerTangent x v)=C2KerrTarget.pairing M a x u v := by
  have hS := ne_of_gt (C2KerrTarget.sigma_positive a x hx)
  have hH : kerrH M a (EulerPoint x)=2*M*x 1/C2KerrTarget.sigma a x := rfl
  have hSigma : rhoSq a (EulerPoint x)=C2KerrTarget.sigma a x := kerr_Euler_rho_return a x
  delta EulerPoint at hH hSigma
  delta C2GlobalSphere.angles at hH hSigma
  have hD : C2KerrTarget.delta M a x=C2KerrTarget.sigma a x+
      a^2*(Real.sin (x 2))^2-2*M*x 1 := by
    unfold C2KerrTarget.delta C2KerrTarget.sigma
    linear_combination -(a^2)*(Real.sin_sq_add_cos_sq (x 2))
  simp (config := {congrConsts := false}) only [kerr,hH,kerr_Euler_rho_return,EulerTangent,EulerPoint,
    axial_Euler_return,intrinsic_Euler_return,angles,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  try simp (config := {congrConsts := false}) only [hH,hSigma]
  simp (config := {congrConsts := false}) only [C2KerrTarget.pairing,C2KerrTarget.alpha,C2KerrTarget.zeta,hD,
    C2KerrTarget.radial_identity]
  field_simp [hS]
  <;> ring

/- OUTGOING MASS-VARYING SPHERICAL MODEL. Its areal radius and radial
gradient are constructed before the named mass is read out. -/
def sphericalH (m : ℝ → ℝ) (x : Space) : ℝ := 2*m (x.1 0)/x.1 1
def outgoing (m : ℝ → ℝ) (x : Space) (u v : C2GlobalSphere.Fiber x) : ℝ :=
  -(1-sphericalH m x)*u.1 0*v.1 0-(u.1 0*v.1 1+u.1 1*v.1 0)+
    (x.1 1)^2*C2GlobalSphere.round x.2 u.2 v.2
theorem outgoing_null_return (m : ℝ → ℝ) (x : Space) (u v : C2GlobalSphere.Fiber x) :
    outgoing m x u v=C2KerrVaidya.Null.pairing x.2 0 (sphericalH m x) (x.1 1) (-1) u v := by
  simp (config := {congrConsts := false}) [outgoing,C2KerrVaidya.Null.pairing,C2KerrVaidya.Null.L,C2KerrVaidya.Null.N]
  ring
theorem outgoing_nondegenerate (m : ℝ → ℝ) (x : Space) (hx : x∈domain)
    (u : C2GlobalSphere.Fiber x) (hu : ∀ v,outgoing m x u v=0) : u=0 := by
  apply C2KerrVaidya.Null.pairing_nondegenerate x.2 0 (sphericalH m x) (x.1 1) (-1) hx (by norm_num) u
  intro v
  rw [←outgoing_null_return]
  exact hu v
theorem outgoing_frame_pairing (m : ℝ → ℝ) (x : Space) (hx : x∈domain) (y z : C2KerrVaidya.Null.Coord) :
    outgoing m x (C2KerrVaidya.Null.frame x.2 0 (sphericalH m x) (x.1 1) (-1) y)
      (C2KerrVaidya.Null.frame x.2 0 (sphericalH m x) (x.1 1) (-1) z)=
        -y 0*z 0+y 1*z 1+y 2*z 2+y 3*z 3 := by
  rw [outgoing_null_return]
  exact C2KerrVaidya.Null.frame_pairing _ _ _ _ _ hx (by norm_num) y z
def outgoingOrientation (m : ℝ → ℝ) (x : Space) : C2GlobalSphere.Fiber x := C2KerrVaidya.Null.orientation x.2 (sphericalH m x) (-1)
theorem outgoing_orientation_unit (m : ℝ → ℝ) (x : Space) :
    outgoing m x (outgoingOrientation m x) (outgoingOrientation m x)= -1 := by
  rw [outgoing_null_return]
  exact C2KerrVaidya.Null.orientation_unit _ _ _ _ _ (by norm_num)
theorem outgoing_temporal_covector (m : ℝ → ℝ) (x : Space) (u : C2GlobalSphere.Fiber x) :
    outgoing m x (C2KerrVaidya.Null.timeGradient x.2 (sphericalH m x) (-1)) u=u.1 0+u.1 1 := by
  rw [outgoing_null_return]
  simpa (config := {congrConsts := false}) using C2KerrVaidya.Null.timeGradient_return x.2 0 (sphericalH m x) (x.1 1) (-1) (by norm_num) u
theorem outgoing_temporal_norm (m : ℝ → ℝ) (x : Space) :
    outgoing m x (C2KerrVaidya.Null.timeGradient x.2 (sphericalH m x) (-1))
      (C2KerrVaidya.Null.timeGradient x.2 (sphericalH m x) (-1))= -(1+sphericalH m x) := by
  rw [outgoing_null_return]
  exact C2KerrVaidya.Null.timeGradient_norm _ _ _ _ _ (by norm_num)
theorem outgoing_temporal_timelike (m : ℝ → ℝ) (x : Space) (hx : x∈domain) (hm : 0 ≤ m (x.1 0)) :
    outgoing m x (C2KerrVaidya.Null.timeGradient x.2 (sphericalH m x) (-1))
      (C2KerrVaidya.Null.timeGradient x.2 (sphericalH m x) (-1))<0 := by
  rw [outgoing_temporal_norm]
  have hH : 0≤sphericalH m x := div_nonneg (mul_nonneg (by norm_num) hm) hx.le
  linarith
theorem outgoing_volume_density (m : ℝ → ℝ) (x : Space) :
    Real.sqrt |(C2KerrVaidya.Null.metricMatrix x.2 0 (sphericalH m x) (x.1 1) (-1)).det|=(x.1 1)^2 :=
  C2KerrVaidya.Null.metric_volume_density _ _ _ _ _ (by norm_num)

def radialGradient (m : ℝ → ℝ) (x : Space) : C2GlobalSphere.Fiber x :=
  (angles (-1) (1-sphericalH m x),0)
theorem radialGradient_return (m : ℝ → ℝ) (x : Space) (u : C2GlobalSphere.Fiber x) :
    outgoing m x (radialGradient m x) u=u.1 1 := by
  simp (config := {congrConsts := false}) [outgoing,radialGradient,angles,C2GlobalSphere.round] <;> ring
theorem radialGradient_norm (m : ℝ → ℝ) (x : Space) :
    outgoing m x (radialGradient m x) (radialGradient m x)=1-sphericalH m x := by
  rw [radialGradient_return]
  rfl
theorem outgoing_angular_metric (m : ℝ → ℝ) (x : Space) (u v : Tangent x.2) :
    outgoing m x (0,u) (0,v)=(x.1 1)^2*C2GlobalSphere.round x.2 u v := by
  simp (config := {congrConsts := false}) [outgoing]
def sphereArea (r : ℝ) : ℝ := r^2*(C2GlobalSphereVolume.surface univ).toReal
theorem sphereArea_return (r : ℝ) : sphereArea r=4*Real.pi*r^2 := by
  rw [sphereArea,C2GlobalSphereVolume.surface_total_area,ENNReal.toReal_ofReal (by positivity)]
  ring
def misnerSharpMass (m : ℝ → ℝ) (x : Space) : ℝ :=
  x.1 1/2*(1-outgoing m x (radialGradient m x) (radialGradient m x))
theorem misnerSharpMass_return (m : ℝ → ℝ) (x : Space) (hx : x∈domain) :
    misnerSharpMass m x=m (x.1 0) := by
  rw [misnerSharpMass,radialGradient_norm]
  unfold sphericalH
  field_simp [ne_of_gt (show (0 : ℝ)<x.1 1 from hx)]
  <;> ring

/-- Positive smooth strictly decreasing profile on ALL retarded times.
It approaches zero only as u→+∞; no finite terminal point is inserted. -/
def expMass (m0 ε u : ℝ) : ℝ := m0*Real.exp (-ε*u)
theorem expMass_positive (m0 ε : ℝ) (hm : 0 < m0) (u : ℝ) : 0<expMass m0 ε u :=
  mul_pos hm (Real.exp_pos _)
theorem expMass_smooth (m0 ε : ℝ) : ContDiff ℝ ∞ (expMass m0 ε) := by
  unfold expMass
  fun_prop
theorem expMass_derivative (m0 ε u : ℝ) :
    HasDerivAt (expMass m0 ε) (-ε*expMass m0 ε u) u := by
  convert (((hasDerivAt_id u).const_mul (-ε)).exp.const_mul m0) using 1 <;>
    simp (config := {congrConsts := false}) [expMass] <;> ring
theorem expMass_derivative_negative (m0 ε : ℝ) (hm : 0 < m0) (hε : 0<ε) (u : ℝ) :
    -ε*expMass m0 ε u<0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε) (expMass_positive m0 ε hm u)
theorem expMass_strictAnti (m0 ε : ℝ) (hm : 0 < m0) (hε : 0<ε) : StrictAnti (expMass m0 ε) := by
  intro u v huv
  apply mul_lt_mul_of_pos_left _ hm
  apply Real.exp_lt_exp.mpr
  exact mul_lt_mul_of_neg_left huv (neg_lt_zero.mpr hε)
def cut (u r : ℝ) (p : Sphere) : Space := (angles u r,p)
theorem mass_loss_on_actual_spheres (m0 ε : ℝ) (hm : 0 < m0) (hε : 0<ε)
    (u v r : ℝ) (hr : 0<r) (huv : u<v) (p q : Sphere) :
    misnerSharpMass (expMass m0 ε) (cut v r q)<
      misnerSharpMass (expMass m0 ε) (cut u r p) := by
  rw [misnerSharpMass_return _ _ (by exact hr),misnerSharpMass_return _ _ (by exact hr)]
  exact expMass_strictAnti m0 ε hm hε huv

/-- A bounded stationarity obstruction with visible hypotheses: any tangent
that preserves BOTH the recovered mass and the sphere area to first order
is non-timelike. Their displayed differential coefficients are independently
derived from mass=m(u) and area=4πr². The remaining Killing/isometry invariance
bridge is NOT assumed to be a theorem of this module. -/
theorem no_timelike_readout_preserver (m0 ε : ℝ) (hm : 0 < m0) (hε : 0<ε)
    (x : Space) (hx : x∈domain) (u : C2GlobalSphere.Fiber x)
    (hMass : (-ε*expMass m0 ε (x.1 0))*u.1 0=0)
    (hArea : (8*Real.pi*x.1 1)*u.1 1=0) :
    0≤outgoing (expMass m0 ε) x u u := by
  have hu0 : u.1 0=0 := (mul_eq_zero.mp hMass).resolve_left
    (ne_of_lt (expMass_derivative_negative m0 ε hm hε (x.1 0)))
  have hA : 0<8*Real.pi*x.1 1 := mul_pos (mul_pos (by norm_num) Real.pi_pos) hx
  have hu1 : u.1 1=0 := (mul_eq_zero.mp hArea).resolve_left (ne_of_gt hA)
  simp (config := {congrConsts := false}) only [outgoing,hu0,hu1,mul_zero,zero_mul,zero_add,sub_zero]
  rw [round_positive]
  positivity

/- Explicit native product measures on the actual whole sphere. The density
laws above earn their pointwise metric-volume factors; the weighted actual
stereographic transports are constructed below using the accepted surface law. -/
def kerrWeight (a : ℝ) (x : Space) : ℝ≥0∞ :=
  if x∈domain then ENNReal.ofReal (rhoSq a x) else 0
def outgoingWeight (x : Space) : ℝ≥0∞ :=
  if x∈domain then ENNReal.ofReal ((x.1 1)^2) else 0
def kerrMeasure (a : ℝ) : Measure Space :=
  ((volume : Measure E2).prod C2GlobalSphereVolume.surface).withDensity (kerrWeight a)
def outgoingMeasure : Measure Space :=
  ((volume : Measure E2).prod C2GlobalSphereVolume.surface).withDensity outgoingWeight
theorem rhoSq_continuous (a : ℝ) : Continuous (rhoSq a) := by
  have hr : Continuous (fun x : Space => x.1 1) :=
    (angleProj 1).continuous.comp continuous_fst
  have hp : Continuous (fun x : Space => (x.2:E3) 2) :=
    (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) 2).continuous.comp
      (continuous_subtype_val.comp continuous_snd)
  exact (hr.pow 2).add (continuous_const.mul (hp.pow 2))
theorem kerrWeight_measurable (a : ℝ) : Measurable (kerrWeight a) := by
  have hc : Continuous (fun x : Space => ENNReal.ofReal (rhoSq a x)) :=
    ENNReal.continuous_ofReal.comp (rhoSq_continuous a)
  unfold kerrWeight
  exact Measurable.piecewise C2KerrVaidya.Null.domain_open.measurableSet hc.measurable measurable_const

theorem outgoingWeight_measurable : Measurable outgoingWeight := by
  have hr : Continuous (fun x : Space => x.1 1) :=
    (angleProj 1).continuous.comp continuous_fst
  have hc : Continuous (fun x : Space => ENNReal.ofReal ((x.1 1)^2)) :=
    ENNReal.continuous_ofReal.comp (hr.pow 2)
  unfold outgoingWeight
  exact Measurable.piecewise C2KerrVaidya.Null.domain_open.measurableSet hc.measurable measurable_const

/-- Generic weighted ACTUAL stereo transport, reusing the accepted unweighted
surface Jacobian theorem. No comparison predicate or transport law is assumed. -/
def nativeMeasure (f : Space → ℝ≥0∞) : Measure Space :=
  ((volume : Measure E2).prod C2GlobalSphereVolume.surface).withDensity f
def coordinateMeasure (p : Sphere) (f : Space → ℝ≥0∞) : Measure StereoCoordinates :=
  ((volume : Measure E2).prod (volume : Measure E2)).withDensity
    (fun z => f (C2GlobalSphereVolume.spacetimeStereo p z)*C2GlobalSphereVolume.lambdaE z.2)
theorem weightedStereo_measurePreserving (p : Sphere) (f : Space → ℝ≥0∞) (hf : Measurable f) :
    MeasurePreserving (C2GlobalSphereVolume.spacetimeStereo p) (coordinateMeasure p f) (nativeMeasure f) := by
  let F := C2GlobalSphereVolume.spacetimeStereo p
  have hF : Measurable F := measurable_id.prodMap (C2GlobalSphereVolume.stereo_continuous p).measurable
  have hbase : Measure.map F ((volume : Measure E2).prod C2GlobalSphereVolume.angularCoordinateMeasure)=
      (volume : Measure E2).prod C2GlobalSphereVolume.surface := by
    change Measure.map (Prod.map id (C2GlobalSphereVolume.stereo p))
      ((volume : Measure E2).prod C2GlobalSphereVolume.angularCoordinateMeasure)=_
    rw [←Measure.map_prod_map _ _ measurable_id (C2GlobalSphereVolume.stereo_continuous p).measurable,
      Measure.map_id,(C2GlobalSphereVolume.surface_stereo_measurePreserving p).map_eq]
  have hw := C2GlobalSphereVolume.map_weight hF hbase hf
  have hsource : coordinateMeasure p f=
      ((volume : Measure E2).prod C2GlobalSphereVolume.angularCoordinateMeasure).withDensity (f∘F) := by
    change ((volume : Measure E2).prod (volume : Measure E2)).withDensity
      (fun z => f (F z)*C2GlobalSphereVolume.lambdaE z.2)=
      ((volume : Measure E2).prod ((volume : Measure E2).withDensity C2GlobalSphereVolume.lambdaE)).withDensity
      (f∘F)
    rw [prod_withDensity_right C2GlobalSphereVolume.lambdaE_measurable]
    calc
      _ = ((volume : Measure E2).prod (volume : Measure E2)).withDensity
          ((fun z : StereoCoordinates => C2GlobalSphereVolume.lambdaE z.2)*(f∘F)) := by
        congr 1
        ext z
        exact mul_comm _ _
      _ = _ := withDensity_mul ((volume : Measure E2).prod (volume : Measure E2))
        (C2GlobalSphereVolume.lambdaE_measurable.comp measurable_snd) (hf.comp hF)
  exact ⟨hF,by rw [hsource]; exact hw⟩
theorem kerrMeasure_stereo_return (a : ℝ) (p : Sphere) :
    MeasurePreserving (C2GlobalSphereVolume.spacetimeStereo p)
      (coordinateMeasure p (kerrWeight a)) (kerrMeasure a) :=
  weightedStereo_measurePreserving p (kerrWeight a) (kerrWeight_measurable a)
theorem outgoingMeasure_stereo_return (p : Sphere) :
    MeasurePreserving (C2GlobalSphereVolume.spacetimeStereo p)
      (coordinateMeasure p outgoingWeight) outgoingMeasure :=
  weightedStereo_measurePreserving p outgoingWeight outgoingWeight_measurable

theorem kerr_stereo_metric_density (M a : ℝ) (p : Sphere) (z : StereoCoordinates)
    (hz : 0<z.1 1) :
    let x := C2GlobalSphereVolume.spacetimeStereo p z
    Real.sqrt |(C2KerrVaidya.Null.stereoMetricMatrix p z.2 (twist a x)
      (kerrH M a x) (rho a x) 1).det|=rhoSq a x*C2GlobalSphereVolume.lambda z.2 := by
  dsimp only
  rw [C2KerrVaidya.Null.stereo_metric_volume_density _ _ _ _ _ _ (by norm_num),rho_square a _ hz]
theorem outgoing_stereo_metric_density (m : ℝ → ℝ) (p : Sphere) (z : StereoCoordinates) :
    let x := C2GlobalSphereVolume.spacetimeStereo p z
    Real.sqrt |(C2KerrVaidya.Null.stereoMetricMatrix p z.2 0 (sphericalH m x) (x.1 1) (-1)).det|=
      (x.1 1)^2*C2GlobalSphereVolume.lambda z.2 := by
  dsimp only
  exact C2KerrVaidya.Null.stereo_metric_volume_density _ _ _ _ _ _ (by norm_num)
theorem outgoing_volume_mass_blind (m n : ℝ → ℝ) (x : Space) :
    Real.sqrt |(C2KerrVaidya.Null.metricMatrix x.2 0 (sphericalH m x) (x.1 1) (-1)).det|=
    Real.sqrt |(C2KerrVaidya.Null.metricMatrix x.2 0 (sphericalH n x) (x.1 1) (-1)).det| := by
  rw [outgoing_volume_density,outgoing_volume_density]

end SixBirdsQGGR.Continuum.C2KerrVaidya

end


/-! P5018 SOURCE ONLY, uncompiled: actual metric coefficient smoothness in
every full-sphere stereographic chart. No smoothness endpoint is a field.
The arbitrary pointwise orthonormal angular frame is NOT used in this proof.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Module MeasureTheory
open scoped BigOperators Topology ContDiff Classical Manifold RealInnerProductSpace ENNReal
namespace SixBirdsQGGR.Continuum.C2KerrVaidya
open C2GlobalSphere

def chartDomain : Set StereoCoordinates := {z | 0<z.1 1}
def X (p : Sphere) (z : StereoCoordinates) : Space := C2GlobalSphereVolume.spacetimeStereo p z
theorem rho_square_all (a : ℝ) (x : Space) : (rho a x)^2=rhoSq a x := by
  apply Real.sq_sqrt
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
def stereoAxial (p : Sphere) (d w : E2) : ℝ :=
  axial ((chart p).symm w) (inverseTangentMap p w d)
theorem stereoAxial_smooth (p : Sphere) (d : E2) : ContDiff ℝ ∞ (stereoAxial p d) := by
  let e (i : Fin 3) : E3 →L[ℝ] ℝ := PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) i
  have h0 := (e 0).contDiff.comp (ambientInverse_smooth p)
  have h1 := (e 1).contDiff.comp (ambientInverse_smooth p)
  have hd0 := (e 0).contDiff.comp (C2KerrVaidya.Null.inverseDerivative_vector_smooth p d)
  have hd1 := (e 1).contDiff.comp (C2KerrVaidya.Null.inverseDerivative_vector_smooth p d)
  have he : stereoAxial p d=(fun w => (ambientInverse p w) 0*(inverseDerivative p w d) 1-
      (ambientInverse p w) 1*(inverseDerivative p w d) 0) := by
    funext w
    change ((chart p).symm w:E3) 0*(inverseDerivative p w d) 1-
      ((chart p).symm w:E3) 1*(inverseDerivative p w d) 0=_
    rw [chart_inverse_ambient]
  rw [he]
  exact (h0.mul hd1).sub (h1.mul hd0)

theorem chart_rhoSq_smooth (a : ℝ) (p : Sphere) :
    ContDiff ℝ ∞ (fun z => rhoSq a (X p z)) := by
  have hr : ContDiff ℝ ∞ (fun z : StereoCoordinates => z.1 1) :=
    (angleProj 1).contDiff.comp contDiff_fst
  have hp : ContDiff ℝ ∞ (fun z : StereoCoordinates => (ambientInverse p z.2) 2) :=
    (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) 2).contDiff.comp
      ((ambientInverse_smooth p).comp contDiff_snd)
  have he : (fun z => rhoSq a (X p z))=
      (fun z : StereoCoordinates => (z.1 1)^2+a^2*((ambientInverse p z.2) 2)^2) := by
    funext z
    unfold rhoSq X C2GlobalSphereVolume.spacetimeStereo C2GlobalSphereVolume.stereo
    dsimp only [Prod.map,id_eq]
    rw [chart_inverse_ambient]
  rw [he]
  exact (hr.pow 2).add (contDiff_const.mul (hp.pow 2))
theorem chart_kerrH_smooth (M a : ℝ) (p : Sphere) :
    ContDiffOn ℝ ∞ (fun z => kerrH M a (X p z)) chartDomain := by
  have hr : ContDiff ℝ ∞ (fun z : StereoCoordinates => z.1 1) :=
    (angleProj 1).contDiff.comp contDiff_fst
  exact (contDiffOn_const.mul hr.contDiffOn).div (chart_rhoSq_smooth a p).contDiffOn
    (fun z hz => ne_of_gt (rhoSq_positive a (X p z) hz))
theorem chart_twist_smooth (a : ℝ) (p : Sphere) (d : E2) :
    ContDiff ℝ ∞ (fun z : StereoCoordinates => twist a (X p z) (inverseTangentMap p z.2 d)) := by
  exact contDiff_const.mul ((stereoAxial_smooth p d).comp contDiff_snd)

/-- Actual stereographic matrix; its tangent vectors are the genuine inverse
chart derivative, not the arbitrary pointwise angular orthonormal basis. -/
def kerrChartMatrix (M a : ℝ) (p : Sphere) (z : StereoCoordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  C2KerrVaidya.Null.stereoMetricMatrix p z.2 (twist a (X p z)) (kerrH M a (X p z)) (rho a (X p z)) 1
theorem kerrChartMatrix_formula (M a : ℝ) (p : Sphere) (z : StereoCoordinates) :
    kerrChartMatrix M a p z=C2KerrVaidya.Null.coefficientArrayQ (kerrH M a (X p z))
      (rhoSq a (X p z)*C2GlobalSphereVolume.lambda z.2) 1
      (twist a (X p z) (inverseTangentMap p z.2 (angles 1 0)))
      (twist a (X p z) (inverseTangentMap p z.2 (angles 0 1))) := by
  rw [kerrChartMatrix,C2KerrVaidya.Null.stereoMetricMatrix_formula,rho_square_all] <;> rfl
private theorem coefficientArrayQ_entry_smooth
    (U : Set StereoCoordinates) (H Q B C : StereoCoordinates → ℝ) (s : ℝ)
    (hH : ContDiffOn ℝ ∞ H U) (hQ : ContDiffOn ℝ ∞ Q U)
    (hB : ContDiffOn ℝ ∞ B U) (hC : ContDiffOn ℝ ∞ C U) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => C2KerrVaidya.Null.coefficientArrayQ (H z) (Q z) s (B z) (C z) i j) U := by
  fin_cases i <;> fin_cases j
  · change ContDiffOn ℝ ∞ (fun z => H z-1) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z => s) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z => -(H z)*B z) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z => -(H z)*C z) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z => s) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z => 0) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z => -s*B z) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z => -s*C z) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z => -(H z)*B z) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z => -s*B z) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z => Q z+(1+H z)*(B z)^2) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z => (1+H z)*B z*C z) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z => -(H z)*C z) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z => -s*C z) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z => (1+H z)*B z*C z) U
    fun_prop
  · change ContDiffOn ℝ ∞ (fun z => Q z+(1+H z)*(C z)^2) U
    fun_prop

theorem kerrChartMatrix_entry_smooth (M a : ℝ) (p : Sphere) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => kerrChartMatrix M a p z i j) chartDomain := by
  have hH := chart_kerrH_smooth M a p
  have hLam : ContDiff ℝ ∞ (fun z : StereoCoordinates => C2GlobalSphereVolume.lambda z.2) :=
    stereo_round_coefficient_smooth.comp contDiff_snd
  have hQ' := ((chart_rhoSq_smooth a p).mul hLam).contDiffOn (s := chartDomain)
  have hB := (chart_twist_smooth a p (angles 1 0)).contDiffOn (s := chartDomain)
  have hC := (chart_twist_smooth a p (angles 0 1)).contDiffOn (s := chartDomain)
  have he : (fun z => kerrChartMatrix M a p z i j) =
      (fun z => C2KerrVaidya.Null.coefficientArrayQ (kerrH M a (X p z))
        (rhoSq a (X p z)*C2GlobalSphereVolume.lambda z.2) 1
        (twist a (X p z) (inverseTangentMap p z.2 (angles 1 0)))
        (twist a (X p z) (inverseTangentMap p z.2 (angles 0 1))) i j) := by
    funext z
    exact congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) (kerrChartMatrix_formula M a p z)
  rw [he]
  exact coefficientArrayQ_entry_smooth chartDomain _ _ _ _ 1 hH hQ' hB hC i j

def outgoingChartMatrix (m : ℝ → ℝ) (p : Sphere) (z : StereoCoordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  C2KerrVaidya.Null.stereoMetricMatrix p z.2 0 (sphericalH m (X p z)) (z.1 1) (-1)
theorem outgoingChartMatrix_entry_smooth (m : ℝ → ℝ) (hm : ContDiff ℝ ∞ m)
    (p : Sphere) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => outgoingChartMatrix m p z i j) chartDomain := by
  have hu : ContDiff ℝ ∞ (fun z : StereoCoordinates => z.1 0) :=
    (angleProj 0).contDiff.comp contDiff_fst
  have hr : ContDiff ℝ ∞ (fun z : StereoCoordinates => z.1 1) :=
    (angleProj 1).contDiff.comp contDiff_fst
  have hH : ContDiffOn ℝ ∞ (fun z => sphericalH m (X p z)) chartDomain :=
    (contDiffOn_const.mul (hm.comp hu).contDiffOn).div hr.contDiffOn (fun z hz => ne_of_gt hz)
  have hLam : ContDiff ℝ ∞ (fun z : StereoCoordinates => C2GlobalSphereVolume.lambda z.2) :=
    stereo_round_coefficient_smooth.comp contDiff_snd
  have hQ := ((hr.pow 2).mul hLam).contDiffOn (s := chartDomain)
  have he : (fun z => outgoingChartMatrix m p z i j) =
      (fun z => C2KerrVaidya.Null.coefficientArrayQ (sphericalH m (X p z))
        ((z.1 1)^2*C2GlobalSphereVolume.lambda z.2) (-1) 0 0 i j) := by
    funext z
    rw [outgoingChartMatrix,C2KerrVaidya.Null.stereoMetricMatrix_formula] <;> rfl
  rw [he]
  exact coefficientArrayQ_entry_smooth chartDomain _ _ (fun _ => 0) (fun _ => 0) (-1)
    hH hQ contDiffOn_const contDiffOn_const i j

end SixBirdsQGGR.Continuum.C2KerrVaidya

end
