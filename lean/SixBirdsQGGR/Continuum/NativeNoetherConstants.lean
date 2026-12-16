import SixBirdsQGGR.Continuum.KerrLorentzConnectionReturn
import SixBirdsQGGR.Continuum.LorentzIsometryConnection
import SixBirdsQGGR.Continuum.KerrAttachedTimeFlow
import SixBirdsQGGR.Continuum.KerrAttachedAxialRotation
import SixBirdsQGGR.Continuum.NativeFiniteExitNoSourceLimit

/-! P5361, original milestone V2.C2.FAMILY. SOURCE CONSTRUCTION ONLY.
The axial-action import is the frozen P5360 candidate, NOT accepted evidence.
Root owns its placement, every compiler check, repairs and axiom qualification.
No Killing equation, conserved readout, flow-recognition or native applicability
certificate is an input to the concrete Kerr returns. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped Classical Topology Manifold ContDiff

namespace SixBirdsQGGR.Continuum.C2NativeNoetherConstants
open C2AmbientLorentzChartConnection

/- The standard operator norms below are independent of the indefinite metric. -/
private abbrev covectorNormedGroup : NormedAddCommGroup Covector := inferInstance
attribute [local instance] covectorNormedGroup
private abbrev covectorNormedSpace : NormedSpace ℝ Covector := inferInstance
attribute [local instance] covectorNormedSpace
private abbrev metricNormedGroup : NormedAddCommGroup Metric := inferInstance
attribute [local instance] metricNormedGroup
private abbrev metricNormedSpace : NormedSpace ℝ Metric := inferInstance
attribute [local instance] metricNormedSpace

/-- The ACTUAL joint derivative, not an independently supplied vector field. -/
def coordinateGenerator (T : ℝ × E4 → E4) (x : E4) : E4 :=
  fderiv ℝ T (0,x) (1,0)

private theorem generator_differentiable (T : ℝ × E4 → E4) (x : E4)
    (hT : ContDiffAt ℝ ω T (0,x)) :
    DifferentiableAt ℝ (coordinateGenerator T) x := by
  have hD := (hT.fderiv_right (m := ω) (by simp)).differentiableAt (by simp)
  exact (hD.comp x ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)).clm_apply
    (differentiableAt_const (1, (0 : E4)))

private theorem generator_fderiv (T : ℝ × E4 → E4) (x v : E4)
    (hT : ContDiffAt ℝ ω T (0,x)) :
    fderiv ℝ (coordinateGenerator T) x v =
      fderiv ℝ (fderiv ℝ T) (0,x) (0,v) (1,0) := by
  have hD := (hT.fderiv_right (m := ω) (by simp)).differentiableAt (by simp)
  have hd := (hD.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (0 : ℝ) x)).clm_apply
    (hasFDerivAt_const (1,(0 : E4)) x)
  have he := congrArg (fun L => L v) hd.fderiv
  simpa (config := {congrConsts := false}) [coordinateGenerator] using he

/-- T(0,.)=id on a genuine open neighborhood earns the entire horizontal
derivative at zero. An equality at a single point would not suffice. -/
private theorem horizontal_zero (T : ℝ × E4 → E4) {U : Set E4}
    (hU : IsOpen U) (hzero : ∀ x ∈ U,T (0,x)=x)
    (x : E4) (hx : x∈U) (hT : ContDiffAt ℝ ω T (0,x)) (v : E4) :
    fderiv ℝ T (0,x) (0,v)=v := by
  have he : (fun y : E4 => T (0,y)) =ᶠ[𝓝 x] id := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hzero y hy
  have hd := (hT.differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (0 : ℝ) x)
  have hh := congrArg (fun L => L v) (hd.fderiv.symm.trans he.fderiv_eq)
  simpa (config := {congrConsts := false}) using hh

/-- Differentiate the WHOLE full-vector metric equation on a true open
joint neighborhood. Hessian symmetry identifies alpha/x mixed derivatives;
the Killing identity is an earned internal conclusion, never a field. -/
private theorem killing_from_actual_isometry (g : E4 → Metric) (T : ℝ × E4 → E4)
    {U : Set E4} {W : Set (ℝ × E4)} (hU : IsOpen U) (hW : IsOpen W)
    (hg : ContDiffOn ℝ ω g U) (hT : ContDiffOn ℝ ω T W)
    (hs : ∀ x∈U,∀ v w : E4,g x v w=g x w v)
    (hzero : ∀ x∈U,T (0,x)=x) (hW0 : ∀ x∈U,(0,x)∈W)
    (hiso : ∀ w∈W,∀ v z : E4,
      g (T w) (fderiv ℝ T w (0,v)) (fderiv ℝ T w (0,z))=g w.2 v z)
    (x : E4) (hx : x∈U) (v : E4) :
    fderiv ℝ g x (coordinateGenerator T x) v v +
      2*g x v (fderiv ℝ (coordinateGenerator T) x v)=0 := by
  have hTa := hT.contDiffAt (hW.mem_nhds (hW0 x hx))
  obtain ⟨I,N,hI,h0,hN,hxN,hrectangle⟩ :=
    mem_nhds_prod_iff'.mp (hW.mem_nhds (hW0 x hx))
  have hrect : I ×ˢ N∈𝓝 (0,x) := (hI.prod hN).mem_nhds ⟨h0,hxN⟩
  have hTD := hTa.differentiableAt (by simp)
  have hDD := (hTa.fderiv_right (m := ω) (by simp)).differentiableAt (by simp)
  have hga := hg.contDiffAt (hU.mem_nhds hx)
  have hgTx : DifferentiableAt ℝ g (T (0,x)) := by
    rw [hzero x hx]
    exact hga.differentiableAt (by simp)
  have hgT : DifferentiableAt ℝ (fun w => g (T w)) (0,x) := hgTx.comp (0,x) hTD
  have hB : DifferentiableAt ℝ (fun w => fderiv ℝ T w (0,v)) (0,x) :=
    hDD.clm_apply (differentiableAt_const (0,v))
  have hd := (hgT.hasFDerivAt.clm_apply hB.hasFDerivAt).clm_apply hB.hasFDerivAt
  have he : (fun w => g (T w) (fderiv ℝ T w (0,v)) (fderiv ℝ T w (0,v)))
      =ᶠ[𝓝 (0,x)] (fun w : ℝ × E4 => g w.2 v v) := by
    filter_upwards [hrect] with w hw
    exact hiso w (hrectangle hw) v v
  have hleft := congrArg (fun L => L (1,(0 : E4))) (hd.fderiv.symm.trans he.fderiv_eq)
  have hright := (((hga.differentiableAt (by simp)).hasFDerivAt.comp (0,x)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E4) (p := (0,x)))).clm_apply
      (hasFDerivAt_const v (0,x))).clm_apply (hasFDerivAt_const v (0,x))
  have hchain : fderiv ℝ (fun w => g (T w)) (0,x)=
      (fderiv ℝ g x).comp (fderiv ℝ T (0,x)) := by
    have h := (hgTx.hasFDerivAt.comp (0,x) hTD.hasFDerivAt).fderiv
    rw [hzero x hx] at h
    exact h
  have hBder : fderiv ℝ (fun w => fderiv ℝ T w (0,v)) (0,x) (1,0)=
      fderiv ℝ (coordinateGenerator T) x v := by
    rw [generator_fderiv T x v hTa]
    have hb := hDD.hasFDerivAt.clm_apply (hasFDerivAt_const (0,v) (0,x))
    rw [hb.fderiv]
    simpa (config := {congrConsts := false}) using
      hTa.isSymmSndFDerivAt_of_omega.eq (1,(0 : E4)) (0,v)
  replace hleft := hleft.trans (congrArg
    (fun L : (ℝ × E4) →L[ℝ] ℝ => L (1,(0 : E4))) hright.fderiv)
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.zero_apply,ContinuousLinearMap.coe_snd',
    map_zero,add_zero,zero_add] at hleft
  rw [hchain] at hleft
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply] at hleft
  simp (config := {congrConsts := false}) only
    [hzero x hx,horizontal_zero T hU hzero x hx hTa v,hBder] at hleft
  have hsym := hs x hx (fderiv ℝ (coordinateGenerator T) x v) v
  dsimp only [coordinateGenerator] at hleft hsym ⊢
  linarith

/-- Public return 1. Actual Noether momentum derivative along an actual
Gamma-affine trajectory, earned from joint analytic metric isometry. -/
theorem actual_momentum_derivative_zero (g : E4 → Metric) (T : ℝ × E4 → E4)
    {U : Set E4} {W : Set (ℝ × E4)} (hU : IsOpen U) (hW : IsOpen W)
    (hg : ContDiffOn ℝ ω g U) (hT : ContDiffOn ℝ ω T W)
    (hs : ∀ x∈U,∀ v w : E4,g x v w=g x w v)
    (hnd : ∀ x∈U,∀ v : E4,(∀ w : E4,g x v w=0) → v=0)
    (hzero : ∀ x∈U,T (0,x)=x) (hW0 : ∀ x∈U,(0,x)∈W)
    (hiso : ∀ w∈W,∀ v z : E4,
      g (T w) (fderiv ℝ T w (0,v)) (fderiv ℝ T w (0,z))=g w.2 v z)
    (q v : ℝ → E4) (t : ℝ) (ht : q t∈U)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (-Gamma g (q t) (v t) (v t)) t) :
    HasDerivAt (fun s => g (q s) (v s) (coordinateGenerator T (q s))) 0 t := by
  have hTa := hT.contDiffAt (hW.mem_nhds (hW0 (q t) ht))
  have hK := generator_differentiable T (q t) hTa
  have hgq := ((hg.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hq
  have hKq := hK.hasFDerivAt.comp_hasDerivAt t hq
  have hd := (hgq.clm_apply hv).clm_apply hKq
  have hkill := killing_from_actual_isometry g T hU hW hg hT hs hzero hW0 hiso (q t) ht (v t)
  have hpair := Gamma_pairing g hnd (q t) ht (v t) (v t) (coordinateGenerator T (q t))
  apply hd.congr_deriv
  dsimp only [Function.comp_apply]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply,map_neg,
    ContinuousLinearMap.neg_apply]
  dsimp only [metricDerivative] at hpair
  linarith

private theorem closed_constant (f : ℝ → ℝ) (l r b : ℝ) (hb : b∈Icc l r)
    (hf : ∀ t∈Icc l r,HasDerivAt f 0 t) : ∀ t∈Icc l r,f t=f b := by
  have hc : ∀ t∈Icc l r,f t=f l := by
    apply constant_of_has_deriv_right_zero
    · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hf t (mem_Icc_of_Ico ht)).hasDerivWithinAt
  exact fun t ht => (hc t ht).trans (hc b hb).symm

/-- Public return 2. CLOSED interval conservation, arbitrary base time and
both endpoints. The curve lies in U; the isometry lives on actual open W. -/
theorem actual_momentum_closed_conservation (g : E4 → Metric) (T : ℝ × E4 → E4)
    {U : Set E4} {W : Set (ℝ × E4)} (hU : IsOpen U) (hW : IsOpen W)
    (hg : ContDiffOn ℝ ω g U) (hT : ContDiffOn ℝ ω T W)
    (hs : ∀ x∈U,∀ v w : E4,g x v w=g x w v)
    (hnd : ∀ x∈U,∀ v : E4,(∀ w : E4,g x v w=0) → v=0)
    (hzero : ∀ x∈U,T (0,x)=x) (hW0 : ∀ x∈U,(0,x)∈W)
    (hiso : ∀ w∈W,∀ v z : E4,
      g (T w) (fderiv ℝ T w (0,v)) (fderiv ℝ T w (0,z))=g w.2 v z)
    (q v : ℝ → E4) (l r b : ℝ) (hb : b∈Icc l r)
    (hQ : ∀ t∈Icc l r,q t∈U)
    (hq : ∀ t∈Icc l r,HasDerivAt q (v t) t)
    (hv : ∀ t∈Icc l r,HasDerivAt v (-Gamma g (q t) (v t) (v t)) t) :
    ∀ t∈Icc l r,g (q t) (v t) (coordinateGenerator T (q t))=
      g (q b) (v b) (coordinateGenerator T (q b)) :=
  closed_constant _ l r b hb (fun t ht => actual_momentum_derivative_zero g T
    hU hW hg hT hs hnd hzero hW0 hiso q v t (hQ t ht) (hq t ht) (hv t ht))

open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates
open C2KerrAllChartLocalConnection C2KerrGlobalCurvatureTensor
open C2GeodesicMetricConservation C2KerrLorentzConnectionReturn

variable (P : C2KerrCornerAttachment.Parameters)
abbrev ActionModel := (𝓘(ℝ,ℝ)).prod ProductModel
def nativeVelocity (δ : ℝ → Attached P) (t : ℝ) : GlobalNative P (δ t) :=
  mfderiv 𝓘(ℝ,ℝ) ProductModel δ t 1
def orbitGenerator (A : ℝ → Attached P → Attached P) (z : Attached P) : GlobalNative P z :=
  mfderiv 𝓘(ℝ,ℝ) ProductModel (fun α : ℝ => A α z) 0 1
def massSquared (δ : ℝ → Attached P) (t : ℝ) : ℝ :=
  -metric P (δ t) (nativeVelocity P δ t) (nativeVelocity P δ t)
def energy (δ : ℝ → Attached P) (t : ℝ) : ℝ :=
  -metric P (δ t) (nativeVelocity P δ t) (C2KerrAttachedTimeFlow.generator P (δ t))
def axialMomentum (δ : ℝ → Attached P) (t : ℝ) : ℝ :=
  metric P (δ t) (nativeVelocity P δ t) (C2KerrAttachedAxialRotation.generator P (δ t))

private def actionCoordinate (A : ℝ → Attached P → Attached P) (a : Piece) (p : Sphere)
    (w : ℝ × E4) : E4 := allChart P a p (A w.1 (allParameter P a p w.2))
private def actionDomain (A : ℝ → Attached P → Attached P) (a : Piece) (p : Sphere) :
    Set (ℝ × E4) :=
  {w | w.2∈(allChart P a p).target ∧ A w.1 (allParameter P a p w.2)∈(allChart P a p).source}

private theorem action_native_analyticAt (A : ℝ → Attached P → Attached P)
    (hA : ContMDiff ActionModel ProductModel ω (fun w : ℝ × Attached P => A w.1 w.2))
    (a : Piece) (p : Sphere) (w : ℝ × E4) (hw : w.2∈(allChart P a p).target) :
    ContMDiffAt 𝓘(ℝ,ℝ × E4) ProductModel ω
      (fun y : ℝ × E4 => A y.1 (allParameter P a p y.2)) w :=
  by
    have hfst : ContMDiffAt 𝓘(ℝ,ℝ × E4) 𝓘(ℝ,ℝ) ω
        (fun y : ℝ × E4 => y.1) w := contDiff_fst.contMDiff.contMDiffAt
    have hsnd : ContMDiffAt 𝓘(ℝ,ℝ × E4) CoordinateModel ω
        (fun y : ℝ × E4 => y.2) w := contDiff_snd.contMDiff.contMDiffAt
    exact hA.contMDiffAt.comp w (hfst.prodMk
      ((allParameter_analyticAt P a p w.2 hw).comp w hsnd))

private theorem action_domain_open (A : ℝ → Attached P → Attached P)
    (hA : ContMDiff ActionModel ProductModel ω (fun w : ℝ × Attached P => A w.1 w.2))
    (a : Piece) (p : Sphere) : IsOpen (actionDomain P A a p) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hn := (action_native_analyticAt P A hA a p w hw.1).continuousAt.preimage_mem_nhds
    ((allChart P a p).open_source.mem_nhds hw.2)
  have hx := continuous_snd.continuousAt.preimage_mem_nhds
    ((allChart P a p).open_target.mem_nhds hw.1)
  exact inter_mem hx hn

private theorem action_coordinate_analytic (A : ℝ → Attached P → Attached P)
    (hA : ContMDiff ActionModel ProductModel ω (fun w : ℝ × Attached P => A w.1 w.2))
    (a : Piece) (p : Sphere) :
    ContDiffOn ℝ ω (actionCoordinate P A a p) (actionDomain P A a p) := by
  intro w hw
  exact (((allChart_analyticAt P a p _ hw.2).comp w
    (action_native_analyticAt P A hA a p w hw.1)).contDiffAt).contDiffWithinAt

private theorem action_zero (A : ℝ → Attached P → Attached P)
    (hzero : ∀ z,A 0 z=z) (a : Piece) (p : Sphere) (x : E4)
    (hx : x∈(allChart P a p).target) :
    actionCoordinate P A a p (0,x)=x ∧ (0,x)∈actionDomain P A a p := by
  have hs : allParameter P a p x∈(allChart P a p).source := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hx
  refine ⟨?_,hx,?_⟩
  · change allChart P a p (A 0 (allParameter P a p x))=x
    rw [hzero]
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).right_inv hx
  · simpa (config := {congrConsts := false}) only [hzero] using hs

/- For arbitrary actions, genuine local equality parameter(T(alpha,x)) =
action(alpha,parameter(x)) earns both full-vector and orbit returns below. -/
private theorem action_parameter_germ (A : ℝ → Attached P → Attached P)
    (hA : ContMDiff ActionModel ProductModel ω (fun w : ℝ × Attached P => A w.1 w.2))
    (a : Piece) (p : Sphere) (w : ℝ × E4) (hw : w∈actionDomain P A a p) :
    (fun y : ℝ × E4 => allParameter P a p (actionCoordinate P A a p y))
      =ᶠ[𝓝 w] (fun y => A y.1 (allParameter P a p y.2)) := by
  filter_upwards [(action_domain_open P A hA a p).mem_nhds hw] with y hy
  simpa (config := {congrConsts := false}) only [allChart_inverse,actionCoordinate] using (allChart P a p).left_inv hy.2

private theorem action_horizontal_return (A : ℝ → Attached P → Attached P)
    (hA : ContMDiff ActionModel ProductModel ω (fun w : ℝ × Attached P => A w.1 w.2))
    (a : Piece) (p : Sphere) (w : ℝ × E4) (hw : w∈actionDomain P A a p) (v : E4) :
    mfderiv CoordinateModel ProductModel (allParameter P a p) (actionCoordinate P A a p w)
      (fderiv ℝ (actionCoordinate P A a p) w (0,v))=
    mfderiv ProductModel ProductModel (A w.1) (allParameter P a p w.2)
      (mfderiv CoordinateModel ProductModel (allParameter P a p) w.2 v) := by
  have hTa := (action_coordinate_analytic P A hA a p).contDiffAt
    ((action_domain_open P A hA a p).mem_nhds hw)
  have htarget : actionCoordinate P A a p w∈(allChart P a p).target :=
    (allChart P a p).map_source hw.2
  have hout := (allParameter_analyticAt P a p _ htarget).mdifferentiableAt (by simp)
  have hTin := (hTa.differentiableAt (by simp)).mdifferentiableAt
  have he := congrArg (fun L => L (0,v))
    ((action_parameter_germ P A hA a p w hw).mfderiv_eq
      (I := 𝓘(ℝ,ℝ × E4)) (I' := ProductModel))
  replace he := (mfderiv_comp_apply w hout hTin (0,v)).symm.trans he
  rw [mfderiv_eq_fderiv] at he
  have hpartial :
      mfderiv 𝓘(ℝ,ℝ × E4) ProductModel
        (fun y : ℝ × E4 => A y.1 (allParameter P a p y.2)) w (0,v)=
      mfderiv CoordinateModel ProductModel (A w.1 ∘ allParameter P a p) w.2 v := by
    have hin : MDifferentiableAt CoordinateModel 𝓘(ℝ,ℝ × E4)
        (fun x : E4 => (w.1,x)) w.2 :=
      (hasFDerivAt_prodMk_right w.1 w.2).differentiableAt.mdifferentiableAt
    have hj := mfderiv_comp_apply w.2
      ((action_native_analyticAt P A hA a p w hw.1).mdifferentiableAt (by simp)) hin v
    rw [mfderiv_eq_fderiv,(hasFDerivAt_prodMk_right w.1 w.2).fderiv] at hj
    simpa (config := {congrConsts := false}) using hj.symm
  replace he := he.trans hpartial
  have hfixed : ContMDiff ProductModel ProductModel ω (A w.1) :=
    hA.comp (contMDiff_const.prodMk contMDiff_id)
  exact he.trans (mfderiv_comp_apply w.2
    (hfixed.contMDiffAt.mdifferentiableAt (by simp))
    ((allParameter_analyticAt P a p w.2 hw.1).mdifferentiableAt (by simp)) v)

private theorem action_full_metric (A : ℝ → Attached P → Attached P)
    (hA : ContMDiff ActionModel ProductModel ω (fun w : ℝ × Attached P => A w.1 w.2))
    (hiso : ∀ α z,∀ X Y : GlobalNative P z,
      metric P (A α z) (mfderiv ProductModel ProductModel (A α) z X)
        (mfderiv ProductModel ProductModel (A α) z Y)=metric P z X Y)
    (a : Piece) (p : Sphere) (w : ℝ × E4) (hw : w∈actionDomain P A a p) (v z : E4) :
    chartMetric P a p (actionCoordinate P A a p w)
      (fderiv ℝ (actionCoordinate P A a p) w (0,v))
      (fderiv ℝ (actionCoordinate P A a p) w (0,z))=chartMetric P a p w.2 v z := by
  have htarget : actionCoordinate P A a p w∈(allChart P a p).target :=
    (allChart P a p).map_source hw.2
  rw [chartMetric_native_return P a p _ htarget,
    chartMetric_native_return P a p _ hw.1]
  change metric P (allParameter P a p (actionCoordinate P A a p w))
    (mfderiv CoordinateModel ProductModel (allParameter P a p) (actionCoordinate P A a p w) _)
    (mfderiv CoordinateModel ProductModel (allParameter P a p) (actionCoordinate P A a p w) _)=_
  rw [action_horizontal_return P A hA a p w hw v,action_horizontal_return P A hA a p w hw z]
  have hpoint : allParameter P a p (actionCoordinate P A a p w)=A w.1 (allParameter P a p w.2) := by
    simpa (config := {congrConsts := false}) only [allChart_inverse,actionCoordinate] using (allChart P a p).left_inv hw.2
  rw [hpoint]
  exact hiso w.1 (allParameter P a p w.2) _ _

private theorem action_generator_return (A : ℝ → Attached P → Attached P)
    (hA : ContMDiff ActionModel ProductModel ω (fun w : ℝ × Attached P => A w.1 w.2))
    (hzero : ∀ z,A 0 z=z) (a : Piece) (p : Sphere) (x : E4)
    (hx : x∈(allChart P a p).target) :
    mfderiv CoordinateModel ProductModel (allParameter P a p) x
      (coordinateGenerator (actionCoordinate P A a p) x)=
        orbitGenerator P A (allParameter P a p x) := by
  have h0 := action_zero P A hzero a p x hx
  have hTa := (action_coordinate_analytic P A hA a p).contDiffAt
    ((action_domain_open P A hA a p).mem_nhds h0.2)
  have horbit : HasDerivAt (fun α : ℝ => actionCoordinate P A a p (α,x))
      (coordinateGenerator (actionCoordinate P A a p) x) 0 := by
    exact ((hTa.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)))
  have he : (allParameter P a p ∘ fun α : ℝ => actionCoordinate P A a p (α,x))
      =ᶠ[𝓝 (0 : ℝ)] (fun α : ℝ => A α (allParameter P a p x)) := by
    exact (action_parameter_germ P A hA a p (0,x) h0.2).comp_tendsto
      (continuousAt_id.prodMk continuousAt_const).tendsto
  have hp := mfderiv_comp_apply_of_eq (0 : ℝ)
    ((allParameter_analyticAt P a p x hx).mdifferentiableAt (by simp))
    horbit.differentiableAt.mdifferentiableAt h0.1 (1 : ℝ)
  rw [mfderiv_eq_fderiv,horbit.hasFDerivAt.fderiv] at hp
  have hspan : (ContinuousLinearMap.toSpanSingleton ℝ
      (coordinateGenerator (actionCoordinate P A a p) x)) (1 : ℝ)=
      coordinateGenerator (actionCoordinate P A a p) x := by simp (config := {congrConsts := false})
  replace hp := hp.trans (congrArg
    (fun V : E4 => mfderiv CoordinateModel ProductModel (allParameter P a p) x V) hspan)
  exact hp.symm.trans (congrArg (fun L => L (1 : ℝ))
    (he.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := ProductModel)))

private theorem curve_chart_data (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J) (a : Piece) (p : Sphere) :
    let S := J ∩ δ ⁻¹' (allChart P a p).source
    let q := (allChart P a p) ∘ δ
    IsOpen S ∧ ContDiffOn ℝ 2 q S ∧
      ∀ s∈S,q s∈(allChart P a p).target ∧ allParameter P a p (q s)=δ s ∧
        nativeVelocity P δ s=mfderiv CoordinateModel ProductModel (allParameter P a p) (q s) (deriv q s) := by
  let S := J ∩ δ ⁻¹' (allChart P a p).source
  let q := (allChart P a p) ∘ δ
  have hS : IsOpen S := hδ.continuousOn.isOpen_inter_preimage hJ (allChart P a p).open_source
  have hchart2 : ContMDiffOn ProductModel CoordinateModel 2 (allChart P a p)
      (allChart P a p).source := fun z hz =>
    ((allChart_analyticAt P a p z hz).of_le le_top).contMDiffWithinAt
  have hq : ContDiffOn ℝ 2 q S :=
    (hchart2.comp (hδ.mono inter_subset_left) inter_subset_right).contDiffOn
  refine ⟨hS,hq,?_⟩
  intro s hs
  have htarget : q s∈(allChart P a p).target := (allChart P a p).map_source hs.2
  have hpoint : allParameter P a p (q s)=δ s := by
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv hs.2
  refine ⟨htarget,hpoint,?_⟩
  have he : allParameter P a p ∘ q =ᶠ[𝓝 s] δ := by
    filter_upwards [hS.mem_nhds hs] with t ht
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).left_inv ht.2
  have hqa := ((hq.contDiffAt (hS.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
  have hc := mfderiv_comp_apply s
    ((allParameter_analyticAt P a p (q s) htarget).mdifferentiableAt (by simp))
    hqa.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [mfderiv_eq_fderiv,hqa.hasFDerivAt.fderiv] at hc
  have hunit : ContinuousLinearMap.toSpanSingleton ℝ (deriv q s) (1 : ℝ)=deriv q s := by simp (config := {congrConsts := false})
  replace hc := hc.trans (congrArg
    (fun V : E4 => mfderiv CoordinateModel ProductModel (allParameter P a p) (q s) V) hunit)
  exact (congrArg (fun L => L (1 : ℝ))
    (he.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := ProductModel))).symm.trans hc

private theorem native_action_derivatives (A : ℝ → Attached P → Attached P)
    (hA : ContMDiff ActionModel ProductModel ω (fun w : ℝ × Attached P => A w.1 w.2))
    (hzero : ∀ z,A 0 z=z)
    (hiso : ∀ α z,∀ X Y : GlobalNative P z,
      metric P (A α z) (mfderiv ProductModel ProductModel (A α) z X)
        (mfderiv ProductModel ProductModel (A α) z Y)=metric P z X Y)
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t)
    (t : ℝ) (ht : t∈J) :
    HasDerivAt (massSquared P δ) 0 t ∧
      HasDerivAt (fun s => metric P (δ s) (nativeVelocity P δ s) (orbitGenerator P A (δ s))) 0 t := by
  obtain ⟨a,p,x,hx,hpoint⟩ := all_point_parameter_cover P (δ t)
  have hsource : δ t∈(allChart P a p).source := by
    rw [←hpoint]
    simpa (config := {congrConsts := false}) only [allChart_inverse] using (allChart P a p).map_target hx
  let S := J ∩ δ ⁻¹' (allChart P a p).source
  let q := (allChart P a p) ∘ δ
  obtain ⟨hS,hq,hdata⟩ := curve_chart_data P δ J hJ hδ a p
  have htS : t∈S := ⟨ht,hsource⟩
  have hq1 : HasDerivAt q (deriv q t) t :=
    ((hq.contDiffAt (hS.mem_nhds htS)).differentiableAt (by norm_num)).hasDerivAt
  have hv1 : HasDerivAt (deriv q) (-chartGamma P a p (q t) (deriv q t) (deriv q t)) t :=
    haff a p t ht hsource
  have hmass : (massSquared P δ)=ᶠ[𝓝 t]
      (fun s => -coordinateEnergy P a p q (deriv q) s) := by
    filter_upwards [hS.mem_nhds htS] with s hs
    obtain ⟨hqs,hps,hvs⟩ := hdata s hs
    unfold massSquared
    rw [hvs,←hps]
    exact congrArg Neg.neg (chartMetric_native_return P a p (q s) hqs (deriv q s) (deriv q s)).symm
  have hmetric0 : HasDerivAt (coordinateEnergy P a p q (deriv q)) 0 t :=
    hasDerivWithinAt_univ.mp (coordinateEnergy_hasDerivWithinAt_zero P a p q (deriv q)
      univ t (hdata t htS).1 hq1.hasDerivWithinAt hv1.hasDerivWithinAt)
  refine ⟨?_,?_⟩
  · exact ((hmetric0.neg).congr_deriv (neg_zero : -(0 : ℝ)=0)).congr_of_eventuallyEq hmass
  · have hvG : HasDerivAt (deriv q)
        (-Gamma (chartMetric P a p) (q t) (deriv q t) (deriv q t)) t := by
      rw [Gamma_chartMetric_eq_chartGamma P a p (q t) (hdata t htS).1]
      exact hv1
    have hz := actual_momentum_derivative_zero (chartMetric P a p) (actionCoordinate P A a p)
      (allChart P a p).open_target (action_domain_open P A hA a p)
      (chartMetric_contDiffOn P a p) (action_coordinate_analytic P A hA a p)
      (fun u hu => chartMetric_symmetric P a p u hu)
      (fun u hu => chartMetric_nondegenerate P a p u hu)
      (fun u hu => (action_zero P A hzero a p u hu).1)
      (fun u hu => (action_zero P A hzero a p u hu).2)
      (fun w hw => action_full_metric P A hA hiso a p w hw)
      q (deriv q) t (hdata t htS).1 hq1 hvG
    have he : (fun s => metric P (δ s) (nativeVelocity P δ s) (orbitGenerator P A (δ s)))
        =ᶠ[𝓝 t] (fun s => chartMetric P a p (q s) (deriv q s)
          (coordinateGenerator (actionCoordinate P A a p) (q s))) := by
      filter_upwards [hS.mem_nhds htS] with s hs
      obtain ⟨hqs,hps,hvs⟩ := hdata s hs
      rw [hvs,←hps,←action_generator_return P A hA hzero a p (q s) hqs]
      exact (chartMetric_native_return P a p (q s) hqs (deriv q s) _).symm
    exact hz.congr_of_eventuallyEq he

/-- Public return 3. Actual GLOBAL native mass/E/Phi derivatives and CLOSED
conservation. At each time choose an actually containing allChart, earn the
genuine germs, then globalize the scalar derivative. No fixed chart covers
the interval; no Euler/pole/corner restriction is introduced. -/
theorem actual_native_constants_conserved
    (δ : ℝ → Attached P) (J : Set ℝ) (hJ : IsOpen J)
    (hδ : ContMDiffOn 𝓘(ℝ,ℝ) ProductModel 2 δ J)
    (haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t) :
    (∀ t∈J,HasDerivAt (massSquared P δ) 0 t ∧ HasDerivAt (energy P δ) 0 t ∧
      HasDerivAt (axialMomentum P δ) 0 t) ∧
    (∀ l r b : ℝ,b∈Icc l r → Icc l r⊆J → ∀ t∈Icc l r,
      massSquared P δ t=massSquared P δ b ∧ energy P δ t=energy P δ b ∧
        axialMomentum P δ t=axialMomentum P δ b) := by
  have hd : ∀ t∈J,HasDerivAt (massSquared P δ) 0 t ∧ HasDerivAt (energy P δ) 0 t ∧
      HasDerivAt (axialMomentum P δ) 0 t := by
    intro t ht
    have htime := native_action_derivatives P (C2KerrAttachedTimeFlow.flow P)
      (C2KerrAttachedTimeFlow.flow_joint_analytic P) (C2KerrAttachedTimeFlow.flow_zero P)
      (C2KerrAttachedTimeFlow.flow_native_metric P) δ J hJ hδ haff t ht
    have haxial := native_action_derivatives P (C2KerrAttachedAxialRotation.rotation P)
      (C2KerrAttachedAxialRotation.rotation_joint_analytic P)
      (C2KerrAttachedAxialRotation.rotation_group P).1
      (C2KerrAttachedAxialRotation.rotation_native_metric P) δ J hJ hδ haff t ht
    refine ⟨htime.1,?_,haxial.2⟩
    exact (htime.2.neg).congr_deriv (neg_zero : -(0 : ℝ)=0)
  refine ⟨hd,?_⟩
  intro l r b hb hclosed t ht
  exact ⟨closed_constant (massSquared P δ) l r b hb (fun s hs => (hd s (hclosed hs)).1) t ht,
    closed_constant (energy P δ) l r b hb (fun s hs => (hd s (hclosed hs)).2.1) t ht,
    closed_constant (axialMomentum P δ) l r b hb (fun s hs => (hd s (hclosed hs)).2.2) t ht⟩

open C2AmbientLorentzScalarApplicability (AmbientModel NativeMetric)
open C2NativeAmbientFiniteExit (nativeCurve)
open C2NativeIsometryInverseLift (liftCurve retainedTimeRegion)
open C2KerrAmbientGeodesicPullback (FiniteExitKerrPullback)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold AmbientModel ω M]

private abbrev nativeNormedGroup (x : M) : NormedAddCommGroup (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedAddCommGroup E4)
attribute [local instance] nativeNormedGroup
private abbrev nativeNormedSpace (x : M) : NormedSpace ℝ (TangentSpace AmbientModel x) :=
  inferInstanceAs (NormedSpace ℝ E4)
attribute [local instance] nativeNormedSpace

/-- Public return 4. Construct the SAME F internally, then earn its GLOBAL
native constants and their equality with ACTUAL base-time readouts at every
pre-exit time. All closed pre-exit intervals, both endpoints and arbitrary
base times are retained. The no-source-limit clause uses explicit ambient T2.
No supplied F, exit, affinity, constants or recognition certificate. -/
theorem actual_finite_exit_global_constants [ConnectedSpace M] [T2Space M]
    (G : NativeMetric M)
    (hs : ∀ x : M,∀ v w : TangentSpace AmbientModel x,G x v w=G x w v)
    (hn : ∀ x : M,∀ v : TangentSpace AmbientModel x,
      (∀ w : TangentSpace AmbientModel x,G x v w=0) → v=0)
    (hneg : ∀ x : M,∃ v : TangentSpace AmbientModel x,G x v v<0)
    (hA : ∀ c : M,ContDiffOn ℝ ω (C2AmbientLorentzScalarApplicability.chartMetric G c)
      (chartAt E4 c).target)
    (f : Attached P → M) (hf : ContMDiff ProductModel AmbientModel ω f)
    (hiso : ∀ z : Attached P,∀ X Y : GlobalNative P z,
      G (f z) (mfderiv ProductModel AmbientModel f z X)
        (mfderiv ProductModel AmbientModel f z Y)=metric P z X Y)
    (ho : Topology.IsOpenEmbedding f) (hproper : range f≠univ) :
    ∃ F : FiniteExitKerrPullback P G f ho,
      let δ := liftCurve P f ho (nativeCurve G F.ambient.data.segment)
      let τ := F.ambient.data.exitTime
      (∀ z : Attached P,¬Tendsto δ (𝓝[<] τ) (𝓝 z)) ∧
      (∀ b∈Ico 0 τ,∀ t∈Ico 0 τ,
        massSquared P δ t=massSquared P δ b ∧ energy P δ t=energy P δ b ∧
          axialMomentum P δ t=axialMomentum P δ b) ∧
      (∀ l r b : ℝ,b∈Icc l r → Icc l r⊆Ico 0 τ → ∀ t∈Icc l r,
        massSquared P δ t=massSquared P δ b ∧ energy P δ t=energy P δ b ∧
          axialMomentum P δ t=axialMomentum P δ b) := by
  obtain ⟨F⟩ := C2KerrAmbientGeodesicPullback.actual_finite_exit_kerr_pullback
    P G hs hn hneg hA f hf hiso ho hproper
  let δ := liftCurve P f ho (nativeCurve G F.ambient.data.segment)
  let τ := F.ambient.data.exitTime
  let J := retainedTimeRegion P f (nativeCurve G F.ambient.data.segment)
    F.ambient.data.segment.piece.timeDomain
  have haff : ∀ a : Piece,∀ p : Sphere,∀ t∈J,δ t∈(allChart P a p).source →
      HasDerivAt (deriv ((allChart P a p) ∘ δ))
        (-chartGamma P a p (allChart P a p (δ t))
          (deriv ((allChart P a p) ∘ δ) t) (deriv ((allChart P a p) ∘ δ) t)) t := by
    intro a p t ht hc
    exact (F.lifted.source_affine a p t ⟨ht,hc⟩).2
  have hconstants := actual_native_constants_conserved P δ J F.lifted.time_open
    F.lifted.native_C2 haff
  have hpre : ∀ b∈Ico 0 τ,∀ t∈Ico 0 τ,
      massSquared P δ t=massSquared P δ b ∧ energy P δ t=energy P δ b ∧
        axialMomentum P δ t=axialMomentum P δ b := by
    intro b hb t ht
    have hsub : Icc (min t b) (max t b)⊆J := by
      intro s hs
      apply F.before_exit_retained s
      constructor
      · exact (le_min ht.1 hb.1).trans hs.1
      · exact hs.2.trans_lt (max_lt ht.2 hb.2)
    exact hconstants.2 (min t b) (max t b) b
      ⟨min_le_right t b,le_max_right t b⟩ hsub t ⟨min_le_left t b,le_max_left t b⟩
  refine ⟨F,?_,hpre,?_⟩
  · exact fun z => C2NativeFiniteExitNoSourceLimit.finite_exit_no_source_limit
      P G f ho hf.continuous F z
  · intro l r b hb hclosed t ht
    exact hpre b (hclosed hb) t (hclosed ht)

end SixBirdsQGGR.Continuum.C2NativeNoetherConstants
end
