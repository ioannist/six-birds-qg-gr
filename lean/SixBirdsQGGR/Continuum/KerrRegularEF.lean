import SixBirdsQGGR.Continuum.KerrHorizonTransition


/-! P5070 SOURCE ONLY. Actual regular Kerr EF domain, including negative r
and r=0 off the ring. No positive-r theorem is silently reused there.
Root owns compiler/axiom qualification; no source-only result is accepted. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Module
open scoped BigOperators Topology Manifold RealInnerProductSpace ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2CarterRegularEF
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition
open C2KerrHorizonTransition.Actual

structure Parameters where
  M : ℝ
  a : ℝ
  hM : 0< M
  ha : a≠0
  hsub : a^2< M^2

variable (P : Parameters)
def regularSet : Set Space := {x | 0< rhoSq P.a x}
abbrev Regular := ↥(regularSet P)

theorem regularSet_open : IsOpen (regularSet P) :=
  isOpen_lt continuous_const (rhoSq_continuous P.a)

theorem regular_of_radius_ne_zero (x : Space) (hr : x.1 1≠0) : x∈regularSet P := by
  change 0 < (x.1 1)^2+P.a^2*((x.2:E3) 2)^2
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr)
    (mul_nonneg (sq_nonneg P.a) (sq_nonneg ((x.2:E3) 2)))

theorem regular_at_radius_zero (t : ℝ) (p : Sphere) :
    (angles t 0,p)∈regularSet P ↔ (p:E3) 2≠0 := by
  change 0<(0:ℝ)^2+P.a^2*(p:E3) 2^2 ↔ (p:E3) 2≠0
  constructor
  · intro h hz; simp (config := {congrConsts := false}) [hz] at h
  · intro hz
    simpa (config := {congrConsts := false}) using mul_pos (sq_pos_of_ne_zero P.ha) (sq_pos_of_ne_zero hz)

/-- Frame applicability is earned from rhoSq>0, independently of r's sign. -/
theorem signed_null_return_regular (s : ℝ) (x : Space) (hx : x∈regularSet P) (u v : Fiber x) :
    signedKerr s P.M P.a x u v=Null.pairing x.2 (twist P.a x)
      (kerrH P.M P.a x) (rho P.a x) s u v := by
  unfold signedKerr Null.pairing Null.N Null.L
  rw [rho_square_all]
  simp (config := {congrConsts := false}) only [twist,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem signed_nondegenerate_regular (s : ℝ) (hs : s^2=1)
    (x : Space) (hx : x∈regularSet P) (u : Fiber x)
    (hu : ∀ v,signedKerr s P.M P.a x u v=0) : u=0 := by
  apply Null.pairing_nondegenerate x.2 (twist P.a x) (kerrH P.M P.a x)
    (rho P.a x) s (Real.sqrt_pos.mpr (show 0 < rhoSq P.a x from hx)) hs u
  intro v
  exact (signed_null_return_regular P s x hx u v).symm.trans (hu v)

theorem signed_orientation_unit_regular (s : ℝ) (hs : s^2=1) (x : Space)
    (hx : x∈regularSet P) :
    signedKerr s P.M P.a x (Null.orientation x.2 (kerrH P.M P.a x) s)
      (Null.orientation x.2 (kerrH P.M P.a x) s)= -1 := by
  rw [signed_null_return_regular P s x hx]
  exact Null.orientation_unit _ _ _ _ _ hs

@[simp] theorem transition_rhoSq (ε : ℝ) (x : Space) :
    rhoSq P.a (transition ε P.M P.a x)=rhoSq P.a x := rfl

theorem transition_regular (ε : ℝ) (x : Space) :
    transition ε P.M P.a x∈regularSet P ↔ x∈regularSet P := Iff.rfl

def regularTransition (ε : ℝ) (x : Regular P) : Regular P :=
  ⟨transition ε P.M P.a x,(transition_regular P ε x).mpr x.property⟩

theorem change_inverse (ε : ℝ) (x : Regular P) : regularTransition P (-ε) (regularTransition P ε x)=x := by
  apply Subtype.ext
  exact transition_inverse ε P.M P.a x

/-- Actual roots excluded by Delta!=0; no r>0 premise occurs. -/
theorem roots_ne (x : Space) (hD : Delta P.M P.a (x.1 1)≠0) :
    x.1 1≠rp P.M P.a ∧ x.1 1≠rm P.M P.a := by
  rw [Delta_factor P.M P.a (x.1 1) P.hsub] at hD
  exact ⟨sub_ne_zero.mp (mul_ne_zero_iff.mp hD).1,
    sub_ne_zero.mp (mul_ne_zero_iff.mp hD).2⟩

theorem transition_smoothAt_regular (ε : ℝ) (x : Space)
    (hD : Delta P.M P.a (x.1 1)≠0) :
    ContMDiffAt ProductModel ProductModel ∞ (transition ε P.M P.a) x := by
  have hn := roots_ne P x hD
  have hr : ContMDiffAt ProductModel 𝓘(ℝ,E2) ∞
      (fun y : Space => radialTransition ε P.M P.a y.1) x :=
    (radialTransition_smoothAt ε P.M P.a x.1 hn.1 hn.2).contMDiffAt.comp x contMDiff_fst.contMDiffAt
  have hθ : ContMDiffAt ProductModel 𝓘(ℝ,ℝ) ∞
      (fun y : Space => radialAngle ε P.M P.a y.1) x :=
    (radialAngle_smoothAt ε P.M P.a x.1 hn.1 hn.2).contMDiffAt.comp x contMDiff_fst.contMDiffAt
  have hang : ContMDiffAt ProductModel (𝓡 2) ∞
      (fun y : Space => sphereAction (radialAngle ε P.M P.a y.1,y.2)) x :=
    sphereAction_smooth.contMDiffAt.comp x (hθ.prodMk contMDiff_snd.contMDiffAt)
  exact hr.prodMk hang

/-- Generalized actual differential uses the already checked ambient
primitive derivatives, whose hypotheses exclude roots but do NOT require r>0. -/
theorem transition_actual_mfderiv_regular (ε : ℝ) (x : Space)
    (hD : Delta P.M P.a (x.1 1)≠0) (U : TangentSpace ProductModel x) :
    actualProductTangentEquiv (transition ε P.M P.a x)
      (mfderiv ProductModel ProductModel (transition ε P.M P.a) x U)=
      transitionTangent ε P.M P.a x (actualProductTangentEquiv x U) := by
  have hn := roots_ne P x hD
  have hΦ := (transition_smoothAt_regular P ε x hD).mdifferentiableAt (by simp)
  have hF := ((ambientTransition_smoothAt ε P.M P.a (nativeEmbed x) hn.1 hn.2).differentiableAt (by simp)).mdifferentiableAt
  apply fiberEmbed_injective (transition ε P.M P.a x)
  calc
    fiberEmbed _ (actualProductTangentEquiv _
        (mfderiv ProductModel ProductModel (transition ε P.M P.a) x U)) =
      mfderiv ProductModel 𝓘(ℝ,Ambient) nativeEmbed (transition ε P.M P.a x)
        (mfderiv ProductModel ProductModel (transition ε P.M P.a) x U) :=
      (nativeEmbed_actual_derivative _ _).symm
    _ = mfderiv ProductModel 𝓘(ℝ,Ambient) (nativeEmbed ∘ transition ε P.M P.a) x U :=
      (mfderiv_comp_apply x (nativeEmbed_hasMFDerivAt _).mdifferentiableAt hΦ U).symm
    _ = mfderiv ProductModel 𝓘(ℝ,Ambient) (ambientTransition ε P.M P.a ∘ nativeEmbed) x U := by
      rw [native_ambient_commute]
    _ = mfderiv 𝓘(ℝ,Ambient) 𝓘(ℝ,Ambient) (ambientTransition ε P.M P.a) (nativeEmbed x)
        (mfderiv ProductModel 𝓘(ℝ,Ambient) nativeEmbed x U) :=
      mfderiv_comp_apply x hF (nativeEmbed_hasMFDerivAt x).mdifferentiableAt U
    _ = ambientDirection ε P.M P.a (nativeEmbed x) (fiberEmbed x (actualProductTangentEquiv x U)) := by
      rw [mfderiv_eq_fderiv,nativeEmbed_actual_derivative]
      exact ambientTransition_fderiv_apply ε P.M P.a P.hsub _ _ hn.1 hn.2
    _ = fiberEmbed _ (transitionTangent ε P.M P.a x (actualProductTangentEquiv x U)) :=
      ambientDirection_fiber ε P.M P.a x _

/-- The complete unchanged metric algebra only needs Sigma>0 and Delta!=0.
This earns its new negative-r and regular r=0 applicability explicitly. -/
theorem metric_transition_regular (x : Space) (hx : x∈regularSet P)
    (hD : Delta P.M P.a (x.1 1)≠0) (u v : Fiber x) :
    kerr P.M P.a (transition 1 P.M P.a x) (transitionTangent 1 P.M P.a x u)
      (transitionTangent 1 P.M P.a x v)=signedKerr (-1) P.M P.a x u v := by
  have hS : rhoSq P.a x ≠ 0 := ne_of_gt (show 0 < rhoSq P.a x from hx)
  have hSigma : rhoSq P.a (transition 1 P.M P.a x)=rhoSq P.a x := rfl
  have hH : kerrH P.M P.a (transition 1 P.M P.a x)=kerrH P.M P.a x := rfl
  unfold kerr
  rw [hSigma,hH,transition_axial,transition_axial,transition_round]
  simp (config := {congrConsts := false}) only [transitionTangent,angles,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul]
  rw [q_eq]
  unfold signedKerr kerrH rhoSq timeSlope angleSlope Delta at *
  generalize hsEq : (x.1 1)^2+P.a^2*((x.2:E3) 2)^2=sigma0 at hS ⊢
  generalize hdEq : (x.1 1)^2-2*P.M*x.1 1+P.a^2=delta0 at hD ⊢
  field_simp [hS,hD]
  subst sigma0
  subst delta0
  ring

theorem metric_native_return_regular (x : Space) (hx : x∈regularSet P)
    (hD : Delta P.M P.a (x.1 1)≠0) (u v : TangentSpace ProductModel x) :
    kerr P.M P.a (transition 1 P.M P.a x)
      (actualProductTangentEquiv _ (mfderiv ProductModel ProductModel (transition 1 P.M P.a) x u))
      (actualProductTangentEquiv _ (mfderiv ProductModel ProductModel (transition 1 P.M P.a) x v))=
      signedKerr (-1) P.M P.a x (actualProductTangentEquiv x u) (actualProductTangentEquiv x v) := by
  rw [transition_actual_mfderiv_regular P 1 x hD u,transition_actual_mfderiv_regular P 1 x hD v]
  exact metric_transition_regular P x hx hD _ _

/-- Strict numerator positivity on the WHOLE regular carrier. The r=0
case is earned separately, rather than reusing a positive-r theorem. -/
theorem orientationNumerator_positive_regular (x : Space) (hx : x∈regularSet P) :
    0< orientationNumerator P.M P.a x := by
  by_cases hr : x.1 1=0
  · change 0 < rhoSq P.a x*((x.1 1)^2-2*P.M*x.1 1+P.a^2)+2*P.M^2*(x.1 1)^2
    rw [hr]
    simpa only [pow_two,mul_zero,zero_mul,sub_zero,zero_add,add_zero] using
      mul_pos (show 0 < rhoSq P.a x from hx) (sq_pos_of_ne_zero P.ha)
  · rw [orientationNumerator_sum_of_squares]
    have hm : 0<(P.M*x.1 1)^2 := sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt P.hM) hr)
    have hq : 0≤ q x.2 := by unfold q; positivity
    have hlast := mul_nonneg (mul_nonneg hx.le (sq_nonneg P.a)) hq
    nlinarith [sq_nonneg (rhoSq P.a x-P.M*x.1 1)]

theorem orientation_pairing_regular (x : Space) (hx : x∈regularSet P)
    (hD : Delta P.M P.a (x.1 1)≠0) :
    kerr P.M P.a (transition 1 P.M P.a x)
      (transitionTangent 1 P.M P.a x (outgoingKerrOrientation P.M P.a x))
      (kerrOrientation P.M P.a (transition 1 P.M P.a x))=
      -(orientationNumerator P.M P.a x/(rhoSq P.a x*Delta P.M P.a (x.1 1))) := by
  have hS : rhoSq P.a x ≠ 0 := ne_of_gt (show 0 < rhoSq P.a x from hx)
  have hH : kerrH P.M P.a (transition 1 P.M P.a x)=kerrH P.M P.a x := rfl
  have hO : kerrOrientation P.M P.a (transition 1 P.M P.a x)=
      Null.orientation (transition 1 P.M P.a x).2 (kerrH P.M P.a (transition 1 P.M P.a x)) 1 := rfl
  rw [hO]
  unfold kerr
  rw [transition_axial]
  simp (config := {congrConsts := false}) only [outgoingKerrOrientation,Null.orientation,transitionTangent,angles,
    Matrix.cons_val_zero,Matrix.cons_val_one,map_zero,C2GlobalSphere.round,Submodule.coe_zero,
    inner_zero_right,mul_zero,zero_mul,add_zero,zero_add,one_mul,neg_neg]
  rw [hH,q_eq]
  unfold orientationNumerator kerrH rhoSq timeSlope angleSlope Delta at *
  generalize hsEq : (x.1 1)^2+P.a^2*((x.2:E3) 2)^2=sigma0 at hS ⊢
  generalize hdEq : (x.1 1)^2-2*P.M*x.1 1+P.a^2=delta0 at hD ⊢
  field_simp [hS,hD]
  subst sigma0
  subst delta0
  ring

end SixBirdsQGGR.Continuum.C2CarterRegularEF

end


/-! P5070 SOURCE ONLY: concrete countable EF copies, open actual overlap
maps, exact inverse/cocycle, and a concrete pre-bifurcation quotient.
Carter's four-adjacent-sector pattern is represented by symmetric matchings.
No Hausdorffness, maximality, geodesic completeness or horizon recognition. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Module
open scoped BigOperators Topology Manifold RealInnerProductSpace ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2CarterRegularEF.Patches
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition C2CarterRegularEF

inductive Region | exterior | middle | inner
  deriving DecidableEq, Fintype, Countable
/-- Flatten (k,false),(k,true) as 2k,2k+1 if desired. -/
abbrev Sheet := ℤ × Bool
/-- true=ingoing, false=outgoing, each on ALL rhoSq>0. -/
abbrev Chart := Bool × Sheet
instance : Countable Chart := inferInstance
instance chartTopology : TopologicalSpace Chart := ⊥
instance chartDiscrete : DiscreteTopology Chart := ⟨rfl⟩

def mate : Region → Sheet → Sheet
  | .exterior,(k,b) => (k,!b)
  | .middle,s => s
  | .inner,(k,false) => (k-1,true)
  | .inner,(k,true) => (k+1,false)

def other (b : Region) (c : Chart) : Chart := (!c.1,mate b c.2)

theorem mate_involutive (b : Region) : Function.Involutive (mate b) := by
  rintro ⟨k,t⟩
  cases b <;> cases t <;> simp (config := {congrConsts := false}) [mate]

theorem other_involutive (b : Region) : Function.Involutive (other b) := by
  rintro ⟨t,s⟩
  apply Prod.ext
  · cases t <;> rfl
  · exact mate_involutive b s

def sheetSign (s : Sheet) : ℝ := if s.2 then -1 else 1
def orientationSign (c : Chart) : ℝ := if c.1 then sheetSign c.2 else -sheetSign c.2
/-- At middle overlaps the canonical orientations reverse; in I and III
they preserve. These integer/bit signs solve those actual incidence duties. -/
theorem orientation_incidence (b : Region) (c : Chart) :
    orientationSign (other b c)=(if b=.middle then -1 else 1)*orientationSign c := by
  rcases c with ⟨t,k,u⟩
  cases b <;> cases t <;> cases u <;>
    norm_num [other,mate,orientationSign,sheetSign] <;> decide

theorem orientationSign_square (c : Chart) : (orientationSign c)^2=1 := by
  rcases c with ⟨t,k,u⟩
  cases t <;> cases u <;> norm_num [orientationSign,sheetSign]

/-- Alternating the two neighbor matchings really traverses the integer
chain; the presentation does not silently impose a periodic sheet quotient. -/
theorem neighbor_forward (k : ℤ) : mate .inner (mate .exterior (k,false))=(k+1,false) := rfl

theorem neighbor_backward (k : ℤ) : mate .exterior (mate .inner (k,false))=(k-1,false) := rfl

def potential (c : Chart) : ℝ := if c.1 then 1/2 else -1/2

theorem potential_other (b : Region) (c : Chart) :
    potential (other b c)-potential c=if c.1 then -1 else 1 := by
  rcases c with ⟨t,s⟩
  cases t <;> norm_num [potential,other]

/-- Exactly four sectors meet a prospective OUTER corner. -/
theorem outer_four_edges (k : ℤ) :
    other .middle (true,(k,false))=(false,(k,false)) ∧
    other .middle (true,(k,true))=(false,(k,true)) ∧
    other .exterior (true,(k,false))=(false,(k,true)) ∧
    other .exterior (true,(k,true))=(false,(k,false)) := by
  simp (config := {congrConsts := false}) [other,mate]

/-- Exactly four sectors meet a prospective INNER corner. -/
theorem inner_four_edges (k : ℤ) :
    other .middle (true,(k,false))=(false,(k,false)) ∧
    other .middle (true,(k-1,true))=(false,(k-1,true)) ∧
    other .inner (true,(k,false))=(false,(k-1,true)) ∧
    other .inner (true,(k-1,true))=(false,(k,false)) := by
  simp (config := {congrConsts := false}) [other,mate]

variable (P : Parameters)

def blockDomain : Region → Set (Regular P)
  | .exterior => {x | rp P.M P.a< x.val.1 1}
  | .middle => {x | rm P.M P.a< x.val.1 1 ∧ x.val.1 1< rp P.M P.a}
  | .inner => {x | x.val.1 1< rm P.M P.a}

theorem blockDomain_open (b : Region) : IsOpen (blockDomain P b) := by
  have hr : Continuous (fun x : Regular P => x.val.1 1) :=
    (angleProj 1).continuous.comp (continuous_fst.comp continuous_subtype_val)
  cases b
  · exact isOpen_lt continuous_const hr
  · exact (isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const)
  · exact isOpen_lt hr continuous_const

/-- Concrete witnesses that region III includes the whole negative-r
sphere and the regular zero-radius sphere off the excised equatorial ring. -/
def negativePoint (t r : ℝ) (hr : r< 0) (p : Sphere) : Regular P :=
  ⟨(angles t r,p),regular_of_radius_ne_zero P _ (ne_of_lt hr)⟩

theorem negativePoint_in_III (t r : ℝ) (hr : r< 0) (p : Sphere) :
    negativePoint P t r hr p∈blockDomain P .inner := by
  have hp := (C2KerrTarget.horizon_radius_positive P.M P.a P.hM P.ha P.hsub).1
  exact lt_trans hr hp

def zeroPoint (t : ℝ) (p : Sphere) (hp : (p:E3) 2≠0) : Regular P :=
  ⟨(angles t 0,p),(regular_at_radius_zero P t p).mpr hp⟩

theorem zeroPoint_in_III (t : ℝ) (p : Sphere) (hp : (p:E3) 2≠0) :
    zeroPoint P t p hp∈blockDomain P .inner :=
  (C2KerrTarget.horizon_radius_positive P.M P.a P.hM P.ha P.hsub).1

theorem block_delta_ne (b : Region) (x : Regular P) (hx : x∈blockDomain P b) :
    Delta P.M P.a (x.val.1 1)≠0 := by
  have ho := C2KerrTarget.horizon_radii_distinct P.M P.a P.hsub
  rw [Delta_factor P.M P.a _ P.hsub]
  cases b
  · exact mul_ne_zero (sub_ne_zero.mpr (ne_of_gt hx))
      (sub_ne_zero.mpr (ne_of_gt (lt_trans ho hx)))
  · exact mul_ne_zero (sub_ne_zero.mpr (ne_of_lt hx.2)) (sub_ne_zero.mpr (ne_of_gt hx.1))
  · exact mul_ne_zero (sub_ne_zero.mpr (ne_of_lt (lt_trans hx ho)))
      (sub_ne_zero.mpr (ne_of_lt hx))

theorem blocks_unique (b c : Region) (x : Regular P)
    (hb : x∈blockDomain P b) (hc : x∈blockDomain P c) : b=c := by
  have ho := C2KerrTarget.horizon_radii_distinct P.M P.a P.hsub
  cases b <;> cases c <;> try rfl
  all_goals simp (config := {congrConsts := false}) only [blockDomain,Set.mem_setOf_eq] at *; exfalso; linarith

@[simp] theorem block_change (ε : ℝ) (b : Region) (x : Regular P) :
    regularTransition P ε x∈blockDomain P b ↔ x∈blockDomain P b := by cases b <;> rfl
@[simp] theorem delta_change (ε : ℝ) (x : Regular P) :
    Delta P.M P.a ((regularTransition P ε x).val.1 1)=Delta P.M P.a (x.val.1 1) := rfl

/-- Actual coordinate maps form the additive action already present in
full-sphere time translation and axial rotation. -/
theorem change_add (ε δ : ℝ) (x : Regular P) :
    regularTransition P ε (regularTransition P δ x)=regularTransition P (ε+δ) x := by
  apply Subtype.ext
  apply Prod.ext
  · ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [regularTransition,C2KerrHorizonTransition.transition,angles] <;> ring
  · change sphereRotate (ε*2*azimuth P.M P.a (x.val.1 1))
      (sphereRotate (δ*2*azimuth P.M P.a (x.val.1 1)) x.val.2)=_
    rw [sphereRotate_comp]
    congr 1
    ring

@[simp] theorem change_zero (x : Regular P) : regularTransition P 0 x=x := by
  apply Subtype.ext
  simp (config := {congrConsts := false}) [regularTransition,C2KerrHorizonTransition.transition,angles,Null.angles_zero]
  apply Prod.ext
  · ext i; fin_cases i <;> rfl
  · rfl

def coordinateChange (i j : Chart) : Regular P → Regular P :=
  regularTransition P (potential j-potential i)

theorem coordinate_inverse (i j : Chart) (x : Regular P) :
    coordinateChange P j i (coordinateChange P i j x)=x := by
  unfold coordinateChange
  rw [change_add]
  convert change_zero P x using 1 <;> ring

/-- The actual point-map triple cocycle, valid on every legal overlap,
and algebraically also for the total extensions outside those overlaps. -/
theorem coordinate_cocycle (i j k : Chart) (x : Regular P) :
    coordinateChange P j k (coordinateChange P i j x)=coordinateChange P i k x := by
  unfold coordinateChange
  rw [change_add]
  congr 1
  ring

theorem change_continuousAt (ε : ℝ) (x : Regular P)
    (hD : Delta P.M P.a (x.val.1 1)≠0) : ContinuousAt (regularTransition P ε) x := by
  apply tendsto_subtype_rng.mpr
  exact (transition_smoothAt_regular P ε x.val hD).continuousAt.comp
    continuous_subtype_val.continuousAt

/-- Every declared cross-copy overlap is a genuine open partial
homeomorphism on E2 x WHOLE S2 with ONLY rhoSq=0 removed. -/
def blockPartial (b : Region) (i j : Chart) : OpenPartialHomeomorph (Regular P) (Regular P) where
  toFun := coordinateChange P i j
  invFun := coordinateChange P j i
  source := blockDomain P b
  target := blockDomain P b
  map_source' := fun x hx => (block_change P _ b x).mpr hx
  map_target' := fun x hx => (block_change P _ b x).mpr hx
  left_inv' := fun x hx => coordinate_inverse P i j x
  right_inv' := fun x hx => coordinate_inverse P j i x
  open_source := blockDomain_open P b
  open_target := blockDomain_open P b
  continuousOn_toFun := fun x hx => (change_continuousAt P _ x (block_delta_ne P b x hx)).continuousWithinAt
  continuousOn_invFun := fun x hx => (change_continuousAt P _ x (block_delta_ne P b x hx)).continuousWithinAt

/-- Legal cross-copy incidence has exactly ONE partner per radial region. -/
def Edge (b : Region) (i j : Chart) : Prop := j=other b i

theorem edge_reverse (b : Region) (i j : Chart) (h : Edge b i j) : Edge b j i := by
  subst j
  exact (other_involutive b i).symm

theorem composable_edges (b c : Region) (i j k : Chart) (x : Regular P)
    (hij : Edge b i j) (hjk : Edge c j k) (hb : x∈blockDomain P b)
    (hc : coordinateChange P i j x∈blockDomain P c) :
    b=c ∧ k=i ∧ coordinateChange P j k (coordinateChange P i j x)=x := by
  have hbc := blocks_unique P b c x hb ((block_change P _ c x).mp hc)
  subst c
  subst j
  have hki : k=i := Eq.trans hjk (other_involutive b i)
  rw [hki]
  exact ⟨rfl,rfl,coordinate_inverse P i (other b i) x⟩

/-- Global selection is used ONLY when Delta!=0; the open domains above
remain the normative exact overlap domains. -/
def classify (r : ℝ) : Region :=
  if rp P.M P.a< r then .exterior else if r< rm P.M P.a then .inner else .middle

theorem classify_mem (x : Regular P) (hD : Delta P.M P.a (x.val.1 1)≠0) :
    x∈blockDomain P (classify P (x.val.1 1)) := by
  have hn := roots_ne P x.val hD
  unfold classify
  split_ifs with he hi
  · exact he
  · exact hi
  · exact ⟨lt_of_le_of_ne (le_of_not_gt hi) hn.2.symm,
      lt_of_le_of_ne (le_of_not_gt he) hn.1⟩

@[simp] theorem classify_change (ε : ℝ) (x : Regular P) :
    classify P ((regularTransition P ε x).val.1 1)=classify P (x.val.1 1) := rfl

/-- The actual disjoint union of countably many REGULAR full-sphere EF charts. -/
abbrev Tagged := Chart × Regular P

def partner (t : Tagged P) : Tagged P :=
  if h : Delta P.M P.a (t.2.val.1 1)=0 then t else
    let b := classify P (t.2.val.1 1)
    (other b t.1,coordinateChange P t.1 (other b t.1) t.2)

/-- There is no hidden transitive identification of different same-family
copies. Every nonhorizon orbit is a pair; horizon points are singleton orbits. -/
theorem partner_involutive : Function.Involutive (partner P) := by
  rintro ⟨i,x⟩
  by_cases hD : Delta P.M P.a (x.val.1 1)=0
  · simp (config := {congrConsts := false}) [partner,hD]
  · simp (config := {congrConsts := false}) only [partner,hD,dif_neg,dite_false,ite_false,coordinateChange,delta_change,classify_change]
    rw [other_involutive]
    exact Prod.ext rfl (coordinate_inverse P i (other (classify P (x.val.1 1)) i) x)

def Identified (t u : Tagged P) : Prop := u=t ∨ u=partner P t

def identificationSetoid : Setoid (Tagged P) where
  r := Identified P
  iseqv := by
    refine ⟨fun t => Or.inl rfl,?_,?_⟩
    · intro t u h
      rcases h with h | h
      · exact Or.inl h.symm
      · subst u
        exact Or.inr (partner_involutive P t).symm
    · intro t u v htu huv
      rcases htu with rfl | rfl
      · exact huv
      · rcases huv with h | h
        · exact Or.inr h
        · exact Or.inl (h.trans (partner_involutive P t))

abbrev PrecornerQuotient := Quotient (identificationSetoid P)
def chartInto (i : Chart) (x : Regular P) : PrecornerQuotient P := Quotient.mk _ (i,x)

theorem same_chart_identification (i : Chart) (x y : Regular P)
    (h : Identified P (i,x) (i,y)) : x=y := by
  rcases h with h | h
  · exact (congrArg Prod.snd h).symm
  · by_cases hD : Delta P.M P.a (x.val.1 1)=0
    · simpa (config := {congrConsts := false}) [partner,hD] using (congrArg Prod.snd h).symm
    · have hi := congrArg (fun t : Tagged P => t.1.1) h
      simp (config := {congrConsts := false}) [partner,hD,other] at hi

theorem chartInto_continuous (i : Chart) : Continuous (chartInto P i) :=
  continuous_quot_mk.comp (continuous_const.prodMk continuous_id)

theorem chartInto_injective (i : Chart) : Function.Injective (chartInto P i) := by
  intro x y h
  exact same_chart_identification P i x y (Quotient.exact h)

/-- Coverage of THIS constructed pre-corner quotient, not maximal Kerr. -/
theorem chartInto_cover (z : PrecornerQuotient P) : ∃ i : Chart,∃ x : Regular P,chartInto P i x=z := by
  rcases Quotient.exists_rep z with ⟨⟨i,x⟩,rfl⟩
  exact ⟨i,x,rfl⟩

/-- Every legal edge identification is realized by the ACTUAL map. -/
theorem chartInto_edge (b : Region) (i : Chart) (x : Regular P) (hx : x∈blockDomain P b) :
    chartInto P i x=chartInto P (other b i) (coordinateChange P i (other b i) x) := by
  apply Quotient.sound
  right
  have hD := block_delta_ne P b x hx
  have hc : classify P (x.val.1 1)=b :=
    blocks_unique P _ _ x (classify_mem P x hD) hx
  simp (config := {congrConsts := false}) [partner,hD,hc]

end SixBirdsQGGR.Continuum.C2CarterRegularEF.Patches

end
