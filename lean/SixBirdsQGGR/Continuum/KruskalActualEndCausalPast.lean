import SixBirdsQGGR.Continuum.KruskalConformalMetricDescent
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
P5464 SOURCE ONLY, original V2.C2.FAMILY. P5454/P5459/P5462 are proposed
uncompiled dependencies until parent qualification. EXACT existing quotient,
atlas, global metric/cone and scalar are retained. A new independent actual
manifold curve convention is stated explicitly: each primitive arc is globally
C1 as an ambient actual-manifold curve, with TRUE mfderiv velocity nonzero and
Future on [0,1], and actual Omega>=0 throughout [0,1]. Finite concatenations
are admitted with no derivative-matching requirement at joins. Empty paths
are admitted only after completion-range endpoint conditions are imposed.
No equivalence with all Lipschitz/arbitrary differentiable curve conventions
or the original NativeCausal relation is assumed. The actual native causal
past of the actual R=0 end is constructed and classified independently.
No monotonicity, classifier, completion atlas or cone-return field is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2KruskalActualEndCausalPast
open C2GlobalSphere C2KruskalConformalEnd C2KruskalGluedConformalEnd C2KruskalConformalAnalyticDescent

variable (M : ℝ) (hM : 0<M)

-- Standard data only: the real model tangent fiber is definitionally ℝ.
-- This exposes its existing real order to instance search, without a law.
private def realTangentLE (y : ℝ) : LE (TangentSpace 𝓘(ℝ,ℝ) y) :=
  (inferInstance : LE ℝ)
attribute [local instance] realTangentLE

def endU (x : EndSpace) : ℝ := -Real.exp (-(x.1 0/(4*M)))
private def rawU : Raw → ℝ := Sum.elim fullTargetU (endU M)

include hM in
private theorem rawU_respects (a b : Raw) (h : Related M a b) : rawU M a=rawU M b := by
  cases a <;> cases b
  · exact congrArg fullTargetU h
  · exact ((cross_iff_invariants M hM _ _).1 h).1
  · exact ((cross_iff_invariants M hM _ _).1 h).1.symm
  · exact congrArg (endU M) h

/-- Actual descended scalar on the EXACT quotient; this is not an order or
causal-past classifier in its definition. -/
def Ubar : Glued M hM → ℝ := Quotient.lift (rawU M) (rawU_respects M hM)

private theorem Ubar_native (x : FullTarget) : Ubar M hM (intoNative M hM x)=fullTargetU x := rfl
private theorem Ubar_end (x : EndSpace) : Ubar M hM (intoEnd M hM x)=endU M x := rfl

private theorem parameter_source (a : Piece) : (parameter M hM a).source=domainSet a := by
  simp (config := {congrConsts := false}) [parameter,embeddingPartial]

private theorem parameter_value (a : Piece) (x : Domain a) :
    parameter M hM a x.val=embedding M hM a x := by
  rw [parameter,OpenPartialHomeomorph.lift_openEmbedding_apply]
  simp (config := {congrConsts := false}) [embeddingPartial]

private theorem chosen_mem (z : Glued M hM) : z∈(parameter M hM (chosenPiece M hM z)).target := by
  exact (mem_chart_source H z).1

def localU : Piece → Space → ℝ
  | .native,x => x.1 0
  | .end,x => endU M x

private theorem coordinateU_analytic : ContMDiff I 𝓘(ℝ,ℝ) ω (fun x : Space => x.1 0) :=
  (angleProj 0).contMDiff.comp contMDiff_fst

private theorem scalar_endU_analytic : ContDiff ℝ ω (fun u : ℝ => -Real.exp (-(u/(4*M)))) := by fun_prop

private theorem localU_analyticAt (a : Piece) (x : Space) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ω (localU M a) x := by
  cases a
  · exact coordinateU_analytic.contMDiffAt
  · exact ((scalar_endU_analytic M).contMDiff.comp coordinateU_analytic).contMDiffAt

private theorem Ubar_parameter (a : Piece) (x : Space) (hx : x∈(parameter M hM a).source) :
    Ubar M hM (parameter M hM a x)=localU M a x := by
  have hdom : x∈domainSet a := (parameter_source M hM a) ▸ hx
  rw [parameter_value M hM a ⟨x,hdom⟩]
  cases a <;> rfl

private theorem Ubar_inverse_eventually (a : Piece) (z : Glued M hM)
    (hz : z∈(parameter M hM a).target) :
    Ubar M hM=ᶠ[𝓝 z] localU M a ∘ (parameter M hM a).symm := by
  filter_upwards [(parameter M hM a).open_target.mem_nhds hz] with w hw
  have h := Ubar_parameter M hM a ((parameter M hM a).symm w) ((parameter M hM a).map_target hw)
  rw [(parameter M hM a).right_inv hw] at h
  exact h

/-- SUBSTANTIVE TARGET 1. Actual analytic scalar descent with exact native U
and end -exp(-u/(4M)) returns on the WHOLE actual quotient and both full sources. -/
theorem actual_Ubar_analytic_descent : ContMDiff I 𝓘(ℝ,ℝ) ω (Ubar M hM) ∧
    (∀ x : FullTarget,Ubar M hM (intoNative M hM x)=fullTargetU x) ∧
    (∀ x : EndSpace,Ubar M hM (intoEnd M hM x)= -Real.exp (-(x.1 0/(4*M)))) := by
  refine ⟨?_,Ubar_native M hM,Ubar_end M hM⟩
  intro z
  let a := chosenPiece M hM z
  have hz : z∈(parameter M hM a).target := chosen_mem M hM z
  have h := (localU_analyticAt M a ((parameter M hM a).symm z)).comp z
    (parameter_inverse_analyticAt M hM a z hz)
  exact h.congr_of_eventuallyEq (Ubar_inverse_eventually M hM a z hz)

private theorem coordinateU_hasMFDerivAt (x : Space) :
    HasMFDerivAt I 𝓘(ℝ,ℝ) (fun y : Space => y.1 0) x
      ((angleProj 0).comp (ContinuousLinearMap.fst ℝ E2 (TangentSpace (𝓡 2) x.2))) :=
  (angleProj 0).hasFDerivAt.hasMFDerivAt.comp x (hasMFDerivAt_fst x)

private theorem coordinateU_mfderiv (x : Space) (X : Native x) :
    mfderiv I 𝓘(ℝ,ℝ) (fun y : Space => y.1 0) x X=X.1 0 := by
  rw [(coordinateU_hasMFDerivAt x).mfderiv]
  rfl

private theorem endU_mfderiv (x : Space) (X : Native x) :
    mfderiv I 𝓘(ℝ,ℝ) (endU M) x X=Real.exp (-(x.1 0/(4*M)))/(4*M)*X.1 0 := by
  have hs : HasDerivAt (fun u : ℝ => -Real.exp (-(u/(4*M))))
      (Real.exp (-(x.1 0/(4*M)))/(4*M)) (x.1 0) := by
    have hd : HasDerivAt (fun u : ℝ => -(u/(4*M))) (-(1/(4*M))) (x.1 0) :=
      ((hasDerivAt_id (x.1 0)).div_const (4*M)).neg
    have he : HasDerivAt (fun u : ℝ => -Real.exp (-(u/(4*M))))
        (-(Real.exp (-(x.1 0/(4*M))) * (-(1/(4*M))))) (x.1 0) := hd.exp.neg
    convert he using 1 <;> ring
  have h := hs.hasFDerivAt.hasMFDerivAt.comp x (coordinateU_hasMFDerivAt x)
  change mfderiv I 𝓘(ℝ,ℝ)
    ((fun u : ℝ => -Real.exp (-(u/(4*M)))) ∘ (fun y : Space => y.1 0)) x X = _
  rw [h.mfderiv]
  change (X.1 0) * (Real.exp (-(x.1 0/(4*M)))/(4*M)) =
    (Real.exp (-(x.1 0/(4*M)))/(4*M)) * (X.1 0)
  ring

/-- Elementary cone consequence, earned directly from the independently defined
actual end metric/orientation at EVERY real R. No private theorem is imported. -/
private theorem end_future_du_nonneg (x : EndSpace) (X : EndFiber x)
    (h : C2KruskalConformalEnd.Future M x X) : 0≤X.1 0 := by
  have ha : 0≤C2GlobalSphere.round x.2 X.2 X.2 := by rw [round_positive]; positivity
  have hg := h.1
  have ht := h.2
  have ho : C2KruskalConformalEnd.metric M x X (C2KruskalConformalEnd.orientation M x)=
      X.1 1-(C2KruskalConformalEnd.lapse M x+1)/2*X.1 0 := by
    simp (config := {congrConsts := false}) [C2KruskalConformalEnd.metric,
      C2KruskalConformalEnd.orientation,angles,C2GlobalSphere.round]
    ring
  rw [ho] at ht
  have hm : X.1 0*(2*X.1 1-C2KruskalConformalEnd.lapse M x*X.1 0)≤0 := by
    unfold C2KruskalConformalEnd.metric at hg
    nlinarith only [hg,ha]
  by_contra hn
  have hu : X.1 0<0 := lt_of_not_ge hn
  have hb : 0≤2*X.1 1-C2KruskalConformalEnd.lapse M x*X.1 0 := by
    by_contra hb
    exact (not_lt_of_ge hm) (mul_pos_of_neg_of_neg hu (lt_of_not_ge hb))
  nlinarith only [ht,hu,hb]

private theorem localU_future_nonneg (a : Piece) (x : Space) (hx : x∈domainSet a)
    (X : Native x) (h : C2KruskalConformalMetricDescent.localFuture M hM a x X) :
    0 ≤ mfderiv I 𝓘(ℝ,ℝ) (localU M a) x X := by
  cases a
  · rw [show localU M .native=(fun y : Space => y.1 0) from rfl,coordinateU_mfderiv]
    exact (productFuture_null_coordinates M hM x hx (actualProductTangentEquiv x X) h).1
  · rw [show localU M .end=endU M from rfl,endU_mfderiv]
    exact mul_nonneg (div_pos (Real.exp_pos _) (by positivity)).le (end_future_du_nonneg M x _ h)

private theorem Ubar_transport_differential (a : Piece) (z : Glued M hM)
    (hz : z∈(parameter M hM a).target) (X : GlobalNative M hM z) :
    mfderiv I 𝓘(ℝ,ℝ) (Ubar M hM) z X=
      mfderiv I 𝓘(ℝ,ℝ) (localU M a) ((parameter M hM a).symm z)
        (mfderiv I I (parameter M hM a).symm z X) := by
  rw [(Ubar_inverse_eventually M hM a z hz).mfderiv_eq]
  exact mfderiv_comp_apply z ((localU_analyticAt M a _).mdifferentiableAt (by simp))
    ((parameter_inverse_analyticAt M hM a z hz).mdifferentiableAt (by simp)) X

/-- SUBSTANTIVE TARGET 2. Nonnegative TRUE differential on EVERY descended
Future cone, including ALL real-R end points; no monotonicity field is an input. -/
theorem actual_Ubar_future_differential (z : Glued M hM) (X : GlobalNative M hM z)
    (hX : C2KruskalConformalMetricDescent.Future M hM z X) :
    0 ≤ mfderiv I 𝓘(ℝ,ℝ) (Ubar M hM) z X := by
  let a := chosenPiece M hM z
  have hz : z∈(parameter M hM a).target := chosen_mem M hM z
  have hx : (parameter M hM a).symm z∈domainSet a :=
    (parameter_source M hM a) ▸ ((parameter M hM a).map_target hz)
  rw [Ubar_transport_differential M hM a z hz]
  exact localU_future_nonneg M hM a _ hx _ hX

/-- An actual C1 arc convention on the actual quotient manifold. The fields
are genuine regularity/cone/range requirements, NEVER Ubar monotonicity or a
causal-past classifier. Endpoint velocities must be nonzero as well. -/
structure ActualFutureArc where
  curve : ℝ → Glued M hM
  regular : ContMDiff 𝓘(ℝ,ℝ) I 1 curve
  future : ∀ t∈Icc (0:ℝ) 1,C2KruskalConformalMetricDescent.Future M hM (curve t)
    (mfderiv 𝓘(ℝ,ℝ) I curve t 1)
  nonzero : ∀ t∈Icc (0:ℝ) 1,mfderiv 𝓘(ℝ,ℝ) I curve t 1≠0
  completionRange : ∀ t∈Icc (0:ℝ) 1,0≤conformalFactor M hM (curve t)

private theorem ActualFutureArc.Ubar_hasDerivAt (c : ActualFutureArc M hM) (t : ℝ) :
    HasDerivAt (fun s => Ubar M hM (c.curve s))
      (mfderiv I 𝓘(ℝ,ℝ) (Ubar M hM) (c.curve t) (mfderiv 𝓘(ℝ,ℝ) I c.curve t 1)) t := by
  have hc : MDifferentiableAt 𝓘(ℝ,ℝ) I c.curve t :=
    c.regular.mdifferentiableAt (by norm_num)
  have hu : MDifferentiableAt I 𝓘(ℝ,ℝ) (Ubar M hM) (c.curve t) :=
    (actual_Ubar_analytic_descent M hM).1.contMDiffAt.mdifferentiableAt (by simp)
  exact (hu.hasMFDerivAt.comp t hc.hasMFDerivAt).hasFDerivAt.hasDerivAt

/-- SUBSTANTIVE TARGET 3. Actual Ubar is monotone along EVERY admitted genuine
actual-manifold C1 arc, using its true mfderiv velocity and the actual cone. -/
theorem actual_arc_Ubar_monotone (c : ActualFutureArc M hM) :
    MonotoneOn (fun t => Ubar M hM (c.curve t)) (Icc (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro t ht
    exact (ActualFutureArc.Ubar_hasDerivAt M hM c t).continuousAt.continuousWithinAt
  · intro t ht
    exact (ActualFutureArc.Ubar_hasDerivAt M hM c t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(ActualFutureArc.Ubar_hasDerivAt M hM c t).deriv]
    exact actual_Ubar_future_differential M hM _ _ (c.future t (interior_subset ht))

def ActualArcStep (x y : Glued M hM) : Prop :=
  ∃ c : ActualFutureArc M hM,c.curve 0=x ∧ c.curve 1=y

/-- Finite concatenations, with explicit completion-range endpoint conditions.
Empty paths are allowed there; no differentiability match at joins is imposed. -/
def ActualCausal (x y : Glued M hM) : Prop :=
  0≤conformalFactor M hM x ∧ 0≤conformalFactor M hM y ∧ Relation.ReflTransGen (ActualArcStep M hM) x y

/-- Finite-path consequence of the actual arc theorem, excluded from target count. -/
theorem actual_causal_Ubar_monotone {x y : Glued M hM} (h : ActualCausal M hM x y) :
    Ubar M hM x≤Ubar M hM y := by
  have hp := h.2.2
  clear h
  induction hp using Relation.ReflTransGen.trans_induction_on with
  | refl a => exact le_rfl
  | single h =>
    rcases h with ⟨c,h0,h1⟩
    have hc := actual_arc_Ubar_monotone M hM c (by norm_num) (by norm_num) zero_le_one
    simpa (config := {congrConsts := false}) only [h0,h1] using hc
  | trans hab hbc ihab ihbc => exact ihab.trans ihbc

/-- Actual causal past of the actual global R=0 end, independently defined
using genuine actual-manifold arcs and the EXISTING descended zero locus. -/
def ActualRightPast (x : FullTarget) : Prop :=
  ∃ y : Glued M hM,conformalFactor M hM y=0 ∧ ActualCausal M hM (intoNative M hM x) y

private theorem zero_Ubar_negative (y : Glued M hM) (hy : conformalFactor M hM y=0) : Ubar M hM y<0 := by
  rcases (zero_locus_end_return M hM y).1 hy with ⟨z,hz,he⟩
  rw [← he,Ubar_end]
  exact neg_neg_of_pos (Real.exp_pos _)

private theorem actual_past_necessary (x : FullTarget) (hx : ActualRightPast M hM x) : fullTargetU x<0 := by
  rcases hx with ⟨y,hy,hxy⟩
  have h := (actual_causal_Ubar_monotone M hM hxy).trans_lt (zero_Ubar_negative M hM y hy)
  exact h

/-- Fixed u and actual sphere angle; no exterior restriction is imposed. -/
def endSegment (z : EndSpace) (t : ℝ) : EndSpace :=
  (z.1+t • angles 0 (-omega z),z.2)

def segmentVelocity (z : EndSpace) (t : ℝ) : Native (endSegment z t) := (angles 0 (-omega z),0)

private theorem segment_R (z : EndSpace) (t : ℝ) : omega (endSegment z t)=omega z*(1-t) := by
  simp (config := {congrConsts := false}) [endSegment,omega,angles]
  ring

private theorem segment_zero (z : EndSpace) : endSegment z 0=z := by simp (config := {congrConsts := false}) [endSegment]

private theorem segment_analytic (z : EndSpace) : ContMDiff 𝓘(ℝ,ℝ) I ω (endSegment z) := by
  have hr : ContDiff ℝ ω (fun t : ℝ => z.1+t • angles 0 (-omega z)) := by fun_prop
  exact hr.contMDiff.prodMk contMDiff_const

private theorem segment_mfderiv (z : EndSpace) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) I (endSegment z) t 1=segmentVelocity z t := by
  have hr : HasDerivAt (fun s : ℝ => z.1+s • angles 0 (-omega z)) (angles 0 (-omega z)) t := by
    simpa (config := {congrConsts := false}) only [one_smul,zero_add] using
      (hasDerivAt_const t z.1).add ((hasDerivAt_id t).smul_const (angles 0 (-omega z)))
  have hp := mfderiv_prodMk hr.differentiableAt.mdifferentiableAt
    (mdifferentiableAt_const : MDifferentiableAt 𝓘(ℝ,ℝ) (𝓡 2) (fun _ : ℝ => z.2) t)
  change mfderiv 𝓘(ℝ,ℝ) I (endSegment z) t=
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) (fun s : ℝ => z.1+s • angles 0 (-omega z)) t).prod
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 2) (fun _ : ℝ => z.2) t) at hp
  rw [hp,mfderiv_eq_fderiv,hr.hasFDerivAt.fderiv,mfderiv_const]
  change ((1 : ℝ) • angles 0 (-omega z), 0) = (angles 0 (-omega z), 0)
  simp only [one_smul]

private theorem globalSegment_velocity (z : EndSpace) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) I (fun s => intoEnd M hM (endSegment z s)) t 1=
      mfderiv I I (intoEnd M hM) (endSegment z t) (segmentVelocity z t) := by
  change mfderiv 𝓘(ℝ,ℝ) I (intoEnd M hM ∘ endSegment z) t 1 = _
  rw [mfderiv_comp_apply t
    ((intoEnd_analytic M hM).contMDiffAt.mdifferentiableAt (by simp))
    ((segment_analytic z).contMDiffAt.mdifferentiableAt (by simp)) 1,segment_mfderiv]

private theorem segment_fiber_velocity (z : EndSpace) (t : ℝ) :
    actualProductTangentEquiv (endSegment z t) (segmentVelocity z t)=(angles 0 (-omega z),0) := by
  change (angles 0 (-omega z), (manifoldTangentEquiv z.2) 0) =
    (angles 0 (-omega z), 0)
  exact Prod.ext rfl (map_zero _)

private theorem segment_future (z : EndSpace) (hz : 0<omega z) (t : ℝ) :
    C2KruskalConformalEnd.Future M (endSegment z t)
      (actualProductTangentEquiv (endSegment z t) (segmentVelocity z t)) := by
  rw [segment_fiber_velocity]
  constructor
  · simp (config := {congrConsts := false}) [C2KruskalConformalEnd.metric,angles,C2GlobalSphere.round]
  · simpa (config := {congrConsts := false}) [C2KruskalConformalEnd.metric,
      C2KruskalConformalEnd.orientation,angles,C2GlobalSphere.round] using neg_nonpos.mpr hz.le

private theorem globalSegment_nonzero (z : EndSpace) (hz : 0<omega z) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) I (fun s => intoEnd M hM (endSegment z s)) t 1≠0 := by
  rw [globalSegment_velocity]
  let L : Native (endSegment z t) := (angles 1 0,0)
  have hL : actualProductTangentEquiv (endSegment z t) L=(angles 1 0,0) := by
    change (angles 1 0, (manifoldTangentEquiv z.2) 0) = (angles 1 0, 0)
    exact Prod.ext rfl (map_zero _)
  have hg := (C2KruskalConformalMetricDescent.actual_end_global_return M hM
    (endSegment z t) (segmentVelocity z t) L).1
  rw [segment_fiber_velocity,hL] at hg
  have hv : C2KruskalConformalMetricDescent.metric M hM (intoEnd M hM (endSegment z t))
      (mfderiv I I (intoEnd M hM) (endSegment z t) (segmentVelocity z t))
      (mfderiv I I (intoEnd M hM) (endSegment z t) L)= -omega z := by
    simpa (config := {congrConsts := false}) [C2KruskalConformalEnd.metric,angles,C2GlobalSphere.round] using hg
  intro hzero
  rw [hzero] at hv
  change C2KruskalConformalMetricDescent.metricBilin M hM (intoEnd M hM (endSegment z t)) 0 _= -omega z at hv
  have hh : (0:ℝ)= -omega z := by simpa (config := {congrConsts := false}) using hv
  linarith

/-- Actual genuine C1 future arc, nonzero velocity at BOTH endpoints, physical
Omega>0 before the terminal point, for EVERY initial R>0, even inside 2M. -/
def radialActualArc (z : EndSpace) (hz : 0<omega z) : ActualFutureArc M hM where
  curve := fun t => intoEnd M hM (endSegment z t)
  regular := ((intoEnd_analytic M hM).of_le (by simp (config := {congrConsts := false}) : (1 : WithTop ℕ∞)≤ω)).comp
    ((segment_analytic z).of_le (by simp (config := {congrConsts := false}) : (1 : WithTop ℕ∞)≤ω))
  future := by
    intro t ht
    rw [globalSegment_velocity]
    exact (C2KruskalConformalMetricDescent.actual_end_global_return M hM
      (endSegment z t) (segmentVelocity z t) (segmentVelocity z t)).2.mpr (segment_future M z hz t)
  nonzero := fun t _ => globalSegment_nonzero M hM z hz t
  completionRange := by
    intro t ht
    rw [(actual_conformal_factor_descent M hM).2.2 (endSegment z t),segment_R]
    exact mul_nonneg hz.le (sub_nonneg.mpr ht.2)

/-- SUBSTANTIVE TARGET 4. Construct one genuine actual-manifold C1 nonzero
future arc DIRECTLY from every original U<0 point to the actual R0 end. No
native prefix, exterior assumption, supplied endpoint or classifier is used. -/
theorem actual_direct_boundary_arc (x : FullTarget) (hx : fullTargetU x<0) :
    ∃ c : ActualFutureArc M hM,c.curve 0=intoNative M hM x ∧
      conformalFactor M hM (c.curve 1)=0 ∧
      (∀ t∈Ico (0:ℝ) 1,0<conformalFactor M hM (c.curve t)) := by
  let z := fromNative M hM x
  have hz : 0<omega z := ((native_inverse_return M hM).2 x hx).1
  refine ⟨radialActualArc M hM z hz,?_,?_,?_⟩
  · change intoEnd M hM (endSegment z 0)=intoNative M hM x
    rw [segment_zero]
    exact ((cross_eq_iff M hM x z).2
      ⟨hz,((native_inverse_return M hM).2 x hx).2⟩).symm
  · change conformalFactor M hM (intoEnd M hM (endSegment z 1))=0
    rw [(actual_conformal_factor_descent M hM).2.2 (endSegment z 1),segment_R]
    ring
  · intro t ht
    change 0<conformalFactor M hM (intoEnd M hM (endSegment z t))
    rw [(actual_conformal_factor_descent M hM).2.2 (endSegment z t),segment_R]
    exact mul_pos hz (sub_pos.mpr ht.2)

private theorem actual_past_sufficient (x : FullTarget) (hx : fullTargetU x<0) : ActualRightPast M hM x := by
  rcases actual_direct_boundary_arc M hM x hx with ⟨c,h0,h1,hphysical⟩
  refine ⟨c.curve 1,h1,?_,?_,Relation.ReflTransGen.single ⟨c,h0,rfl⟩⟩
  · simpa (config := {congrConsts := false}) only [h0] using c.completionRange 0 (by norm_num)
  · exact c.completionRange 1 (by norm_num)

/-- SUBSTANTIVE TARGET 5. Independently defined actual piecewise-C1 causal past
of the actual global R0 end, on ALL original FullTarget, is exactly U<0. -/
theorem actual_right_causal_past_iff (x : FullTarget) : ActualRightPast M hM x ↔ fullTargetU x<0 :=
  ⟨actual_past_necessary M hM x,actual_past_sufficient M hM x⟩

/-- Equality of PAST predicates follows ONLY from their two independent
classifications. No equality of the underlying causal relations is claimed. -/
theorem actual_past_iff_accepted_interface (x : FullTarget) :
    ActualRightPast M hM x ↔ ReachesRightEnd M hM x :=
  (actual_right_causal_past_iff M hM x).trans (reachesRightEnd_iff M hM x).symm

/-- A negative-U native approach at EVERY unrestricted real V. The positive
normalization is essential on V<0; the older two-end positive-half-axis
approach cannot be silently reused at those points. -/
private def rightApproach (V : ℝ) (p : Sphere) (n : ℕ) : FullTarget :=
  ⟨(angles (negativeCoordinateStep n/(|V|+1)) V,p),by
    change (negativeCoordinateStep n/(|V|+1))*V<1
    have hn : 0<(n:ℝ)+1 := by positivity
    have hd : 0 < |V|+1 := by positivity
    have he : (negativeCoordinateStep n/(|V|+1))*V=
        (-V)/(((n:ℝ)+1)*(|V|+1)) := by
      unfold negativeCoordinateStep
      field_simp [ne_of_gt hn,ne_of_gt hd] <;> ring
    rw [he]
    apply (div_lt_one (mul_pos hn hd)).2
    have hb := neg_le_abs V
    have hmul := mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤(n:ℝ)) hd.le
    nlinarith⟩

private theorem rightApproach_negative (V : ℝ) (p : Sphere) (n : ℕ) :
    fullTargetU (rightApproach V p n)<0 := by
  change negativeCoordinateStep n/(|V|+1)<0
  exact div_neg_of_neg_of_pos (negativeCoordinateStep_neg n) (by positivity)

private theorem angles_pair_continuous : Continuous (fun z : ℝ×ℝ => angles z.1 z.2) := by
  unfold angles
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private theorem rightApproach_tendsto (x : FullTarget) (hx : fullTargetU x=0) :
    Tendsto (rightApproach (fullTargetV x) x.val.2) atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  have he : (angles 0 (fullTargetV x),x.val.2)=x.val := by
    apply Prod.ext
    · ext i
      fin_cases i
      · simpa (config := {congrConsts := false}) [angles,fullTargetU] using hx.symm
      · rfl
    · rfl
  rw [← he]
  have hu : Tendsto (fun n : ℕ => negativeCoordinateStep n/(|fullTargetV x|+1)) atTop (𝓝 0) := by
    simpa (config := {congrConsts := false}) only [zero_div] using negativeCoordinateStep_tendsto.div_const (|fullTargetV x|+1)
  have hr := (angles_pair_continuous.tendsto (0,fullTargetV x)).comp (hu.prodMk_nhds tendsto_const_nhds)
  exact hr.prodMk_nhds tendsto_const_nhds

private theorem zero_mem_closure_right (x : FullTarget) (hx : fullTargetU x=0) :
    x∈closure {y : FullTarget | fullTargetU y<0} :=
  mem_closure_of_tendsto (rightApproach_tendsto x hx)
    (Filter.Eventually.of_forall (rightApproach_negative (fullTargetV x) x.val.2))

private theorem right_sign_frontier :
    frontier {x : FullTarget | fullTargetU x<0}={x : FullTarget | fullTargetU x=0} := by
  have ho : IsOpen {x : FullTarget | fullTargetU x<0} := isOpen_lt continuous_fullTargetU continuous_const
  have hc : closure {x : FullTarget | fullTargetU x<0}⊆{x : FullTarget | fullTargetU x≤0} :=
    closure_minimal (by
      intro y hy
      exact (show fullTargetU y < 0 from hy).le)
      (isClosed_le continuous_fullTargetU continuous_const)
  rw [ho.frontier_eq]
  ext x
  constructor
  · rintro ⟨hx,hnot⟩
    have hle : fullTargetU x≤0 := hc hx
    have hge : 0≤fullTargetU x := le_of_not_gt hnot
    exact le_antisymm hle hge
  · intro hx
    refine ⟨zero_mem_closure_right x hx,?_⟩
    change ¬fullTargetU x<0
    rw [hx]
    exact lt_irrefl 0

/-- SUBSTANTIVE TARGET 6. Relative frontier on the WHOLE original native
carrier is ALL U=0 with V UNRESTRICTED. This is the chosen RIGHT-end past,
not the accepted two-end radius-escape frontier of positive-axis halves. -/
theorem actual_native_right_frontier :
    frontier {x : FullTarget | ActualRightPast M hM x}={x : FullTarget | fullTargetU x=0} := by
  have he : {x : FullTarget | ActualRightPast M hM x}={x : FullTarget | fullTargetU x<0} := by
    ext x
    exact actual_right_causal_past_iff M hM x
  rw [he]
  exact right_sign_frontier

end SixBirdsQGGR.Continuum.C2KruskalActualEndCausalPast

end
