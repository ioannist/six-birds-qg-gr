import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.ActualCurvatureVariation
import SixBirdsQGGR.Continuum.ActualCausalObservationReturn
import SixBirdsQGGR.Continuum.LocalGeodesicEndpoint
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-!
P6651 source construction. ROOT alone compiles and qualifies this proposal.
The path interval is literally [0,1]. The fixed iterate N is selected once
from an earned global Lipschitz constant, before varying the initial state.
No derivative of a selected solution is an admission in this development.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter Function MeasureTheory
open scoped Topology ContDiff NNReal Nat Manifold

namespace SixBirdsQGGR.Continuum.P6651

section Superposition
variable {S E F : Type*} [TopologicalSpace S] [CompactSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual pointwise superposition, with the ordinary supremum norm. -/
def superpose (f : E → F) (hf : Continuous f) (u : C(S,E)) : C(S,F) :=
  ⟨fun t => f (u t), hf.comp u.continuous⟩

@[simp] theorem superpose_apply (f : E → F) (hf : Continuous f)
    (u : C(S,E)) (t : S) : superpose f hf u t = f (u t) := rfl

/-- The multiplication operator by a continuous, genuinely operator-valued path. -/
def pathOperator (A : C(S,E →L[ℝ] F)) : C(S,E) →L[ℝ] C(S,F) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun t => A t (u t), A.continuous.clm_apply u.continuous⟩
      map_add' := by intro u v; ext t; simp
      map_smul' := by intro a u; ext t; simp }
    ‖A‖ (by
      intro u
      change ‖(⟨fun t => A t (u t), A.continuous.clm_apply u.continuous⟩ : C(S,F))‖ ≤ ‖A‖ * ‖u‖
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg u))).2
      intro t
      exact (A t).le_opNorm (u t) |>.trans
        (mul_le_mul (ContinuousMap.norm_coe_le_norm A t)
          (ContinuousMap.norm_coe_le_norm u t) (norm_nonneg _) (norm_nonneg _)))

@[simp] theorem pathOperator_apply (A : C(S,E →L[ℝ] F)) (u : C(S,E)) (t : S) :
    pathOperator A u t = A t (u t) := rfl

theorem pathOperator_norm_le (A : C(S,E →L[ℝ] F)) : ‖pathOperator A‖ ≤ ‖A‖ := by
  apply (pathOperator A).opNorm_le_bound (norm_nonneg A)
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg u))).2
  intro t
  exact (A t).le_opNorm (u t) |>.trans
    (mul_le_mul (ContinuousMap.norm_coe_le_norm A t)
      (ContinuousMap.norm_coe_le_norm u t) (norm_nonneg _) (norm_nonneg _))

/-- Pointwise operator assembly is itself a bounded linear operation. -/
def operatorAssembly : C(S,E →L[ℝ] F) →L[ℝ] (C(S,E) →L[ℝ] C(S,F)) :=
  LinearMap.mkContinuous
    { toFun := fun A : C(S,E →L[ℝ] F) => (pathOperator A : C(S,E) →L[ℝ] C(S,F))
      map_add' := by intro A B; apply ContinuousLinearMap.ext; intro u; ext t; simp
      map_smul' := by intro a A; apply ContinuousLinearMap.ext; intro u; ext t; simp }
    1 (by intro A; simpa using pathOperator_norm_le A)

theorem superpose_lipschitz (f : E → F) (hf : Continuous f)
    (K : ℝ≥0) (hK : LipschitzWith K f) :
    LipschitzWith K (superpose (S := S) f hf) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  apply (ContinuousMap.dist_le (mul_nonneg K.coe_nonneg (dist_nonneg))).2
  intro t
  exact (hK.dist_le_mul (u t) (v t)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist t) K.coe_nonneg)

/-- Uniform Taylor remainder earned by the ordinary mean-value theorem. -/
theorem taylor_remainder (f : E → F) (D : E → E →L[ℝ] F)
    (hD : ∀ x, HasFDerivAt f (D x) x) (M : ℝ≥0)
    (hM : LipschitzWith M D) (x y : E) :
    ‖f y - f x - D x (y-x)‖ ≤ (M : ℝ)*‖y-x‖^2 := by
  have hb : ∀ z ∈ Metric.closedBall x ‖y-x‖,
      ‖D z-D x‖ ≤ (M : ℝ)*‖y-x‖ := by
    intro z hz
    calc
      ‖D z-D x‖ = dist (D z) (D x) := (dist_eq_norm _ _).symm
      _ ≤ (M : ℝ)*dist z x := hM.dist_le_mul z x
      _ ≤ (M : ℝ)*‖y-x‖ := mul_le_mul_of_nonneg_left hz M.coe_nonneg
  have h := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (x := x) (y := y)
    (fun z _ => (hD z).hasFDerivWithinAt) hb
    (by simp) (by simpa [Metric.mem_closedBall, dist_eq_norm])
  simpa [pow_two, mul_assoc] using h

theorem superpose_remainder (f : E → F) (hf : Continuous f)
    (D : E → E →L[ℝ] F) (hDcont : Continuous D)
    (hD : ∀ x, HasFDerivAt f (D x) x) (M : ℝ≥0) (hM : LipschitzWith M D)
    (u v : C(S,E)) :
    ‖superpose f hf v-superpose f hf u-
      pathOperator (superpose D hDcont u) (v-u)‖ ≤ (M : ℝ)*‖v-u‖^2 := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  exact (taylor_remainder f D hD M hM (u t) (v t)).trans (by
    gcongr
    exact ContinuousMap.norm_coe_le_norm (v-u) t)

/-- The Frechet derivative is proved by a uniform quadratic remainder; no
pointwise differentiation under a supremum is assumed. -/
theorem superpose_hasFDerivAt (f : E → F) (hf : Continuous f)
    (D : E → E →L[ℝ] F) (hDcont : Continuous D)
    (hD : ∀ x, HasFDerivAt f (D x) x) (M : ℝ≥0) (hM : LipschitzWith M D)
    (u : C(S,E)) :
    HasFDerivAt (superpose f hf) (pathOperator (superpose D hDcont u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hd : 0 < c/((M : ℝ)+1) := div_pos hc (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : C(S,E)) hd] with h hh
  have hhn : ‖h‖ < c/((M : ℝ)+1) := by simpa [dist_eq_norm] using hh
  have hsmall : (M : ℝ)*‖h‖ ≤ c := by
    have := (lt_div_iff₀ (show 0 < (M : ℝ)+1 by positivity)).1 hhn
    nlinarith [norm_nonneg h, M.coe_nonneg]
  have hr := superpose_remainder f hf D hDcont hD M hM u (u+h)
  have hsub : u+h-u=h := by abel
  rw [hsub] at hr
  exact hr.trans (by nlinarith [norm_nonneg h])

theorem superpose_C1 (f : E → F) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ContDiff ℝ 1 (superpose (S := S) f hf.continuous) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  obtain ⟨M,hM⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) hd (by simp)
  refine contDiff_one_iff_hasFDerivAt.2 ⟨
    fun u => (operatorAssembly (S := S) (E := E) (F := F)) (superpose (fderiv ℝ f) hd.continuous u), ?_, ?_⟩
  · exact (operatorAssembly (S := S) (E := E) (F := F)).continuous.comp
      (superpose_lipschitz _ hd.continuous M hM).continuous
  · intro u
    exact superpose_hasFDerivAt f hf.continuous _ hd.continuous
      (fun x => (hf.differentiable (by simp) x).hasFDerivAt) M hM u

/-- Genuine C² Nemytskii law for a compactly supported smooth finite-source
vector field. Compact support is used only to earn global derivative budgets. -/
theorem superpose_C2 (f : E → F) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ContDiff ℝ 2 (superpose (S := S) f hf.continuous) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  obtain ⟨M,hM⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) hd (by simp)
  apply (contDiff_succ_iff_hasFDerivAt (n := 1)).2
  refine ⟨fun u => (operatorAssembly (S := S) (E := E) (F := F)) (superpose (fderiv ℝ f) hd.continuous u), ?_, ?_⟩
  · exact (operatorAssembly (S := S) (E := E) (F := F)).contDiff.comp (superpose_C1 _ hd (hc.fderiv ℝ))
  · intro u
    exact superpose_hasFDerivAt f hf.continuous _ hd.continuous
      (fun x => (hf.differentiable (by simp) x).hasFDerivAt) M hM u
end Superposition

section ParametricContraction
variable {A Y : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- IFT applied to an actually contracting family. Its invertibility input is
earned by the Neumann-series theorem, rather than supplied in a flow record. -/
theorem contraction_fixedPoint_C2 (P : A × Y → Y) (hP : ContDiff ℝ 2 P)
    (K : ℝ≥0) (hK : ∀ a, ContractingWith K (fun y => P (a,y))) :
    ContDiff ℝ 2 (fun a => (hK a).fixedPoint (fun y => P (a,y))) := by
  rw [contDiff_iff_contDiffAt]
  intro a
  let b := (hK a).fixedPoint (fun y => P (a,y))
  let H : A × Y → Y := fun z => z.2-P z
  have hH : ContDiff ℝ 2 H := contDiff_snd.sub hP
  have hHd := (hH.differentiable (by norm_num) (a,b)).hasFDerivAt
  let D := fderiv ℝ (fun y => P (a,y)) b
  have hDnorm : ‖D‖ < 1 :=
    (norm_fderiv_le_of_lipschitz ℝ (hK a).2).trans_lt (hK a).1
  have hpartial : (fderiv ℝ H (a,b)).comp (ContinuousLinearMap.inr ℝ A Y) =
      ContinuousLinearMap.id ℝ Y-D := by
    have hPa : DifferentiableAt ℝ (fun y => P (a,y)) b :=
      (hP.differentiable (by norm_num) (a,b)).comp b
        ((hasFDerivAt_prodMk_right a b).differentiableAt)
    exact (hHd.comp b (hasFDerivAt_prodMk_right a b)).unique
      ((hasFDerivAt_id b).sub hPa.hasFDerivAt)
  have hi : IsContDiffImplicitAt 2 H (fderiv ℝ H (a,b)) (a,b) := by
    refine ⟨hHd,hH.contDiffAt,?_,by norm_num⟩
    rw [hpartial]
    exact ContinuousLinearMap.isUnit_iff_bijective.1
      (isUnit_one_sub_of_norm_lt_one hDnorm)
  have hzero : H (a,b)=0 := by
    exact sub_eq_zero.2 (hK a).fixedPoint_isFixedPt.eq.symm
  apply hi.contDiffAt_implicitFunction.congr_of_eventuallyEq
  filter_upwards [hi.apply_implicitFunction] with a' ha'
  have hp : IsFixedPt (fun y => P (a',y)) (hi.implicitFunction a') := by
    have hz : hi.implicitFunction a'-P (a',hi.implicitFunction a')=0 := ha'.trans hzero
    exact (sub_eq_zero.1 hz).symm
  exact ((hK a').fixedPoint_unique hp).symm
end ParametricContraction

abbrev Time := Icc (0 : ℝ) 1
def tzero : Time := ⟨0, by constructor <;> norm_num⟩
def tone : Time := ⟨1, by constructor <;> norm_num⟩
instance : Nonempty Time := ⟨tzero⟩

section Paths
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def extend (u : C(Time,Y)) (t : ℝ) : Y := u (projIcc 0 1 (by norm_num) t)

theorem continuous_extend (u : C(Time,Y)) : Continuous (extend u) :=
  u.continuous.comp continuous_projIcc

@[simp] theorem extend_on (u : C(Time,Y)) (t : Time) : extend u t = u t := by
  simp [extend, projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) t.property]

def primitivePath (u : C(Time,Y)) : C(Time,Y) :=
  ⟨fun t => ∫ s in (0 : ℝ)..t.val, extend u s,
    (intervalIntegral.differentiable_integral_of_continuous
      (continuous_extend u)).continuous.comp continuous_subtype_val⟩

theorem primitivePath_norm (u : C(Time,Y)) : ‖primitivePath u‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  calc
    ‖primitivePath u t‖ ≤ ‖u‖*|t.val-0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ =>
        ContinuousMap.norm_coe_le_norm u _)
    _ ≤ ‖u‖ := by
      rw [sub_zero, abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_right (norm_nonneg _) t.property.2

/-- Integration of the actual continuous path, as a CLM. All integrability
inputs follow from continuity on the compact interval. -/
def primitive : C(Time,Y) →L[ℝ] C(Time,Y) :=
  LinearMap.mkContinuous
    { toFun := primitivePath
      map_add' := by
        intro u v
        ext t
        exact intervalIntegral.integral_add
          ((continuous_extend u).intervalIntegrable _ _)
          ((continuous_extend v).intervalIntegrable _ _)
      map_smul' := by intro a u; ext t; exact intervalIntegral.integral_smul a _ }
    1 (by intro u; simpa using primitivePath_norm u)

@[simp] theorem primitive_apply (u : C(Time,Y)) (t : Time) :
    primitive u t = ∫ s in (0 : ℝ)..t.val, extend u s := rfl

def picard (f : Y → Y) (hf : Continuous f) (x : Y) (u : C(Time,Y)) : C(Time,Y) :=
  ContinuousLinearMap.const ℝ Time x+primitive (superpose f hf u)

@[simp] theorem picard_apply (f : Y → Y) (hf : Continuous f)
    (x : Y) (u : C(Time,Y)) (t : Time) :
    picard f hf x u t = x+∫ s in (0 : ℝ)..t.val, f (extend u s) := rfl

theorem picard_joint_C2 (f : Y → Y) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ContDiff ℝ 2 (fun z : Y × C(Time,Y) => picard f hf.continuous z.1 z.2) := by
  exact ((ContinuousLinearMap.const ℝ Time).contDiff.comp contDiff_fst).add
    (primitive.contDiff.comp ((superpose_C2 f hf hc).comp contDiff_snd))

def picardIter (f : Y → Y) (hf : Continuous f) (n : ℕ)
    (z : Y × C(Time,Y)) : C(Time,Y) := (picard f hf z.1)^[n] z.2

theorem picardIter_joint_C2 (f : Y → Y) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (n : ℕ) : ContDiff ℝ 2 (picardIter f hf.continuous n) := by
  induction n with
  | zero => exact contDiff_snd
  | succ n hn =>
    change ContDiff ℝ 2 (fun z : Y × C(Time,Y) =>
      (picard f hf.continuous z.1)^[n+1] z.2)
    simpa [picardIter, iterate_succ_apply', Function.comp_def] using
      (picard_joint_C2 f hf hc).comp (contDiff_fst.prodMk hn)

/-- The Volterra factorial bound on the full Banach path space. This is the
same independent estimate used by mathlib's Picard-Lindelof proof; here no
nonlinear Lipschitz-path subtype is used as the implicit-function ambient. -/
theorem picardIter_point_bound (f : Y → Y) (hf : Continuous f)
    (K : ℝ≥0) (hK : LipschitzWith K f) (x : Y)
    (u v : C(Time,Y)) (n : ℕ) (t : Time) :
    dist ((picard f hf x)^[n] u t) ((picard f hf x)^[n] v t) ≤
      ((K : ℝ)*t.val)^n/(n.factorial : ℝ)*dist u v := by
  induction n generalizing t with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := u) (g := v) t
  | succ n hn =>
    let un := (picard f hf x)^[n] u
    let vn := (picard f hf x)^[n] v
    have hu : IntervalIntegrable (fun s => f (extend un s)) volume 0 t.val :=
      (hf.comp (continuous_extend un)).intervalIntegrable _ _
    have hv : IntervalIntegrable (fun s => f (extend vn s)) volume 0 t.val :=
      (hf.comp (continuous_extend vn)).intervalIntegrable _ _
    rw [iterate_succ_apply',iterate_succ_apply',dist_eq_norm,picard_apply,picard_apply,
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hu hv]
    calc
      _ ≤ ∫ s in (0 : ℝ)..t.val,
          (K : ℝ)^(n+1)*s^n/(n.factorial : ℝ)*dist u v := by
        apply intervalIntegral.norm_integral_le_of_norm_le t.property.1
        · apply Filter.Eventually.of_forall
          intro s hs
          have hst : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le,hs.2.trans t.property.2⟩
          have hb := hn ⟨s,hst⟩
          have hb' : dist (extend un s) (extend vn s) ≤
              ((K : ℝ)*s)^n/(n.factorial : ℝ)*dist u v := by
            simpa only [un,vn,extend,projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) hst] using hb
          rw [← dist_eq_norm]
          calc
            _ ≤ (K : ℝ)*dist (extend un s) (extend vn s) := hK.dist_le_mul _ _
            _ ≤ (K : ℝ)*(((K : ℝ)*s)^n/(n.factorial : ℝ)*dist u v) :=
              mul_le_mul_of_nonneg_left hb' K.coe_nonneg
            _ = _ := by rw [mul_pow,pow_succ']; ring
        · exact (by fun_prop : Continuous (fun s : ℝ =>
            (K : ℝ)^(n+1)*s^n/(n.factorial : ℝ)*dist u v)).intervalIntegrable _ _
      _ = ((K : ℝ)*t.val)^(n+1)/((n+1).factorial : ℝ)*dist u v := by
        have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        have hnp : (n : ℝ)+1 ≠ 0 := by positivity
        rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_div,
          intervalIntegral.integral_const_mul,integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,
          Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_pow]
        field_simp [hnf,hnp]
        <;> ring

theorem picardIter_bound (f : Y → Y) (hf : Continuous f)
    (K : ℝ≥0) (hK : LipschitzWith K f) (x : Y)
    (u v : C(Time,Y)) (n : ℕ) :
    dist ((picard f hf x)^[n] u) ((picard f hf x)^[n] v) ≤
      (K : ℝ)^n/(n.factorial : ℝ)*dist u v := by
  apply (ContinuousMap.dist_le (by positivity)).2
  intro t
  apply (picardIter_point_bound f hf K hK x u v n t).trans
  have hp : ((K : ℝ)*t.val)^n ≤ (K : ℝ)^n :=
    pow_le_pow_left₀ (mul_nonneg K.coe_nonneg t.property.1)
      (mul_le_of_le_one_right K.coe_nonneg t.property.2) n
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hp (Nat.cast_nonneg _)) dist_nonneg

/-- A SINGLE N and contraction budget for EVERY initial state. -/
theorem exists_picardIter_contraction (f : Y → Y) (hf : Continuous f)
    (K : ℝ≥0) (hK : LipschitzWith K f) :
    ∃ (N : ℕ) (q : ℝ≥0), ∀ x, ContractingWith q (picard f hf x)^[N] := by
  obtain ⟨N,hN⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop (K : ℝ)).eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  let q : ℝ≥0 := ⟨(K : ℝ)^N/(N.factorial : ℝ),by positivity⟩
  refine ⟨N,q,fun x => ⟨hN,?_⟩⟩
  exact LipschitzWith.of_dist_le_mul (fun u v => picardIter_bound f hf K hK x u v N)

/-- Source-only constructor data: N,q,hq are outputs of the factorial bound.
No regularity or variational conclusion is a field. -/
structure PicardChoice (f : Y → Y) (hf : Continuous f) where
  N : ℕ
  q : ℝ≥0
  contracting : ∀ x, ContractingWith q (picard f hf x)^[N]

def choosePicard (f : Y → Y) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    PicardChoice f hf.continuous := by
  classical
  let law := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by simp)
  let K := Classical.choose law
  have hK : LipschitzWith K f := Classical.choose_spec law
  let stages := exists_picardIter_contraction f hf.continuous K hK
  let N := Classical.choose stages
  let budget := Classical.choose_spec stages
  exact ⟨N, Classical.choose budget, Classical.choose_spec budget⟩

def unitFlow (f : Y → Y) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x : Y) : C(Time,Y) :=
  ((choosePicard f hf hc).contracting x).fixedPoint
    ((picard f hf.continuous x)^[(choosePicard f hf hc).N])

theorem unitFlow_picard (f : Y → Y) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : Y) :
    picard f hf.continuous x (unitFlow f hf hc x)=unitFlow f hf hc x :=
  ((choosePicard f hf hc).contracting x).isFixedPt_fixedPoint_iterate

theorem unitFlow_unique (f : Y → Y) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : Y) (u : C(Time,Y))
    (hu : picard f hf.continuous x u=u) : u=unitFlow f hf hc x := by
  apply ((choosePicard f hf hc).contracting x).fixedPoint_unique
  exact Function.IsFixedPt.iterate hu (choosePicard f hf hc).N

theorem unitFlow_C2 (f : Y → Y) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ContDiff ℝ 2 (unitFlow f hf hc) :=
  contraction_fixedPoint_C2 (picardIter f hf.continuous (choosePicard f hf hc).N)
    (picardIter_joint_C2 f hf hc _) (choosePicard f hf hc).q
    (choosePicard f hf hc).contracting

theorem unitFlow_initial (f : Y → Y) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : Y) : unitFlow f hf hc x tzero=x := by
  have h := congrArg (fun u : C(Time,Y) => u tzero) (unitFlow_picard f hf hc x)
  simpa [picard_apply,tzero] using h.symm

theorem unitFlow_integral (f : Y → Y) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : Y) (t : Time) :
    unitFlow f hf hc x t=x+∫ s in (0 : ℝ)..t.val,
      f (extend (unitFlow f hf hc x) s) := by
  exact (congrArg (fun u : C(Time,Y) => u t) (unitFlow_picard f hf hc x)).symm

theorem unitFlow_constant (f : Y → Y) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : Y) (hx : f x=0) :
    unitFlow f hf hc x=ContinuousMap.const Time x := by
  apply (unitFlow_unique f hf hc x (ContinuousMap.const Time x) ?_).symm
  ext t
  simp [picard_apply,extend,hx]

/-- The actual first variational integral equation. Integration is a CLM,
and the superposition derivative above supplies the derivative of its input. -/
theorem unitFlow_variation (f : Y → Y) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x h : Y) :
    fderiv ℝ (unitFlow f hf hc) x h =
      ContinuousLinearMap.const ℝ Time h+
        primitive (pathOperator
          (superpose (fderiv ℝ f) (hf.fderiv_right (m := ∞) (by simp)).continuous
            (unitFlow f hf hc x)) (fderiv ℝ (unitFlow f hf hc) x h)) := by
  let U := unitFlow f hf hc
  have hU := ((unitFlow_C2 f hf hc).differentiable (by norm_num) x).hasFDerivAt
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  obtain ⟨M,hM⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) hd (by simp)
  have hS := superpose_hasFDerivAt f hf.continuous _ hd.continuous
    (fun y => (hf.differentiable (by simp) y).hasFDerivAt) M hM (U x)
  have hR := (ContinuousLinearMap.const ℝ Time).hasFDerivAt.add
    (primitive.hasFDerivAt.comp x (hS.comp x hU))
  have heq : (fun y => ContinuousLinearMap.const ℝ Time y+
      primitive (superpose f hf.continuous (U y)))=U := by
    funext y
    exact unitFlow_picard f hf hc y
  change HasFDerivAt (fun y => ContinuousLinearMap.const ℝ Time y+
    primitive (superpose f hf.continuous (U y))) _ x at hR
  rw [heq] at hR
  exact congrArg (fun L : Y →L[ℝ] C(Time,Y) => L h) (hU.unique hR)

theorem unitFlow_firstJet_C1 (f : Y → Y) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ContDiff ℝ 1 (fderiv ℝ (unitFlow f hf hc)) :=
  (unitFlow_C2 f hf hc).fderiv_right (by norm_num)

/-- At an equilibrium with square-zero linearization, the first variation is
the exact affine path h+t A h. This will enforce D_v exp(0)=Id. -/
theorem unitFlow_variation_nilpotent (f : Y → Y) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : Y) (hx : f x=0)
    (hAA : ∀ h, fderiv ℝ f x (fderiv ℝ f x h)=0) (h : Y) (t : Time) :
    fderiv ℝ (unitFlow f hf hc) x h t=h+t.val • fderiv ℝ f x h := by
  let A := fderiv ℝ f x
  let J := fderiv ℝ (unitFlow f hf hc) x h
  let V : C(Time,Y) := ⟨fun t => h+t.val • A h,by fun_prop⟩
  have hlin : pathOperator
      (superpose (fderiv ℝ f) (hf.fderiv_right (m := ∞) (by simp)).continuous
        (unitFlow f hf hc x)) J=superpose A A.continuous J := by
    ext s
    simp [unitFlow_constant f hf hc x hx,A]
  have hvar := unitFlow_variation f hf hc x h
  change J=ContinuousLinearMap.const ℝ Time h+primitive _ at hvar
  rw [hlin] at hvar
  have hJ : IsFixedPt (picard A A.continuous h) J := hvar.symm
  have hV : IsFixedPt (picard A A.continuous h) V := by
    ext s
    simp [picard_apply,V,extend,map_add,map_smul,hAA,A]
  obtain ⟨N,q,hq⟩ := exists_picardIter_contraction A A.continuous ‖A‖₊ A.lipschitz
  have heq : J=V := (hq h).fixedPoint_unique' (hJ.iterate N) (hV.iterate N)
  exact congrArg (fun u : C(Time,Y) => u t) heq
end Paths

section Localization
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace Y] [FiniteDimensional ℝ Y]

/-- A smooth compact extension of the SAME field on a neighborhood of any
compact subset of its open smoothness locus. The cutoff is auxiliary: equality
on U is an output and is retained through the actual-flow return. -/
theorem compact_field_extension (F : Y → Y) (Ω : Set Y) (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F Ω) (C : Set Y) (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
    ∃ (G : Y → Y) (U : Set Y), IsOpen U ∧ C ⊆ U ∧ U ⊆ Ω ∧
      ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ EqOn G F U := by
  obtain ⟨V,hVo,hCV,hVΩ,hVc⟩ :=
    exists_open_between_and_isCompact_closure hC hΩ hCΩ
  obtain ⟨χ,hχ,hχzero,hχrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ,Y))
      (s := C) (t := V) (n := (⊤ : ℕ∞)) hC.isClosed (by simpa [hVo.interior_eq] using hCV)
  have hχsmooth : ContDiff ℝ ∞ (fun y => χ y) := χ.contMDiff.contDiff
  obtain ⟨W,hWo,hCW,hWχ⟩ := eventually_nhdsSet_iff_exists.1 hχ
  let G : Y → Y := fun y => χ y • F y
  have hG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ closure V
    · exact hχsmooth.contDiffAt.smul
        (hF.contDiffAt (hΩ.mem_nhds (hVΩ hy)))
    · apply (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
      have hzV : z ∉ V := fun hz' => hz (subset_closure hz')
      simp [G,hχzero z hzV]
  have hGc : HasCompactSupport G := HasCompactSupport.intro hVc (by
    intro y hy
    have hyV : y ∉ V := fun hy' => hy (subset_closure hy')
    simp [G,hχzero y hyV])
  refine ⟨G,W ∩ Ω,hWo.inter hΩ,fun y hy => ⟨hCW hy,hCΩ hy⟩,
    inter_subset_right,hG,hGc,?_⟩
  intro y hy
  simp [G,hWχ y hy.1]

/-- A global C¹ real-time representative. It equals the selected path on the
literal unit interval, including its endpoints. -/
def realUnitFlow (G : Y → Y) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (x : Y) (t : ℝ) : Y := x+∫ s in (0 : ℝ)..t,
      G (extend (unitFlow G hG hGc x) s)

@[simp] theorem realUnitFlow_on (G : Y → Y) (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) (x : Y) (t : Time) :
    realUnitFlow G hG hGc x t=unitFlow G hG hGc x t :=
  (unitFlow_integral G hG hGc x t).symm

theorem realUnitFlow_hasDerivAt (G : Y → Y) (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) (x : Y) (t : Time) :
    HasDerivAt (realUnitFlow G hG hGc x)
      (G (unitFlow G hG hGc x t)) t.val := by
  have hc := hG.continuous.comp (continuous_extend (unitFlow G hG hGc x))
  simpa [realUnitFlow] using
    (hasDerivAt_const (x := t.val) (c := x)).add ((hc.integral_hasStrictDerivAt 0 t.val).hasDerivAt)

/-- FTC and fixed-point uniqueness identify a genuine trajectory. Continuity
of u earns every required integral; only a TIME derivative is supplied. -/
theorem unitFlow_recognizes (G : Y → Y) (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) (x : Y) (u : C(Time,Y)) (r : ℝ → Y)
    (hr : ∀ t : Time, r t.val=u t) (hinit : u tzero=x)
    (hder : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt r (G (r t)) t) :
    u=unitFlow G hG hGc x := by
  apply unitFlow_unique G hG hGc x u
  ext t
  have hpath : ∀ a ∈ Icc (0 : ℝ) 1, r a=extend u a := by
    intro a ha
    simpa [extend,projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) ha] using hr ⟨a,ha⟩
  have hc : ContinuousOn r (Icc (0 : ℝ) 1) :=
    (continuous_extend u).continuousOn.congr hpath
  have hct : ContinuousOn r (Icc (0 : ℝ) t.val) :=
    hc.mono (by intro a ha; exact ⟨ha.1,ha.2.trans t.property.2⟩)
  have hint : IntervalIntegrable (fun a => G (r a)) volume 0 t.val :=
    ContinuousOn.intervalIntegrable_of_Icc t.property.1
      (hG.continuous.comp_continuousOn hct)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1 hct
    (fun a ha => hder a ⟨ha.1,ha.2.trans_le t.property.2⟩) hint
  have hi : (∫ a in (0 : ℝ)..t.val, G (extend u a))=r t.val-r 0 := by
    rw [← hftc]
    apply intervalIntegral.integral_congr
    intro a ha
    have hat : a ∈ Icc (0 : ℝ) t.val := by simpa [uIcc_of_le t.property.1] using ha
    change G (extend u a)=G (r a)
    exact congrArg G (hpath a ⟨hat.1,hat.2.trans t.property.2⟩).symm
  have hrzero : r 0=x := (hr tzero).trans hinit
  rw [picard_apply,hi,hr t,hrzero]
  abel

/-- Uncut-flow identification is independent of cutoff choices. A third
compact extension contains BOTH genuine compact trajectories, so global
Picard uniqueness proves their equality. -/
theorem genuine_unit_flow_unique (F : Y → Y) (Ω : Set Y) (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F Ω) (x : Y) (u v : C(Time,Y))
    (r q : ℝ → Y) (hr : ∀ t : Time, r t.val=u t) (hq : ∀ t : Time, q t.val=v t)
    (hu0 : u tzero=x) (hv0 : v tzero=x)
    (hur : range u ⊆ Ω) (hvr : range v ⊆ Ω)
    (hu : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt r (F (r t)) t)
    (hv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt q (F (q t)) t) : u=v := by
  let C := range u ∪ range v
  have hC : IsCompact C := (isCompact_range u.continuous).union (isCompact_range v.continuous)
  have hCΩ : C ⊆ Ω := union_subset hur hvr
  obtain ⟨G,U,hUo,hCU,hUΩ,hG,hGc,hGF⟩ := compact_field_extension F Ω hΩ hF C hC hCΩ
  have hgu : u=unitFlow G hG hGc x := unitFlow_recognizes G hG hGc x u r hr hu0 (by
    intro t ht
    have he : G (r t)=F (r t) := by
      rw [hr ⟨t,⟨ht.1.le,ht.2.le⟩⟩]
      exact hGF (hCU (Or.inl ⟨⟨t,⟨ht.1.le,ht.2.le⟩⟩,rfl⟩))
    rw [he]
    exact hu t ht)
  have hgv : v=unitFlow G hG hGc x := unitFlow_recognizes G hG hGc x v q hq hv0 (by
    intro t ht
    have he : G (q t)=F (q t) := by
      rw [hq ⟨t,⟨ht.1.le,ht.2.le⟩⟩]
      exact hGF (hCU (Or.inr ⟨⟨t,⟨ht.1.le,ht.2.le⟩⟩,rfl⟩))
    rw [he]
    exact hv t ht)
  exact hgu.trans hgv.symm

/-- One cutoff and one iterate cover an arbitrary compact equilibrium family.
The smooth path map takes values in the original open locus and solves the
UNCUT field on an open neighborhood of that entire family. -/
theorem equilibrium_unitTime_return (F : Y → Y) (Ω : Set Y) (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F Ω) (K : Set Y) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hzero : ∀ x ∈ K, F x=0) :
    ∃ (G : Y → Y) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
      (U V : Set Y), IsOpen U ∧ IsOpen V ∧ K ⊆ V ∧ U ⊆ Ω ∧
      EqOn G F U ∧ (∀ x ∈ V, range (unitFlow G hG hGc x) ⊆ U) ∧
      (∀ x ∈ V, ∀ t : Time,
        HasDerivAt (realUnitFlow G hG hGc x)
          (F (unitFlow G hG hGc x t)) t.val) := by
  obtain ⟨G,U,hUo,hKU,hUΩ,hG,hGc,hGF⟩ :=
    compact_field_extension F Ω hΩ hF K hK hKΩ
  let V : Set Y := {x | range (unitFlow G hG hGc x) ⊆ U}
  have hVo : IsOpen V := (ContinuousMap.isOpen_setOf_range_subset hUo).preimage
    (unitFlow_C2 G hG hGc).continuous
  have hKV : K ⊆ V := by
    intro x hx
    have hz : G x=0 := (hGF (hKU hx)).trans (hzero x hx)
    change range (unitFlow G hG hGc x) ⊆ U
    rw [show unitFlow G hG hGc x=ContinuousMap.const Time x from
      unitFlow_constant G hG hGc x hz]
    intro y hy
    obtain ⟨t,rfl⟩ := hy
    exact hKU hx
  refine ⟨G,hG,hGc,U,V,hUo,hVo,hKV,hUΩ,hGF,fun x hx => hx,?_⟩
  intro x hx t
  rw [← hGF (hx ⟨t,rfl⟩)]
  exact realUnitFlow_hasDerivAt G hG hGc x t

/-- A SINGLE global extension and fixed iterate identify an ENTIRE admitted
compact trajectory family before any parameter is differentiated. -/
theorem genuine_flow_compact_identification
    {A : Type*} [TopologicalSpace A]
    (F : Y → Y) (Ω : Set Y) (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (P : Set A) (a : A → Y) (u : A → C(Time,Y)) (hu : ContinuousOn u P)
    (r : A → ℝ → Y) (hr : ∀ p ∈ P, ∀ t : Time, r p t.val=u p t)
    (hinit : ∀ p ∈ P, u p tzero=a p)
    (hder : ∀ p ∈ P, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (r p) (F (r p t)) t)
    (hmem : ∀ p ∈ P, range (u p) ⊆ Ω)
    (B : Set A) (hBc : IsCompact B) (hBP : B ⊆ P) :
    ∃ (G : Y → Y) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G),
      ∀ p ∈ B, u p=unitFlow G hG hGc (a p) := by
  letI : CompactSpace B := isCompact_iff_compactSpace.1 hBc
  let C : Set Y := range (fun z : B × Time => u z.1.val z.2)
  have huc : Continuous (fun z : B × Time => u z.1.val z.2) :=
    continuous_eval.comp (((hu.mono hBP).restrict.comp continuous_fst).prodMk continuous_snd)
  have hCc : IsCompact C := isCompact_range huc
  have hCΩ : C ⊆ Ω := by
    rintro y ⟨⟨q,t⟩,rfl⟩
    exact hmem q.val (hBP q.property) ⟨t,rfl⟩
  obtain ⟨G,U,hUo,hCU,hUΩ,hG,hGc,hGF⟩ := compact_field_extension F Ω hΩ hF C hCc hCΩ
  refine ⟨G,hG,hGc,?_⟩
  intro q hq
  have hqP := hBP hq
  apply unitFlow_recognizes G hG hGc (a q) (u q) (r q) (hr q hqP) (hinit q hqP)
  intro t ht
  have hsame : G (r q t)=F (r q t) := by
    rw [hr q hqP ⟨t,⟨ht.1.le,ht.2.le⟩⟩]
    exact hGF (hCU ⟨(⟨q,hq⟩,⟨t,⟨ht.1.le,ht.2.le⟩⟩),rfl⟩)
  rw [hsame]
  exact hder q hqP t ht

/-- Recognition of an already existing genuine C⁰ geodesic family is a return
law, not a smooth-flow premise. Only its time derivative and initial values are
inputs. C² in ALL parameters is earned by the path-space construction. -/
theorem genuine_flow_family_C2
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [FiniteDimensional ℝ A]
    (F : Y → Y) (Ω : Set Y) (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (P : Set A) (hPo : IsOpen P) (a : A → Y) (ha : ContDiff ℝ 2 a)
    (u : A → C(Time,Y)) (hu : ContinuousOn u P)
    (r : A → ℝ → Y)
    (hr : ∀ p ∈ P, ∀ t : Time, r p t.val=u p t)
    (hinit : ∀ p ∈ P, u p tzero=a p)
    (hder : ∀ p ∈ P, ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (r p) (F (r p t)) t)
    (hmem : ∀ p ∈ P, range (u p) ⊆ Ω) : ContDiffOn ℝ 2 u P := by
  apply hPo.contDiffOn_iff.2
  intro p hp
  obtain ⟨δ,hδ,hδP⟩ := Metric.mem_nhds_iff.1 (hPo.mem_nhds hp)
  let B := Metric.closedBall p (δ/2)
  have hBP : B ⊆ P := by
    intro q hq
    exact hδP (lt_of_le_of_lt hq (show δ/2 < δ by linarith))
  have hBc : IsCompact B := isCompact_closedBall _ _
  obtain ⟨G,hG,hGc,heq⟩ := genuine_flow_compact_identification F Ω hΩ hF P a u hu
    r hr hinit hder hmem B hBc hBP
  apply ((unitFlow_C2 G hG hGc).comp ha).contDiffAt.congr_of_eventuallyEq
  filter_upwards [Metric.closedBall_mem_nhds p (show 0 < δ/2 by linarith)] with q hq
  exact heq q hq

/-- One fixed-N return on an OPEN neighborhood of any declared compact
parameter family. No iterate, field or cutoff is selected separately by p. -/
theorem genuine_flow_compact_return
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (F : Y → Y) (Ω : Set Y) (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (P : Set A) (hPo : IsOpen P) (a : A → Y) (ha : ContDiff ℝ 2 a)
    (u : A → C(Time,Y)) (hu : ContinuousOn u P)
    (r : A → ℝ → Y) (hr : ∀ p ∈ P, ∀ t : Time, r p t.val=u p t)
    (hinit : ∀ p ∈ P, u p tzero=a p)
    (hder : ∀ p ∈ P, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (r p) (F (r p t)) t)
    (hmem : ∀ p ∈ P, range (u p) ⊆ Ω)
    (K : Set A) (hK : IsCompact K) (hKP : K ⊆ P) :
    ∃ (G : Y → Y) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
      (V : Set A), IsOpen V ∧ K ⊆ V ∧ V ⊆ P ∧
        EqOn u (fun p => unitFlow G hG hGc (a p)) V ∧ ContDiffOn ℝ 2 u V := by
  obtain ⟨V,hVo,hKV,hVP,hVc⟩ := exists_open_between_and_isCompact_closure hK hPo hKP
  obtain ⟨G,hG,hGc,heq⟩ := genuine_flow_compact_identification F Ω hΩ hF P a u hu
    r hr hinit hder hmem (closure V) hVc hVP
  have hVsub : V ⊆ P := subset_closure.trans hVP
  have heqV : EqOn u (fun p => unitFlow G hG hGc (a p)) V :=
    fun p hp => heq p (subset_closure hp)
  refine ⟨G,hG,hGc,V,hVo,hKV,hVsub,heqV,?_⟩
  exact ((unitFlow_C2 G hG hGc).comp ha).contDiffOn.congr heqV
end Localization

section ActualFourier
open C2AmbientLorentzChartConnection
abbrev State := E4 × E4
abbrev Aug := ℝ × State

private abbrev covectorNormedGroup : NormedAddCommGroup Covector :=
  inferInstanceAs (NormedAddCommGroup (E4 →L[ℝ] ℝ))
attribute [local instance] covectorNormedGroup
private abbrev covectorNormedSpace : NormedSpace ℝ Covector :=
  inferInstanceAs (NormedSpace ℝ (E4 →L[ℝ] ℝ))
attribute [local instance] covectorNormedSpace
private abbrev metricNormedGroup : NormedAddCommGroup Metric :=
  inferInstanceAs (NormedAddCommGroup (E4 →L[ℝ] Covector))
attribute [local instance] metricNormedGroup
private abbrev metricNormedSpace : NormedSpace ℝ Metric :=
  inferInstanceAs (NormedSpace ℝ (E4 →L[ℝ] Covector))
attribute [local instance] metricNormedSpace
private abbrev jetNormedGroup : NormedAddCommGroup MetricJet :=
  inferInstanceAs (NormedAddCommGroup (E4 →L[ℝ] Metric))
attribute [local instance] jetNormedGroup
private abbrev jetNormedSpace : NormedSpace ℝ MetricJet :=
  inferInstanceAs (NormedSpace ℝ (E4 →L[ℝ] Metric))
attribute [local instance] jetNormedSpace

def actualLowering (s : P6614.SpinTwoSource) (hbar GN : ℝ) (z : ℝ × E4) : Metric :=
  P6619.liftMetric (P6619.family (P6614.metric s hbar GN) z.1) z.2

def actualConnection (s : P6614.SpinTwoSource) (hbar GN : ℝ) (z : ℝ × E4) : Connection :=
  Gamma (P6619.liftMetric (P6619.family (P6614.metric s hbar GN) z.1)) z.2

def actualSpray (s : P6614.SpinTwoSource) (hbar GN : ℝ) (z : Aug) : Aug :=
  (0,(z.2.2,-actualConnection s hbar GN (z.1,z.2.1) z.2.2 z.2.2))

theorem actualSpray_existing_spray (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (z : State) : (actualSpray s hbar GN (e,z)).2=
      SixBirdsQGGR.P5253.spray (fun x => actualConnection s hbar GN (e,x)) z := rfl

def actualLocus (s : P6614.SpinTwoSource) (hbar GN : ℝ) : Set Aug :=
  {z | (actualLowering s hbar GN (z.1,z.2.1)).IsInvertible}

private theorem actual_tensor_smooth (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    ContDiff ℝ ∞ (P6614.metric s hbar GN) :=
  contDiff_pi.2 (fun a => contDiff_pi.2 (fun b => P6614.actual_metric_smooth s hbar GN a b))

private theorem actualLowering_formula (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (z : ℝ × E4) : actualLowering s hbar GN z=
      P6619.flat+z.1 • P6619.liftMetric (P6614.metric s hbar GN) z.2 := by
  simp [actualLowering,P6619.liftMetric,P6619.family,P6619.flat,map_add,map_smul]

private theorem actualLowering_smooth (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    ContDiff ℝ ∞ (actualLowering s hbar GN) := by
  have hh : ContDiff ℝ ∞ (P6619.liftMetric (P6614.metric s hbar GN)) :=
    P6619.tensorEmbed.contDiff.comp ((actual_tensor_smooth s hbar GN).comp P6619.chart.symm.contDiff)
  have hconst : ContDiff ℝ ∞ (fun _ : ℝ × E4 => P6619.flat) := contDiff_const
  have heq : actualLowering s hbar GN =
      (fun z : ℝ × E4 => P6619.flat+z.1 • P6619.liftMetric (P6614.metric s hbar GN) z.2) :=
    funext (actualLowering_formula s hbar GN)
  rw [heq]
  exact hconst.add (contDiff_fst.smul (hh.comp contDiff_snd))

theorem actualLocus_open (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    IsOpen (actualLocus s hbar GN) := by
  have ho : IsOpen {L : Metric | L.IsInvertible} := by
    delta ContinuousLinearMap.IsInvertible
    exact ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E4) (F := Covector)
  exact ho.preimage ((actualLowering_smooth s hbar GN).continuous.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))

private def flipMetricCLM : Metric →L[ℝ] Metric :=
  (ContinuousLinearMap.flipₗᵢ ℝ E4 E4 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
private def flipJetCLM : MetricJet →L[ℝ] MetricJet :=
  (ContinuousLinearMap.flipₗᵢ ℝ E4 E4 Covector).toContinuousLinearEquiv.toContinuousLinearMap

private theorem firstKind_smooth (H : E4 → Metric) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (firstKind H) := by
  have hD : ContDiff ℝ ∞ (metricDerivative H) := hH.fderiv_right (by simp)
  have hF : ContDiff ℝ ∞ (fun y => (metricDerivative H y).flip) := flipJetCLM.contDiff.comp hD
  have hR : ContDiff ℝ ∞ (fun y => flipMetricCLM.comp (metricDerivative H y).flip) :=
    contDiff_const.clm_comp hF
  exact ((hD.add hF).sub hR).const_smul ((2 : ℝ)⁻¹)

private theorem firstKind_family (h : P6619.Coord → P6619.Tensor) (e : ℝ) (y : E4) :
    firstKind (P6619.liftMetric (P6619.family h e)) y=
      e • firstKind (P6619.liftMetric h) y := by
  have hd : metricDerivative (P6619.liftMetric (P6619.family h e)) y=
      e • metricDerivative (P6619.liftMetric h) y := by
    have heq : P6619.liftMetric (P6619.family h e)=
        fun z => P6619.flat+e • P6619.liftMetric h z := by
      funext z
      simp [P6619.liftMetric,P6619.family,P6619.flat,map_add,map_smul]
    unfold metricDerivative
    rw [heq,fderiv_const_add]
    exact congrFun (fderiv_const_smul_field e) y
  ext u v w
  change (2 : ℝ)⁻¹*(metricDerivative (P6619.liftMetric (P6619.family h e)) y u v w+
    metricDerivative (P6619.liftMetric (P6619.family h e)) y v u w-
    metricDerivative (P6619.liftMetric (P6619.family h e)) y w u v)=
    e*((2 : ℝ)⁻¹*(metricDerivative (P6619.liftMetric h) y u v w+
      metricDerivative (P6619.liftMetric h) y v u w-
      metricDerivative (P6619.liftMetric h) y w u v))
  simp only [hd,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem actualConnection_smoothAt (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (z : ℝ × E4) (hz : (actualLowering s hbar GN z).IsInvertible) :
    ContDiffAt ℝ ∞ (actualConnection s hbar GN) z := by
  let H := P6619.liftMetric (P6614.metric s hbar GN)
  have hH : ContDiff ℝ ∞ H := P6619.tensorEmbed.contDiff.comp
    ((actual_tensor_smooth s hbar GN).comp P6619.chart.symm.contDiff)
  have hi := (hz.contDiffAt_map_inverse (n := ∞)).comp z
    (actualLowering_smooth s hbar GN).contDiffAt
  have hk : ContDiffAt ℝ ∞
      (fun w : ℝ × E4 => w.1 • firstKind H w.2) z :=
    contDiffAt_fst.smul ((firstKind_smooth H hH).contDiffAt.comp z contDiffAt_snd)
  have hp : ContDiffAt ℝ ∞ (fun w : ℝ × E4 =>
      ContinuousLinearMap.compL ℝ E4 Covector E4 (actualLowering s hbar GN w).inverse) z :=
    by
      let L : (Covector →L[ℝ] E4) →L[ℝ] (Metric →L[ℝ] (E4 →L[ℝ] E4)) :=
        ContinuousLinearMap.compL ℝ E4 Covector E4
      have hL : ContDiff ℝ ∞ L :=
        ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
          (E := Covector →L[ℝ] E4) (F := Metric →L[ℝ] (E4 →L[ℝ] E4)) (f := L)
      exact hL.contDiffAt.comp z hi
  have heq : actualConnection s hbar GN = (fun w : ℝ × E4 =>
      (ContinuousLinearMap.compL ℝ E4 Covector E4 (actualLowering s hbar GN w).inverse).comp
        (w.1 • firstKind H w.2)) := by
    funext w
    simp only [actualConnection,Gamma,lowering,firstKind_family,actualLowering,H]
  rw [heq]
  exact hp.clm_comp hk

theorem actualSpray_smooth (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    ContDiffOn ℝ ∞ (actualSpray s hbar GN) (actualLocus s hbar GN) := by
  apply (actualLocus_open s hbar GN).contDiffOn_iff.2
  intro z hz
  have hG := (actualConnection_smoothAt s hbar GN (z.1,z.2.1) hz).comp z
    (contDiffAt_fst.prodMk (contDiffAt_fst.comp z contDiffAt_snd))
  have hv : ContDiffAt ℝ ∞ (fun w : Aug => w.2.2) z :=
    contDiffAt_snd.comp z contDiffAt_snd
  exact contDiffAt_const.prodMk (hv.prodMk ((hG.clm_apply hv).clm_apply hv).neg)

/-- Exact adapter to the already checked raw Fourier metric. -/
theorem actualLowering_raw (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (x u v : E4) : actualLowering s hbar GN (e,x) u v=
      (P6639.actualField s hbar GN e x).toBilin' u v := by
  simp [actualLowering,P6619.liftMetric,P6619.tensorEmbed,P6639.actualField,
    P6639.unindex,P6619.slot,Matrix.toBilin'_apply,Fin.sum_univ_succ,Fintype.sum_option,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  <;> ring

/-- The entire unchanged P6646 global source interval lies in the actual
lowering-invertibility locus. No amplitude or derivative admission is added. -/
theorem actual_sourceInterval_in_locus (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (he : |e| ≤ P6639.sourceInterval s hbar GN) (x v : E4) :
    (e,(x,v)) ∈ actualLocus s hbar GN := by
  apply lowering_isInvertible (fun y => actualLowering s hbar GN (e,y))
    (U := Set.univ) _ x (by trivial)
  intro y hy u hu
  have hby := P6639.actual_fourier_coefficient_bounds s hbar GN e he
  have hdy := P6639.near_matrix_determinant_negative
    (P6639.actualField s hbar GN e y) (hby.small y)
  have hny := LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero'
    (P6639.actualField s hbar GN e y) hdy.ne
  exact hny.1 u (fun w => (actualLowering_raw s hbar GN e y u w).symm.trans (hu w))

@[simp] theorem actualSpray_zero_velocity (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (x : E4) : actualSpray s hbar GN (e,(x,0))=0 := by simp [actualSpray]

/-- Actual all-source unit-affine-time geodesics on a neighborhood of ANY
compact center/source family in the admitted source interval. -/
theorem actual_fourier_unit_geodesics (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set (ℝ × E4)) (hK : IsCompact K)
    (hKe : ∀ z ∈ K, |z.1| ≤ P6639.sourceInterval s hbar GN) :
    ∃ (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
      (U V : Set Aug), IsOpen U ∧ IsOpen V ∧
      (∀ z ∈ K, (z.1,(z.2,0)) ∈ V) ∧ U ⊆ actualLocus s hbar GN ∧
      EqOn G (actualSpray s hbar GN) U ∧
      (∀ y ∈ V, range (unitFlow G hG hGc y) ⊆ U) ∧
      (∀ y ∈ V, ∀ t : Time, HasDerivAt (realUnitFlow G hG hGc y)
        (actualSpray s hbar GN (unitFlow G hG hGc y t)) t.val) := by
  let J : ℝ × E4 → Aug := fun z => (z.1,(z.2,0))
  have hJ : Continuous J := by fun_prop
  obtain ⟨G,hG,hGc,U,V,hUo,hVo,hKV,hUΩ,hGF,hflow,hder⟩ :=
    equilibrium_unitTime_return (actualSpray s hbar GN) (actualLocus s hbar GN)
      (actualLocus_open s hbar GN) (actualSpray_smooth s hbar GN)
      (J '' K) (hK.image hJ)
      (by rintro y ⟨z,hz,rfl⟩; exact actual_sourceInterval_in_locus s hbar GN z.1 (hKe z hz) z.2 0)
      (by rintro y ⟨z,hz,rfl⟩; exact actualSpray_zero_velocity s hbar GN z.1 z.2)
  exact ⟨G,hG,hGc,U,V,hUo,hVo,fun z hz => hKV ⟨z,hz,rfl⟩,hUΩ,hGF,hflow,hder⟩

/-- ALL admitted genuine geodesic families, not just near-zero initial
velocities: only the parent's C⁰/time-ODE data are inputs. Both initial-data
and source derivatives, including D_e D_z, are conclusions. -/
theorem actual_fourier_geodesic_family_C2
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [FiniteDimensional ℝ A]
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (P : Set A) (hPo : IsOpen P) (a : A → Aug) (ha : ContDiff ℝ 2 a)
    (u : A → C(Time,Aug)) (hu : ContinuousOn u P)
    (r : A → ℝ → Aug)
    (hr : ∀ p ∈ P, ∀ t : Time, r p t.val=u p t)
    (hinit : ∀ p ∈ P, u p tzero=a p)
    (hder : ∀ p ∈ P, ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (r p) (actualSpray s hbar GN (r p t)) t)
    (hmem : ∀ p ∈ P, range (u p) ⊆ actualLocus s hbar GN) :
    ContDiffOn ℝ 2 u P :=
  genuine_flow_family_C2 (actualSpray s hbar GN) (actualLocus s hbar GN)
    (actualLocus_open s hbar GN) (actualSpray_smooth s hbar GN)
    P hPo a ha u hu r hr hinit hder hmem

def sourceProjection : Aug →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ State
def positionProjection : Aug →L[ℝ] E4 :=
  (ContinuousLinearMap.fst ℝ E4 E4).comp (ContinuousLinearMap.snd ℝ ℝ State)
def velocityProjection : Aug →L[ℝ] E4 :=
  (ContinuousLinearMap.snd ℝ E4 E4).comp (ContinuousLinearMap.snd ℝ ℝ State)
def velocityInsertion : E4 →L[ℝ] Aug :=
  (ContinuousLinearMap.inr ℝ ℝ State).comp (ContinuousLinearMap.inr ℝ E4 E4)
def freeJet : Aug →L[ℝ] Aug :=
  (0 : Aug →L[ℝ] ℝ).prod (velocityProjection.prod (0 : Aug →L[ℝ] E4))

@[simp] theorem freeJet_apply (h : Aug) : freeJet h=(0,(h.2.2,0)) := rfl
@[simp] theorem freeJet_sq (h : Aug) : freeJet (freeJet h)=0 := rfl

theorem actualSpray_derivative_zero_velocity (s : P6614.SpinTwoSource)
    (hbar GN e : ℝ) (x : E4) (hi : (e,(x,0)) ∈ actualLocus s hbar GN) :
    HasFDerivAt (actualSpray s hbar GN) freeJet (e,(x,0)) := by
  let y : Aug := (e,(x,0))
  have hΓ := ((actualConnection_smoothAt s hbar GN (e,x) hi).comp y
    (contDiffAt_fst.prodMk (contDiffAt_fst.comp y contDiffAt_snd))).differentiableAt (by simp)
  have hv := velocityProjection.hasFDerivAt (x := y)
  have ha := (hΓ.hasFDerivAt.clm_apply hv).clm_apply hv
  have h := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).prodMk (hv.prodMk ha.neg)
  simpa [actualSpray,freeJet,y,velocityProjection,
    ContinuousLinearMap.comp_apply,Function.comp_def] using h

/-- The source coordinate is constant on every returned uncut trajectory;
the connection is therefore that of the fixed physical metric g_e. -/
theorem actual_unitFlow_source_constant (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (U : Set Aug) (hGF : EqOn G (actualSpray s hbar GN) U)
    (y : Aug) (hy : range (unitFlow G hG hGc y) ⊆ U) (t : Time) :
    (unitFlow G hG hGc y t).1=y.1 := by
  have hint : IntervalIntegrable (fun a => G (extend (unitFlow G hG hGc y) a)) volume 0 t.val :=
    (hG.continuous.comp (continuous_extend (unitFlow G hG hGc y))).intervalIntegrable 0 t.val
  have heq : (∫ a in (0 : ℝ)..t.val,
      sourceProjection (G (extend (unitFlow G hG hGc y) a)))=0 := by
    have hz : (∫ a in (0 : ℝ)..t.val,
        sourceProjection (G (extend (unitFlow G hG hGc y) a)))=
        ∫ a in (0 : ℝ)..t.val, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro a ha
      have hat : a ∈ Icc (0 : ℝ) t.val := by simpa [uIcc_of_le t.property.1] using ha
      have haI : a ∈ Icc (0 : ℝ) 1 := ⟨hat.1,hat.2.trans t.property.2⟩
      change sourceProjection (G (extend (unitFlow G hG hGc y) a))=0
      rw [show extend (unitFlow G hG hGc y) a=
        unitFlow G hG hGc y ⟨a,haI⟩ by simp [extend,projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) haI]]
      rw [hGF (hy ⟨⟨a,haI⟩,rfl⟩)]
      rfl
    simpa using hz
  have h := congrArg sourceProjection (unitFlow_integral G hG hGc y t)
  rw [map_add,← sourceProjection.intervalIntegral_comp_comm hint,heq,add_zero] at h
  exact h

/-- Endpoint of the returned genuine unit-time geodesic, in the fixed P6619
chart. The time is 1, not a relabelled small Picard time. -/
def unitExp (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (y : Aug) : E4 := positionProjection (unitFlow G hG hGc y tone)

theorem unitExp_C2 (G : Aug → Aug) (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) : ContDiff ℝ 2 (unitExp G hG hGc) :=
  positionProjection.contDiff.comp ((ContinuousMap.evalCLM (R := ℝ) (M := Aug) tone).contDiff.comp
    (unitFlow_C2 G hG hGc))

theorem unitExp_firstJet_C1 (G : Aug → Aug) (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) : ContDiff ℝ 1 (fderiv ℝ (unitExp G hG hGc)) :=
  (unitExp_C2 G hG hGc).fderiv_right (by norm_num)

/-- Exact normalization at zero initial velocity, at EVERY admitted e,x.
This rules out an unreturned time/radius scaling in induced ball measures. -/
theorem actual_unitExp_velocity_derivative (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (x : E4) (hi : (e,(x,0)) ∈ actualLocus s hbar GN)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (hGF : G =ᶠ[𝓝 (e,(x,0))] actualSpray s hbar GN) :
    HasFDerivAt (fun v : E4 => unitExp G hG hGc (e,(x,v)))
      (ContinuousLinearMap.id ℝ E4) 0 := by
  let y : Aug := (e,(x,0))
  have hz : G y=0 := (hGF.self_of_nhds).trans (actualSpray_zero_velocity s hbar GN e x)
  have hD : fderiv ℝ G y=freeJet :=
    (hGF.fderiv_eq).trans (actualSpray_derivative_zero_velocity s hbar GN e x hi).fderiv
  have hAA : ∀ h, fderiv ℝ G y (fderiv ℝ G y h)=0 := by simp [hD]
  have hU := ((unitFlow_C2 G hG hGc).differentiable (by norm_num) y).hasFDerivAt
  have hV : HasFDerivAt (fun v : E4 => (e,(x,v))) velocityInsertion 0 := by
    convert (hasFDerivAt_const (𝕜 := ℝ) e (0 : E4)).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) x (0 : E4)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : E4))) using 1
  have hE := positionProjection.hasFDerivAt.comp (0 : E4)
    ((ContinuousMap.evalCLM (R := ℝ) (M := Aug) tone).hasFDerivAt.comp (0 : E4)
      (hU.comp (0 : E4) hV))
  convert hE using 1
  apply ContinuousLinearMap.ext
  intro w
  change w=positionProjection (fderiv ℝ (unitFlow G hG hGc) y (velocityInsertion w) tone)
  rw [unitFlow_variation_nilpotent G hG hGc y hz hAA (velocityInsertion w) tone]
  simp [hD,tone,velocityInsertion,positionProjection]

/-- Parameter/initial-data derivative output for every admitted C⁰ family.
The actual exponential endpoint itself is used; no cutoff-labelled metric
or independent area/volume readout is substituted. -/
theorem actual_geodesic_endpoint_firstJet
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [FiniteDimensional ℝ A]
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (P : Set A) (hPo : IsOpen P) (a : A → Aug) (ha : ContDiff ℝ 2 a)
    (u : A → C(Time,Aug)) (hu : ContinuousOn u P) (r : A → ℝ → Aug)
    (hr : ∀ p ∈ P, ∀ t : Time, r p t.val=u p t)
    (hinit : ∀ p ∈ P, u p tzero=a p)
    (hder : ∀ p ∈ P, ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (r p) (actualSpray s hbar GN (r p t)) t)
    (hmem : ∀ p ∈ P, range (u p) ⊆ actualLocus s hbar GN) :
    ContDiffOn ℝ 2 (fun p => positionProjection (u p tone)) P ∧
      ContDiffOn ℝ 1 (fderiv ℝ (fun p => positionProjection (u p tone))) P := by
  have h := positionProjection.contDiff.comp_contDiffOn
    ((ContinuousMap.evalCLM (R := ℝ) (M := Aug) tone).contDiff.comp_contDiffOn
      (actual_fourier_geodesic_family_C2 s hbar GN P hPo a ha u hu r hr hinit hder hmem))
  exact ⟨h,h.fderiv_of_isOpen hPo (by norm_num)⟩

/-- Explicit initial-data Jacobian in the SAME augmented source chart. -/
def initialJacobian (E : Aug → E4) (y : Aug) : State →L[ℝ] E4 :=
  (fderiv ℝ E y).comp (ContinuousLinearMap.inr ℝ ℝ State)

theorem unitExp_initialJacobian_C1 (G : Aug → Aug) (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) :
    ContDiff ℝ 1 (initialJacobian (unitExp G hG hGc)) :=
  (unitExp_firstJet_C1 G hG hGc).clm_comp contDiff_const

/-- In particular D_e D_z exp EXISTS, rather than being a supplied field. -/
theorem unitExp_source_initial_mixed (G : Aug → Aug) (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) (e : ℝ) (z : State) :
    HasFDerivAt (fun a : ℝ => initialJacobian (unitExp G hG hGc) (a,z))
      ((fderiv ℝ (initialJacobian (unitExp G hG hGc)) (e,z)).comp
        (ContinuousLinearMap.inl ℝ ℝ State)) e := by
  exact ((unitExp_initialJacobian_C1 G hG hGc).differentiable_one (e,z)).hasFDerivAt.comp e
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) e z)

/-- Compact-uniform first and mixed-derivative budgets are earned outputs. -/
theorem unitExp_compact_derivative_bounds (G : Aug → Aug) (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) (K : Set Aug) (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K,
      ‖fderiv ℝ (unitExp G hG hGc) y‖ ≤ M ∧
        ‖fderiv ℝ (initialJacobian (unitExp G hG hGc)) y‖ ≤ M := by
  have hJ := unitExp_firstJet_C1 G hG hGc
  have hI := unitExp_initialJacobian_C1 G hG hGc
  have hdI := hI.continuous_fderiv (by norm_num)
  obtain ⟨M₁,hM₁⟩ := hK.bddAbove_image hJ.continuous.norm.continuousOn
  obtain ⟨M₂,hM₂⟩ := hK.bddAbove_image hdI.norm.continuousOn
  refine ⟨max 0 (max M₁ M₂),le_max_left _ _,?_⟩
  intro y hy
  exact ⟨(hM₁ ⟨y,hy,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hM₂ ⟨y,hy,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Selected finite actual return: every original Fourier source and every
compact source/center family in its unchanged source interval receive one
genuine unit-time geodesic exponential germ, C² in source and initial data,
with the exact physical velocity normalization. The cutoff never changes g_e.
-/
theorem actual_fourier_exponential_return (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set (ℝ × E4)) (hK : IsCompact K)
    (hKe : ∀ z ∈ K, |z.1| ≤ P6639.sourceInterval s hbar GN) :
    ∃ (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
      (U V : Set Aug), IsOpen U ∧ IsOpen V ∧
      (∀ z ∈ K, (z.1,(z.2,0)) ∈ V) ∧ U ⊆ actualLocus s hbar GN ∧
      EqOn G (actualSpray s hbar GN) U ∧
      ContDiff ℝ 2 (unitExp G hG hGc) ∧
      ContDiff ℝ 1 (initialJacobian (unitExp G hG hGc)) ∧
      (∀ y ∈ V, ∀ t : Time,
        (unitFlow G hG hGc y t).1=y.1 ∧
        HasDerivAt (realUnitFlow G hG hGc y)
          (actualSpray s hbar GN (unitFlow G hG hGc y t)) t.val) ∧
      (∀ z ∈ K, HasFDerivAt (fun v : E4 => unitExp G hG hGc (z.1,(z.2,v)))
        (ContinuousLinearMap.id ℝ E4) 0) := by
  obtain ⟨G,hG,hGc,U,V,hUo,hVo,hKV,hUΩ,hGF,hflow,hder⟩ :=
    actual_fourier_unit_geodesics s hbar GN K hK hKe
  refine ⟨G,hG,hGc,U,V,hUo,hVo,hKV,hUΩ,hGF,unitExp_C2 G hG hGc,
    unitExp_initialJacobian_C1 G hG hGc,?_,?_⟩
  · intro y hy t
    exact ⟨actual_unitFlow_source_constant s hbar GN G hG hGc U hGF y (hflow y hy) t,
      hder y hy t⟩
  · intro z hz
    have hyU : (z.1,(z.2,0)) ∈ U := by
      have h := hflow (z.1,(z.2,0)) (hKV z hz) ⟨tzero,rfl⟩
      simpa only [unitFlow_initial] using h
    apply actual_unitExp_velocity_derivative s hbar GN z.1 z.2
      (actual_sourceInterval_in_locus s hbar GN z.1 (hKe z hz) z.2 0) G hG hGc
    filter_upwards [hUo.mem_nhds hyU] with y hy
    exact hGF hy

/-- Actual pullback Gram matrix. The w_i are genuine tangent vectors in the
parameter chart; they are never scalar labels for a desired measure. -/
def inducedGram {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (s : P6614.SpinTwoSource) (hbar GN : ℝ) {d : ℕ}
    (e : A → ℝ) (C : A → E4) (w : A → Fin d → A) (p : A) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => actualLowering s hbar GN (e p,C p)
    (fderiv ℝ C p (w p i)) (fderiv ℝ C p (w p j))

def inducedDensity {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (s : P6614.SpinTwoSource) (hbar GN : ℝ) {d : ℕ}
    (e : A → ℝ) (C : A → E4) (w : A → Fin d → A) (p : A) : ℝ :=
  Real.sqrt (inducedGram s hbar GN e C w p).det

/-- Induced d-volume density first-jet law, uniformly the same construction
for d=3 (hypersurface volume) and d=2 (surface area). Positivity is the usual
nondegenerate spacelike tangent admission, not an area/volume conclusion. -/
theorem actual_induced_density_firstJet
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (s : P6614.SpinTwoSource) (hbar GN : ℝ) {d : ℕ}
    (e : A → ℝ) (C : A → E4) (w : A → Fin d → A) (P : Set A)
    (hPo : IsOpen P) (he : ContDiffOn ℝ 1 e P) (hC : ContDiffOn ℝ 2 C P)
    (hw : ∀ i, ContDiffOn ℝ 1 (fun p => w p i) P)
    (hpos : ∀ p ∈ P, 0 < (inducedGram s hbar GN e C w p).det) :
    ContDiffOn ℝ 1 (inducedDensity s hbar GN e C w) P := by
  apply hPo.contDiffOn_iff.2
  intro p hp
  have hJ : ContDiffAt ℝ 1 (fderiv ℝ C) p :=
    (hC.contDiffAt (hPo.mem_nhds hp)).fderiv_right (by norm_num)
  have hmetric : ContDiffAt ℝ 1 (fun q => actualLowering s hbar GN (e q,C q)) p :=
    ((actualLowering_smooth s hbar GN).of_le (by simp)).contDiffAt.comp p
      ((he.contDiffAt (hPo.mem_nhds hp)).prodMk
        ((hC.contDiffAt (hPo.mem_nhds hp)).of_le (by norm_num)))
  have hgram : ∀ i j, ContDiffAt ℝ 1
      (fun q => inducedGram s hbar GN e C w q i j) p := by
    intro i j
    exact (hmetric.clm_apply (hJ.clm_apply ((hw i).contDiffAt (hPo.mem_nhds hp)))).clm_apply
      (hJ.clm_apply ((hw j).contDiffAt (hPo.mem_nhds hp)))
  have hdet : ContDiffAt ℝ 1 (fun q => (inducedGram s hbar GN e C w q).det) p := by
    simp_rw [Matrix.det_apply']
    apply ContDiffAt.sum
    intro σ hσ
    apply contDiffAt_const.mul
    apply contDiffAt_prod
    intro i hi
    exact hgram (σ i) i
  exact hdet.sqrt (hpos p hp).ne'
end ActualFourier

section InducedRegionIntegrals
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

private theorem compact_scalar_C1_extension
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (ρ : Y → ℝ) (Ω : Set Y) (hΩ : IsOpen Ω) (hρ : ContDiffOn ℝ 1 ρ Ω)
    (C : Set Y) (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
    ∃ (b : Y → ℝ) (U : Set Y), IsOpen U ∧ C ⊆ U ∧
      ContDiff ℝ 1 b ∧ EqOn b ρ U := by
  obtain ⟨V,hVo,hCV,hVΩ,hVc⟩ := exists_open_between_and_isCompact_closure hC hΩ hCΩ
  obtain ⟨χ,hχ,hχzero,hχrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ,Y))
      (s := C) (t := V) (n := (⊤ : ℕ∞)) hC.isClosed (by simpa [hVo.interior_eq] using hCV)
  have hχsmooth : ContDiff ℝ 1 (fun y => χ y) := χ.contMDiff.contDiff.of_le (by simp)
  obtain ⟨U,hUo,hCU,hUχ⟩ := eventually_nhdsSet_iff_exists.1 hχ
  let b : Y → ℝ := fun y => χ y*ρ y
  have hb : ContDiff ℝ 1 b := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ closure V
    · exact hχsmooth.contDiffAt.mul (hρ.contDiffAt (hΩ.mem_nhds (hVΩ hy)))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
      have hzV : z ∉ V := fun hz' => hz (subset_closure hz')
      simp [b,hχzero z hzV]
  exact ⟨b,U,hUo,hCU,hb,by intro y hy; simp [b,hUχ y hy]⟩

/-- A compact-domain derivative-under-integral law whose domination is EARNED
from joint C¹ regularity and compactness. No derivative-integral premise occurs. -/
theorem compact_integral_firstJet (ρ : ℝ × Z → ℝ) (hρ : ContDiff ℝ 1 ρ)
    (μ : Measure Z) [IsFiniteMeasureOnCompacts μ]
    (D : Set Z) (hD : IsCompact D) (e₀ : ℝ) :
    HasDerivAt (fun e => ∫ z in D, ρ (e,z) ∂μ)
      (∫ z in D, fderiv ℝ ρ (e₀,z) (1,0) ∂μ) e₀ := by
  let ν := μ.restrict D
  letI : IsFiniteMeasure ν := ⟨by simpa [ν] using hD.measure_lt_top (μ := μ)⟩
  let δρ : ℝ × Z → ℝ := fun p => fderiv ℝ ρ p (1,0)
  have hδ : Continuous δρ := (hρ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  let T := Icc (e₀-1) (e₀+1) ×ˢ D
  have hT : IsCompact T := isCompact_Icc.prod hD
  obtain ⟨M,hM⟩ := hT.bddAbove_image hδ.norm.continuousOn
  have hdiff (e : ℝ) (z : Z) : HasDerivAt (fun a => ρ (a,z)) (δρ (e,z)) e := by
    exact (hρ.differentiable_one (e,z)).hasFDerivAt.comp_hasDerivAt e
      ((hasDerivAt_id e).prodMk (hasDerivAt_const (x := e) (c := z)))
  have hmeas : ∀ᶠ e in 𝓝 e₀, AEStronglyMeasurable (fun z => ρ (e,z)) ν := by
    apply Filter.Eventually.of_forall
    intro e
    exact (hρ.continuous.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
  have hint : Integrable (fun z => ρ (e₀,z)) ν :=
    ContinuousOn.integrableOn_compact hD
      (hρ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hdmeas : AEStronglyMeasurable (fun z => δρ (e₀,z)) ν :=
    (hδ.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂ν, ∀ e ∈ Metric.ball e₀ 1, ‖δρ (e,z)‖ ≤ max 0 M := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    intro e he
    have heI : e ∈ Icc (e₀-1) (e₀+1) := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt] at he
      constructor <;> linarith [he.1,he.2]
    exact (hM ⟨(e,z),⟨heI,hz⟩,rfl⟩).trans (le_max_right _ _)
  have hdiffae : ∀ᵐ z ∂ν, ∀ e ∈ Metric.ball e₀ 1,
      HasDerivAt (fun a => ρ (a,z)) (δρ (e,z)) e :=
    Filter.Eventually.of_forall (fun z e _ => hdiff e z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun e z => ρ (e,z)) (F' := fun e z => δρ (e,z))
    (bound := fun _ => max 0 M) (μ := ν)
    (Metric.ball_mem_nhds e₀ (by norm_num)) hmeas hint hdmeas hbound
    (integrable_const _) hdiffae).2

/-- Local version on the ACTUAL geometric chart domain. A cutoff extends only
the integrand for the proof, and is returned by exact equality on a common
source neighborhood times the entire original compact region. -/
theorem local_compact_integral_firstJet (ρ : ℝ × Z → ℝ)
    (Ω : Set (ℝ × Z)) (hΩ : IsOpen Ω) (hρ : ContDiffOn ℝ 1 ρ Ω)
    (μ : Measure Z) [IsFiniteMeasureOnCompacts μ]
    (D : Set Z) (hD : IsCompact D) (e₀ : ℝ)
    (hDΩ : ∀ z ∈ D, (e₀,z) ∈ Ω) :
    HasDerivAt (fun e => ∫ z in D, ρ (e,z) ∂μ)
      (∫ z in D, fderiv ℝ ρ (e₀,z) (1,0) ∂μ) e₀ := by
  let C : Set (ℝ × Z) := {e₀} ×ˢ D
  have hC : IsCompact C := isCompact_singleton.prod hD
  have hCΩ : C ⊆ Ω := by
    rintro ⟨e,z⟩ ⟨he,hz⟩
    have heq : e=e₀ := Set.mem_singleton_iff.1 he
    subst e
    exact hDΩ z hz
  obtain ⟨b,U,hUo,hCU,hb,hbρ⟩ := compact_scalar_C1_extension ρ Ω hΩ hρ C hC hCΩ
  obtain ⟨I,W,hIo,hWo,heI,hDW,hIWU⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact ({e₀} : Set ℝ)) hD hUo hCU
  have hbint := compact_integral_firstJet b hb μ D hD e₀
  have hderiv : (∫ z in D, fderiv ℝ b (e₀,z) (1,0) ∂μ)=
      ∫ z in D, fderiv ℝ ρ (e₀,z) (1,0) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    have hzU : (e₀,z) ∈ U := hCU ⟨by simp,hz⟩
    have heq : b =ᶠ[𝓝 (e₀,z)] ρ := by
      filter_upwards [hUo.mem_nhds hzU] with p hp
      exact hbρ hp
    exact congrArg (fun L : (ℝ × Z) →L[ℝ] ℝ => L (1,0)) heq.fderiv_eq
  rw [hderiv] at hbint
  apply hbint.congr_of_eventuallyEq
  filter_upwards [hIo.mem_nhds (heI (by simp))] with e he
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
  exact (hbρ (hIWU ⟨he,hDW hz⟩)).symm

/-- Actual induced-volume/area integral return on the UNCHANGED compact
coordinate region. d=3 gives induced three-volume and d=2 induced two-area.
The metric is the checked physical g_e and the density is sqrt(det pullback g).
For a genuine geodesic endpoint C, its C² input is earned above. -/
theorem actual_induced_region_firstJet (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (d : ℕ) (C : ℝ × (Fin d → ℝ) → C2AmbientLorentzChartConnection.E4)
    (P : Set (ℝ × (Fin d → ℝ))) (hPo : IsOpen P) (hC : ContDiffOn ℝ 2 C P)
    (hpos : ∀ p ∈ P, 0 < (inducedGram s hbar GN Prod.fst C
      (fun _ i => ((0 : ℝ),Pi.single i 1)) p).det)
    (D : Set (Fin d → ℝ)) (hD : IsCompact D) (e₀ : ℝ)
    (hDP : ∀ z ∈ D, (e₀,z) ∈ P) :
    HasDerivAt (fun e => ∫ z in D, inducedDensity s hbar GN Prod.fst C
      (fun _ i => ((0 : ℝ),Pi.single i 1)) (e,z))
      (∫ z in D, fderiv ℝ (inducedDensity s hbar GN Prod.fst C
        (fun _ i => ((0 : ℝ),Pi.single i 1))) (e₀,z) (1,0)) e₀ := by
  apply local_compact_integral_firstJet _ P hPo _ volume D hD e₀ hDP
  exact actual_induced_density_firstJet s hbar GN Prod.fst C _ P hPo
    contDiff_fst.contDiffOn hC (fun _ => contDiff_const.contDiffOn) hpos

/-- The actual determinant-induced coordinate measure, with ordinary
Lebesgue reference measure in dimension d. For an injective geometric chart
this is precisely its induced d-volume; d=2 is area and d=3 is volume. -/
def inducedRegionMeasure (s : P6614.SpinTwoSource) (hbar GN : ℝ) (d : ℕ)
    (C : ℝ × (Fin d → ℝ) → C2AmbientLorentzChartConnection.E4) (e : ℝ) :
    Measure (Fin d → ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal
    (inducedDensity s hbar GN Prod.fst C (fun _ i => ((0 : ℝ),Pi.single i 1)) (e,z)))

theorem inducedRegionMeasure_real (s : P6614.SpinTwoSource) (hbar GN : ℝ) (d : ℕ)
    (C : ℝ × (Fin d → ℝ) → C2AmbientLorentzChartConnection.E4) (e : ℝ)
    (D : Set (Fin d → ℝ)) (hD : MeasurableSet D)
    (hi : IntegrableOn (fun z => inducedDensity s hbar GN Prod.fst C
      (fun _ i => ((0 : ℝ),Pi.single i 1)) (e,z)) D) :
    (inducedRegionMeasure s hbar GN d C e).real D=
      ∫ z in D, inducedDensity s hbar GN Prod.fst C
        (fun _ i => ((0 : ℝ),Pi.single i 1)) (e,z) := by
  rw [measureReal_def,inducedRegionMeasure,withDensity_apply _ hD]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun _ => Real.sqrt_nonneg _)) hi.aestronglyMeasurable).symm

/-- Actual induced-measure first variation on the fixed compact region. Both
the measure and its source first derivative are constructed; neither is an
arbitrary readout. Moving-ball/fixed-volume and Gaussian-tube limits remain
separate original geometric duties. -/
theorem actual_induced_region_measure_firstJet (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (d : ℕ) (C : ℝ × (Fin d → ℝ) → C2AmbientLorentzChartConnection.E4)
    (P : Set (ℝ × (Fin d → ℝ))) (hPo : IsOpen P) (hC : ContDiffOn ℝ 2 C P)
    (hpos : ∀ p ∈ P, 0 < (inducedGram s hbar GN Prod.fst C
      (fun _ i => ((0 : ℝ),Pi.single i 1)) p).det)
    (D : Set (Fin d → ℝ)) (hD : IsCompact D) (e₀ : ℝ)
    (hDP : ∀ z ∈ D, (e₀,z) ∈ P) :
    HasDerivAt (fun e => (inducedRegionMeasure s hbar GN d C e).real D)
      (∫ z in D, fderiv ℝ (inducedDensity s hbar GN Prod.fst C
        (fun _ i => ((0 : ℝ),Pi.single i 1))) (e₀,z) (1,0)) e₀ := by
  let ρ := inducedDensity s hbar GN Prod.fst C (fun _ i => ((0 : ℝ),Pi.single i 1))
  have hρ : ContDiffOn ℝ 1 ρ P := actual_induced_density_firstJet s hbar GN Prod.fst C _ P hPo
    contDiff_fst.contDiffOn hC (fun _ => contDiff_const.contDiffOn) hpos
  have hder := actual_induced_region_firstJet s hbar GN d C P hPo hC hpos D hD e₀ hDP
  obtain ⟨I,W,hIo,hWo,heI,hDW,hIWP⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact ({e₀} : Set ℝ)) hD hPo (by
      rintro ⟨e,z⟩ ⟨he,hz⟩
      have heq : e=e₀ := Set.mem_singleton_iff.1 he
      subst e
      exact hDP z hz)
  apply hder.congr_of_eventuallyEq
  filter_upwards [hIo.mem_nhds (heI (by simp))] with e he
  have hc : ContinuousOn (fun z => ρ (e,z)) D :=
    hρ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => hIWP ⟨he,hDW hz⟩)
  exact inducedRegionMeasure_real s hbar GN d C e D hD.measurableSet
    (ContinuousOn.integrableOn_compact hD hc)

/-- Final all-family induced-measure consumer. Initial/source derivatives of
the SAME geodesic endpoint are earned from its native C⁰/time-ODE data here;
they are not an extra chart-smoothness admission. The identical declaration
works in dimensions 3 and 2 and on every original compact coordinate region.
-/
theorem actual_fourier_geodesic_induced_measure_return
    (s : P6614.SpinTwoSource) (hbar GN : ℝ) (d : ℕ)
    (P : Set (ℝ × (Fin d → ℝ))) (hPo : IsOpen P)
    (center velocity : ℝ × (Fin d → ℝ) → C2AmbientLorentzChartConnection.E4)
    (hc : ContDiff ℝ 2 center) (hv : ContDiff ℝ 2 velocity)
    (u : (ℝ × (Fin d → ℝ)) → C(Time,Aug)) (hu : ContinuousOn u P)
    (r : (ℝ × (Fin d → ℝ)) → ℝ → Aug)
    (hr : ∀ p ∈ P, ∀ t : Time, r p t.val=u p t)
    (hinit : ∀ p ∈ P, u p tzero=(p.1,(center p,velocity p)))
    (hder : ∀ p ∈ P, ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (r p) (actualSpray s hbar GN (r p t)) t)
    (hmem : ∀ p ∈ P, range (u p) ⊆ actualLocus s hbar GN)
    (hpos : ∀ p ∈ P, 0 < (inducedGram s hbar GN Prod.fst
      (fun q => positionProjection (u q tone))
      (fun _ i => ((0 : ℝ),Pi.single i 1)) p).det)
    (D : Set (Fin d → ℝ)) (hD : IsCompact D) (e₀ : ℝ)
    (hDP : ∀ z ∈ D, (e₀,z) ∈ P) :
    HasDerivAt (fun e => (inducedRegionMeasure s hbar GN d
      (fun p => positionProjection (u p tone)) e).real D)
      (∫ z in D, fderiv ℝ (inducedDensity s hbar GN Prod.fst
        (fun p => positionProjection (u p tone))
        (fun _ i => ((0 : ℝ),Pi.single i 1))) (e₀,z) (1,0)) e₀ := by
  have ha : ContDiff ℝ 2 (fun p : ℝ × (Fin d → ℝ) => (p.1,(center p,velocity p))) :=
    contDiff_fst.prodMk (hc.prodMk hv)
  have hC := (actual_geodesic_endpoint_firstJet s hbar GN P hPo _ ha
    u hu r hr hinit hder hmem).1
  exact actual_induced_region_measure_firstJet s hbar GN d _ P hPo hC hpos D hD e₀ hDP
end InducedRegionIntegrals

end SixBirdsQGGR.Continuum.P6651

end
