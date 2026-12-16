import SixBirdsQGGR.Literature.ActualSourceOperatorHS
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! P6492: SOURCE CANDIDATE, UNCOMPILED AND UNCREDITED.
ROOT owns compilation. The physical coefficients, the genuine sup-norm Profile,
and its checked bounded Volterra transport are unchanged. The auxiliary finite
array below also has its ordinary sup norm. No Hilbert structure on Profile is
introduced. First-order number tensors are used only at each finite exterior;
the uniform estimate is proved independently at TWO vertices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter UniformSpace
open scoped InnerProductSpace TensorProduct BigOperators Topology ENNReal

namespace SixBirdsQGGR.Literature.ActualUniformPairRemainder
open ActualPhysicalSourceKernel ActualPhysicalModeCompression
open ActualPhysicalFourierState hiding Space
open ActualSourceTensorIntegral hiding PairTensor
open DimensionIndependentPhysicalSectors ActualQuadraticFieldLaw
open ActualSourceCovariance ActualSourceOperatorHS
open ActualOccupationEvolutionLimit ActualCutoffEvolutionMoments
open ActualConnectedSourceReturn ActualSourceSecondTaylorExpansion.Homogeneity
open ActualSourceOperatorHS.Exterior
open ActualTwoVertexKernel hiding Space
open BoundedVolterraEvolution

local instance remainderPairComplex : NormedSpace ℂ PairTensor := physicalPairComplex
local instance remainderPairModule : Module ℂ PairTensor := physicalPairModule
local instance remainderMomentumSfinite : SFinite momentumMeasure := by
  delta momentumMeasure
  infer_instance

abbrev OneOp := OneParticle →L[ℂ] OneParticle
abbrev ProfileOp := Profile →L[ℂ] Profile
abbrev PairArray := Fin 2 → Fin 2 → PairTensor

local instance remainderProfileOpNormed : NormedAddCommGroup ProfileOp :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance remainderProfileOpComplex : NormedSpace ℂ ProfileOp := inferInstance
local instance remainderProfileOpReal : NormedSpace ℝ ProfileOp := inferInstance
local instance remainderProfileOpTower : IsScalarTower ℝ ℂ ProfileOp := inferInstance

/-- Only the original physical input data, never a covariance or HS premise. -/
structure PhysicalData where
  c : ℝ
  mu : ℝ
  hbar : ℝ
  Lambda : ℝ
  R : ℝ
  B : ℝ
  T : ℝ
  g : ℝ
  hc : 0<c
  hmu : 0 < mu
  hhbar : 0<hbar
  hLambda : 0≤Lambda
  hR : 0<R
  hB : 0<B
  hT : 0≤T
  centers : Fin 4 → Space
  eta : Cutoff B
  chi : Space → ℝ
  hchi : Continuous chi
  hchi01 : ∀ k,0≤chi k ∧ chi k≤1

def source (d : PhysicalData) : Space → ℝ := regulated d.R d.centers d.eta
def phi (d : PhysicalData) : Space → ℝ := physicalSource d.c d.R d.centers d.eta
def coefficients (d : PhysicalData) : Coefficients d.T :=
  scaleCoefficients d.g (actualSourceCoefficients (c := d.c) (Lambda := d.Lambda)
    d.hmu d.hLambda d.chi d.hchi d.hchi01 d.hbar (phi d)
    (physicalSource_integrable d.hR d.hB d.centers d.eta))
def generator (d : PhysicalData) : Curves d.T ProfileOp :=
  profileGenerator d.hbar (coefficients d)
def transport (d : PhysicalData) (t : Window d.T) : ProfileOp :=
  profileTransport d.hT d.hbar (coefficients d) t
def primitiveConstant (d : PhysicalData) : ℝ :=
  12*|d.g| *(bandBound d.c d.mu d.Lambda)^2*(1+d.mu^2/2)

theorem generator_uniform (d : PhysicalData) (t : Window d.T) :
    ‖generator d t‖≤primitiveConstant d := by
  exact actualSphere_profileGenerator_uniform d.hc d.hmu d.hLambda d.hR d.hB
    d.centers d.eta d.chi d.hchi d.hchi01 d.hbar d.hhbar d.g t

private theorem primitiveConstant_nonneg (d : PhysicalData) : 0≤primitiveConstant d := by
  unfold primitiveConstant
  positivity

private theorem generator_norm (d : PhysicalData) : ‖generator d‖≤primitiveConstant d :=
  (ContinuousMap.norm_le _ (primitiveConstant_nonneg d)).2 (generator_uniform d)

def injection (j : Fin 2) : OneParticle →L[ℂ] Profile :=
  if j=0 then ContinuousLinearMap.inl ℂ OneParticle OneParticle
  else ContinuousLinearMap.inr ℂ OneParticle OneParticle
def projection (i : Fin 2) : Profile →L[ℂ] OneParticle :=
  if i=0 then ContinuousLinearMap.fst ℂ OneParticle OneParticle
  else ContinuousLinearMap.snd ℂ OneParticle OneParticle
def entry (A : ProfileOp) (i j : Fin 2) : OneOp :=
  (projection i).comp (A.comp (injection j))

private theorem entry_norm (A : ProfileOp) (i j : Fin 2) : ‖entry A i j‖≤‖A‖ := by
  have hp (z : Profile) : ‖projection i z‖≤‖z‖ := by
    fin_cases i
    · exact norm_fst_le z
    · exact norm_snd_le z
  have hi (f : OneParticle) : ‖injection j f‖=‖f‖ := by
    fin_cases j <;> simp (config := {congrConsts := false}) [injection,Prod.norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  exact (hp (A (injection j f))).trans (by simpa (config := {congrConsts := false}) only [hi] using A.le_opNorm (injection j f))

private theorem linear_prod_split {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (A : (E × F) →L[ℂ] G) (z : E × F) :
    A z=A (z.1,0)+A (0,z.2) := by
  have he : z=(z.1,0)+(0,z.2) := by ext <;> simp (config := {congrConsts := false})
  exact (congrArg A he).trans (map_add A _ _)

private theorem entry_comp (A B : ProfileOp) (i j : Fin 2) :
    entry (A.comp B) i j=∑ k : Fin 2,(entry A i k).comp (entry B k j) := by
  apply ContinuousLinearMap.ext
  intro f
  rw [Fin.sum_univ_two]
  change projection i (A (B (injection j f)))=
    projection i (A (((B (injection j f)).1),0))+
      projection i (A (0,((B (injection j f)).2)))
  exact (congrArg (projection i) (linear_prod_split A (B (injection j f)))).trans
    (map_add (projection i) _ _)

private theorem entry_ext {A B : ProfileOp} (h : ∀ i j,entry A i j=entry B i j) : A=B := by
  apply ContinuousLinearMap.ext
  intro z
  have hl : A (z.1,0)=B (z.1,0) := by
    apply Prod.ext
    · exact DFunLike.congr_fun (h 0 0) z.1
    · exact DFunLike.congr_fun (h 1 0) z.1
  have hr : A (0,z.2)=B (0,z.2) := by
    apply Prod.ext
    · exact DFunLike.congr_fun (h 0 1) z.2
    · exact DFunLike.congr_fun (h 1 1) z.2
  exact (linear_prod_split A z).trans
    ((congrArg₂ (fun x y : Profile => x+y) hl hr).trans (linear_prod_split B z).symm)

private theorem pairBlock_add (C D : PairTensor) : pairBlock (C+D)=pairBlock C+pairBlock D :=
  map_add pairBlockFamily C D
private theorem pairBlock_smul (a : ℂ) (C : PairTensor) : pairBlock (a • C)=a • pairBlock C :=
  map_smul pairBlockFamily a C
private theorem pairBlock_zero : pairBlock (0:PairTensor)=0 := map_zero pairBlockFamily
private theorem pairBlock_sum {ι:Type*} [Fintype ι] (D:ι → PairTensor) :
    pairBlock (∑ i,D i)=∑ i,pairBlock (D i) := map_sum pairBlockFamily D Finset.univ

theorem pairBlock_faithful : Function.Injective pairBlock := by
  intro C D h
  apply ext_inner_left ℂ
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    induction x using TensorProduct.induction_on with
    | zero => simp (config := {congrConsts := false}) only [Completion.coe_zero,inner_zero_left]
    | add x y hx hy => simp (config := {congrConsts := false}) only [Completion.coe_add,inner_add_left,hx,hy]
    | tmul f g =>
      have he := congrArg (fun L : OneOp => inner ℂ g (L (J f))) h
      simpa (config := {congrConsts := false}) only [pairBlock_apply,leftSlice_inner,J_involutive] using he

def representLinear : PairArray →ₗ[ℂ] ProfileOp where
  toFun D := ((pairBlock (D 0 0)).comp (projection 0)+
    (pairBlock (D 0 1)).comp (projection 1)).prod
    ((pairBlock (D 1 0)).comp (projection 0)+
    (pairBlock (D 1 1)).comp (projection 1))
  map_add' D E := by
    apply ContinuousLinearMap.ext
    intro z
    apply Prod.ext
    · change pairBlock (D 0 0+E 0 0) z.1+pairBlock (D 0 1+E 0 1) z.2=
        (pairBlock (D 0 0) z.1+pairBlock (D 0 1) z.2)+
          (pairBlock (E 0 0) z.1+pairBlock (E 0 1) z.2)
      rw [pairBlock_add,pairBlock_add,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply]
      abel
    · change pairBlock (D 1 0+E 1 0) z.1+pairBlock (D 1 1+E 1 1) z.2=
        (pairBlock (D 1 0) z.1+pairBlock (D 1 1) z.2)+
          (pairBlock (E 1 0) z.1+pairBlock (E 1 1) z.2)
      rw [pairBlock_add,pairBlock_add,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply]
      abel
  map_smul' a D := by
    apply ContinuousLinearMap.ext
    intro z
    apply Prod.ext
    · change pairBlock (a • D 0 0) z.1+pairBlock (a • D 0 1) z.2=
        a • (pairBlock (D 0 0) z.1+pairBlock (D 0 1) z.2)
      rw [pairBlock_smul,pairBlock_smul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_add]
    · change pairBlock (a • D 1 0) z.1+pairBlock (a • D 1 1) z.2=
        a • (pairBlock (D 1 0) z.1+pairBlock (D 1 1) z.2)
      rw [pairBlock_smul,pairBlock_smul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_add]

private theorem pairBlock_norm (C : PairTensor) : ‖pairBlock C‖≤‖C‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C)
  intro f
  simpa (config := {congrConsts := false}) only [J_norm,mul_comm] using leftSlice_bound (J f) C

private theorem representLinear_bound (D : PairArray) : ‖representLinear D‖≤2*‖D‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hd (i j : Fin 2) : ‖pairBlock (D i j)‖≤‖D‖ :=
    (pairBlock_norm _).trans ((norm_le_pi_norm (D i) j).trans (norm_le_pi_norm D i))
  apply max_le
  all_goals
    apply (norm_add_le _ _).trans
    have hz0 : ‖z.1‖≤‖z‖ := norm_fst_le z
    have hz1 : ‖z.2‖≤‖z‖ := norm_snd_le z
    simpa (config := {congrConsts := false}) [representLinear,projection,two_mul,add_mul] using
      add_le_add (((pairBlock (D _ 0)).le_of_opNorm_le (hd _ 0) z.1).trans
        (mul_le_mul_of_nonneg_left hz0 (norm_nonneg D)))
        (((pairBlock (D _ 1)).le_of_opNorm_le (hd _ 1) z.2).trans
        (mul_le_mul_of_nonneg_left hz1 (norm_nonneg D)))

def represent : PairArray →L[ℂ] ProfileOp :=
  representLinear.mkContinuous 2 representLinear_bound

private theorem represent_apply (D:PairArray) (z:Profile) :
    represent D z=(pairBlock (D 0 0) z.1+pairBlock (D 0 1) z.2,
      pairBlock (D 1 0) z.1+pairBlock (D 1 1) z.2) := rfl

@[simp] theorem represent_entry (D : PairArray) (i j : Fin 2) :
    entry (represent D) i j=pairBlock (D i j) := by
  apply ContinuousLinearMap.ext
  intro f
  fin_cases i
  · fin_cases j
    · change pairBlock (D 0 0) f+pairBlock (D 0 1) 0=pairBlock (D 0 0) f
      rw [map_zero,add_zero]
    · change pairBlock (D 0 0) 0+pairBlock (D 0 1) f=pairBlock (D 0 1) f
      rw [map_zero,zero_add]
  · fin_cases j
    · change pairBlock (D 1 0) f+pairBlock (D 1 1) 0=pairBlock (D 1 0) f
      rw [map_zero,add_zero]
    · change pairBlock (D 1 0) 0+pairBlock (D 1 1) f=pairBlock (D 1 1) f
      rw [map_zero,zero_add]

theorem represent_faithful : Function.Injective represent := by
  intro D E h
  funext i j
  apply pairBlock_faithful
  simpa using congrArg (fun A => entry A i j) h

private def outputAction : OneOp →L[ℂ] (PairTensor →L[ℂ] PairTensor) :=
  tensorRight (ContinuousLinearMap.id ℂ OneParticle)

private theorem outputAction_bound (A:OneOp) : ‖outputAction A‖≤‖A‖ := by
  change ‖HilbertTensor.map (ContinuousLinearMap.id ℂ OneParticle) A‖≤‖A‖
  exact (HilbertTensor.norm_map_le_op _ _).trans
    ((mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (norm_nonneg A)).trans_eq (one_mul _))

private theorem outputAction_represents (A : OneOp) (D : PairTensor) :
    pairBlock (outputAction A D)=A.comp (pairBlock D) := by
  have hi : transposeOp (ContinuousLinearMap.id ℂ OneParticle)=ContinuousLinearMap.id ℂ OneParticle := by
    apply ContinuousLinearMap.ext
    intro f
    simp (config := {congrConsts := false}) [transposeOp_apply]
  simpa (config := {congrConsts := false}) [outputAction,outerTensor,hi] using
    outerTensor_pairBlock A (ContinuousLinearMap.id ℂ OneParticle) D

def leftActionLinear (A : ProfileOp) : PairArray →ₗ[ℂ] PairArray where
  toFun D i j := ∑ k : Fin 2,outputAction (entry A i k) (D k j)
  map_add' D E := by funext i j; simp (config := {congrConsts := false}) [map_add,Finset.sum_add_distrib]
  map_smul' a D := by funext i j; simp (config := {congrConsts := false}) [map_smul,Finset.smul_sum]

private theorem leftAction_bound (A : ProfileOp) (D : PairArray) :
    ‖leftActionLinear A D‖≤(2*‖A‖)*‖D‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  calc
    _ ≤ ∑ k : Fin 2,‖outputAction (entry A i k) (D k j)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 2,‖A‖*‖D‖ := by
      apply Finset.sum_le_sum
      intro k _
      have hd : ‖D k j‖≤‖D‖ := (norm_le_pi_norm (D k) j).trans (norm_le_pi_norm D k)
      calc
        _ ≤ ‖outputAction (entry A i k)‖*‖D k j‖ :=
          (outputAction (entry A i k)).le_opNorm _
        _ ≤ ‖entry A i k‖*‖D k j‖ :=
          mul_le_mul_of_nonneg_right (outputAction_bound _) (norm_nonneg _)
        _ ≤ ‖A‖*‖D‖ := mul_le_mul (entry_norm A i k) hd (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp (config := {congrConsts := false}) [Fin.sum_univ_two]; ring

def leftAction (A : ProfileOp) : PairArray →L[ℂ] PairArray :=
  (leftActionLinear A).mkContinuous (2*‖A‖) (leftAction_bound A)

private theorem leftAction_apply (A:ProfileOp) (D:PairArray) (i j:Fin 2) :
    leftAction A D i j=∑ k:Fin 2,outputAction (entry A i k) (D k j) := rfl

theorem leftAction_represents (A : ProfileOp) (D : PairArray) :
    represent (leftAction A D)=A.comp (represent D) := by
  apply entry_ext
  intro i j
  rw [represent_entry,entry_comp]
  rw [leftAction_apply,pairBlock_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [outputAction_represents,represent_entry]

private def leftActionFamily : ProfileOp →L[ℂ] (PairArray →L[ℂ] PairArray) :=
  ({ toFun := leftAction
     map_add' := by intro A B; ext D i j; simp (config := {congrConsts := false}) [leftAction,leftActionLinear,entry,
       map_add,ContinuousLinearMap.comp_add,ContinuousLinearMap.add_comp,Finset.sum_add_distrib]
     map_smul' := by intro a A; ext D i j; simp (config := {congrConsts := false}) [leftAction,leftActionLinear,entry,
       map_smul,Finset.smul_sum] } : ProfileOp →ₗ[ℂ] (PairArray →L[ℂ] PairArray)).mkContinuous 2
    (fun A => ContinuousLinearMap.opNorm_le_bound _ (by positivity) (leftAction_bound A))

def tensorGenerator (d : PhysicalData) : Curves d.T (PairArray →L[ℂ] PairArray) :=
  ⟨fun t => leftAction (generator d t),leftActionFamily.continuous.comp (generator d).continuous⟩

theorem tensorGenerator_uniform (d : PhysicalData) :
    ‖tensorGenerator d‖≤2*primitiveConstant d := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (primitiveConstant_nonneg d))).2
  intro t
  exact (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (leftAction_bound (generator d t))).trans
    (mul_le_mul_of_nonneg_left (generator_uniform d t) (by norm_num))

/- Finite-B primitive tensor representatives. Their L1 bound is deliberately
NOT used in any uniform estimate. P6497 BLOCK006: UNCOMPILED/UNCREDITED. -/
def wave (d : PhysicalData) (i : Fin 2) (a : Bool) (t : ℝ) : OneParticle →L[ℂ] Position :=
  if i=0 then conjugateBandWave (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t
  else bandWave (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t
def vector (d : PhysicalData) (i : Fin 2) (a : Bool) (z : ℝ × Space) : OneParticle :=
  let v := if a then highVector (c := d.c) (Lambda := d.Lambda) d.hmu d.chi d.hchi z
    else lowVector (c := d.c) (Lambda := d.Lambda) d.hmu d.chi d.hchi z
  if i=0 then J v else v
def legTensor (d : PhysicalData) (i j : Fin 2) (a : Bool) (t : ℝ) : PairTensor :=
  ∫ x, (source d x : ℂ) • HilbertTensor.tmul (J (vector d j a (t,x))) (vector d i a (t,x))
def weight (d : PhysicalData) (i j : Fin 2) (a : Bool) : ℂ :=
  if a then 1 else if i=j then -(d.mu^2/2:ℂ) else (d.mu^2/2:ℂ)
def rowScale (d : PhysicalData) (i : Fin 2) : ℂ :=
  (if i=0 then -1 else 1)*(2*(d.g:ℂ)*(d.hbar:ℂ)*phaseRate d.hbar)
def primitiveTensor (d : PhysicalData) (t : ℝ) : PairArray :=
  fun i j => rowScale d i • ∑ a : Bool, weight d i j a • legTensor d i j a t

private theorem primitive_transpose_smul (a : ℂ) (A : OneOp) :
    transposeOp (a • A)=a • transposeOp A := by
  change transposeFamily (a • A)=a • transposeFamily A
  exact map_smul transposeFamily a A
private theorem primitive_transpose_sub (A B : OneOp) :
    transposeOp (A-B)=transposeOp A-transposeOp B := by
  change transposeFamily (A-B)=transposeFamily A-transposeFamily B
  exact map_sub transposeFamily A B

private theorem primitive_star_real (r : ℝ) : star (r:ℂ)=(r:ℂ) :=
  Complex.conj_ofReal r
private theorem primitive_star_inner (f g : OneParticle) :
    star (inner ℂ f g)=inner ℂ g f := inner_conj_symm g f
private theorem primitive_entry_apply (A : ProfileOp) (i j : Fin 2) (f : OneParticle) :
    entry A i j f=projection i (A (injection j f)) := rfl

private def vectorBound (d : PhysicalData) : ℝ :=
  lowBound d.mu d.Lambda+highBound d.c d.mu d.Lambda
private theorem primitive_lowBound_nonneg (d : PhysicalData) : 0≤lowBound d.mu d.Lambda :=
  mul_nonneg (rootCutMass_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
private theorem primitive_highBound_nonneg (d : PhysicalData) : 0≤highBound d.c d.mu d.Lambda :=
  mul_nonneg (rootCutMass_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
private theorem vectorBound_nonneg (d : PhysicalData) : 0≤vectorBound d :=
  add_nonneg (primitive_lowBound_nonneg d) (primitive_highBound_nonneg d)
private theorem vector_bound (d : PhysicalData) (i : Fin 2) (a : Bool) (z : ℝ × Space) :
    ‖vector d i a z‖≤vectorBound d := by
  have hv := vector_bounds (c := d.c) (Lambda := d.Lambda)
    d.hmu d.hLambda d.chi d.hchi d.hchi01 z
  have hl := primitive_lowBound_nonneg d
  have hh := primitive_highBound_nonneg d
  cases a <;> by_cases hi : i=0
  all_goals
    simp (config := {congrConsts := false}) only [vector,hi,if_true,if_false,Bool.false_eq_true,reduceIte,J_norm]
    unfold vectorBound
    linarith [hv.1,hv.2]
private theorem vector_continuous (d : PhysicalData) (i : Fin 2) (a : Bool) :
    Continuous (vector d i a) := by
  cases a with
  | false =>
    have hl := lowVector_continuous (c := d.c) (Lambda := d.Lambda) d.hmu d.chi d.hchi
    change Continuous (fun z : ℝ × Space => if i=0 then
      J (lowVector (c := d.c) (Lambda := d.Lambda) d.hmu d.chi d.hchi z)
      else lowVector (c := d.c) (Lambda := d.Lambda) d.hmu d.chi d.hchi z)
    by_cases hi : i=0
    · simp (config := {congrConsts := false}) only [hi,if_true]
      exact conjugation.continuous.comp hl
    · simp (config := {congrConsts := false}) only [hi,if_false]
      exact hl
  | true =>
    have hh := highVector_continuous (c := d.c) (Lambda := d.Lambda) d.hmu d.chi d.hchi
    change Continuous (fun z : ℝ × Space => if i=0 then
      J (highVector (c := d.c) (Lambda := d.Lambda) d.hmu d.chi d.hchi z)
      else highVector (c := d.c) (Lambda := d.Lambda) d.hmu d.chi d.hchi z)
    by_cases hi : i=0
    · simp (config := {congrConsts := false}) only [hi,if_true]
      exact conjugation.continuous.comp hh
    · simp (config := {congrConsts := false}) only [hi,if_false]
      exact hh

private theorem primitive_leg_product_continuous (d : PhysicalData) (i j : Fin 2) (a : Bool) :
    Continuous (fun z : ℝ × Space =>
      HilbertTensor.tmul (J (vector d j a z)) (vector d i a z)) := by
  let tm : OneParticle →L[ℂ] (OneParticle →L[ℂ] PairTensor) :=
    HilbertTensor.tmul (E := OneParticle) (F := OneParticle)
  have hj : Continuous (fun z : ℝ × Space => J (vector d j a z)) :=
    conjugation.continuous.comp (vector_continuous d j a)
  have ht : Continuous (fun z : ℝ × Space => tm (J (vector d j a z))) :=
    tm.continuous.comp hj
  exact ht.clm_apply (vector_continuous d i a)

private theorem primitive_leg_integrand_bound (d : PhysicalData) (i j : Fin 2)
    (a : Bool) (t : ℝ) (x : Space) :
    ‖(source d x:ℂ) •
      HilbertTensor.tmul (J (vector d j a (t,x))) (vector d i a (t,x))‖ ≤
        ‖source d x‖*(vectorBound d)^2 := by
  rw [norm_smul,HilbertTensor.norm_tmul,J_norm,Complex.norm_real]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [pow_two]
  exact mul_le_mul (vector_bound d j a (t,x)) (vector_bound d i a (t,x))
    (norm_nonneg _) (vectorBound_nonneg d)

private theorem legIntegrand_integrable (d : PhysicalData) (i j : Fin 2) (a : Bool) (t : ℝ) :
    Integrable (fun x => (source d x:ℂ) •
      HilbertTensor.tmul (J (vector d j a (t,x))) (vector d i a (t,x))) := by
  have hv : Integrable (source d) volume := regulated_integrable d.hR d.hB d.centers d.eta
  have hc : Continuous (fun x : Space =>
      HilbertTensor.tmul (J (vector d j a (t,x))) (vector d i a (t,x))) :=
    (primitive_leg_product_continuous d i j a).comp
      ((continuous_const : Continuous (fun _ : Space => t)).prodMk continuous_id)
  exact (hv.norm.mul_const ((vectorBound d)^2)).mono'
    (hv.ofReal.aestronglyMeasurable.smul hc.aestronglyMeasurable)
    (Eventually.of_forall (primitive_leg_integrand_bound d i j a t))

theorem primitiveTensor_continuous (d : PhysicalData) : Continuous (primitiveTensor d) := by
  have hl (i j : Fin 2) (a : Bool) : Continuous (legTensor d i j a) := by
    change Continuous (fun t : ℝ => ∫ x, (source d x:ℂ) •
      HilbertTensor.tmul (J (vector d j a (t,x))) (vector d i a (t,x)))
    apply continuous_of_dominated (μ := volume)
      (fun t => (legIntegrand_integrable d i j a t).aestronglyMeasurable)
      (fun t => Eventually.of_forall (primitive_leg_integrand_bound d i j a t))
      ((show Integrable (source d) volume from
        regulated_integrable d.hR d.hB d.centers d.eta).norm.mul_const ((vectorBound d)^2))
    exact Eventually.of_forall (fun x =>
      ((primitive_leg_product_continuous d i j a).comp
        (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ => x)))).const_smul _)
  change Continuous (fun t : ℝ => fun i j : Fin 2 =>
    rowScale d i • ∑ a : Bool,weight d i j a • legTensor d i j a t)
  exact continuous_pi (fun i => continuous_pi (fun j =>
    (continuous_finset_sum _ (fun a _ => (hl i j a).const_smul _)).const_smul _))

private theorem primitive_wave_one_vector_ae (d : PhysicalData) (a : Bool) (t : ℝ)
    (f : OneParticle) :
    (wave d 1 a t f : Space → ℂ)=ᵐ[volume]
      fun x => inner ℂ (vector d 1 a (t,x)) f := by
  cases a with
  | false =>
    have hq := bandWave_ae (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 false t f
    filter_upwards [hq] with x hx
    change ((bandWave (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 false t f) x)=
      inner ℂ (lowVector (c := d.c) (Lambda := d.Lambda) d.hmu d.chi d.hchi (t,x)) f
    rw [inner_lowVector]
    exact hx
  | true =>
    have hq := bandWave_ae (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 true t f
    filter_upwards [hq] with x hx
    change ((bandWave (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 true t f) x)=
      inner ℂ (highVector (c := d.c) (Lambda := d.Lambda) d.hmu d.chi d.hchi (t,x)) f
    rw [inner_highVector]
    exact hx

private theorem primitive_wave_zero_apply (d : PhysicalData) (a : Bool) (t : ℝ)
    (f : OneParticle) : wave d 0 a t f=star (wave d 1 a t (J f)) := rfl

private theorem wave_vector_ae (d : PhysicalData) (i : Fin 2) (a : Bool) (t : ℝ) (f : OneParticle) :
    (wave d i a t f : Space → ℂ)=ᵐ[volume] fun x => inner ℂ (vector d i a (t,x)) f := by
  by_cases hi : i=0
  · subst i
    filter_upwards [Lp.coeFn_star (wave d 1 a t (J f)),
      primitive_wave_one_vector_ae d a t (J f)] with x hx hq
    rw [primitive_wave_zero_apply]
    change (star (wave d 1 a t (J f))) x=inner ℂ (J (vector d 1 a (t,x))) f
    calc
      _ = star ((wave d 1 a t (J f)) x) := hx
      _ = star (inner ℂ (vector d 1 a (t,x)) (J f)) := congrArg star hq
      _ = inner ℂ (J f) (vector d 1 a (t,x)) := primitive_star_inner _ _
      _ = _ := J_inner_flip f (vector d 1 a (t,x))
  · have hq := primitive_wave_one_vector_ae d a t f
    simpa (config := {congrConsts := false}) only [wave,vector,if_neg hi,show (1 : Fin 2)≠0 by decide,if_false] using hq

private def sourceMul (d : PhysicalData) : Position →L[ℂ] Position :=
  sourceMultiplication (source d) (regulated_integrable d.hR d.hB d.centers d.eta) 3
    (regulated_bound d.hR d.centers d.eta)
private def sandwich (d : PhysicalData) (i j : Fin 2) (a : Bool) (t : ℝ) : OneOp :=
  (wave d i a t).adjoint.comp ((sourceMul d).comp (wave d j a t))

private theorem primitive_sourceMul_ae (d : PhysicalData) (f : Position) :
    (sourceMul d f : Space → ℂ)=ᵐ[volume] fun x => (source d x:ℂ)*f x := by
  have hPhi : Integrable (source d) volume :=
    regulated_integrable d.hR d.hB d.centers d.eta
  have hM : ∀ᵐ x : Space ∂volume, ‖(source d x:ℂ)‖≤3 := by
    exact Eventually.of_forall (fun x => by
      simpa (config := {congrConsts := false}) only [Complex.norm_real,Real.norm_eq_abs] using
        regulated_bound d.hR d.centers d.eta x)
  exact mulL2_ae volume (fun x : Space => (source d x:ℂ))
    hPhi.ofReal.aestronglyMeasurable 3 hM f

private theorem primitive_sandwich_inner (d : PhysicalData) (i j : Fin 2) (a : Bool)
    (t : ℝ) (h f : OneParticle) :
    inner ℂ h (sandwich d i j a t f)=
      ∫ x,star ((wave d i a t h) x)*(source d x:ℂ)*((wave d j a t f) x) := by
  change inner ℂ h ((wave d i a t).adjoint (sourceMul d (wave d j a t f)))=_
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [primitive_sourceMul_ae d (wave d j a t f)] with x hx
  rw [hx,RCLike.inner_apply']
  simp (config := {congrConsts := false}) only [starRingEnd_apply]
  ring

theorem legTensor_represents (d : PhysicalData) (i j : Fin 2) (a : Bool) (t : ℝ) :
    pairBlock (legTensor d i j a t)=sandwich d i j a t := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro h
  let L : PairTensor →L[ℂ] ℂ := (innerSL ℂ h).comp
    ((ContinuousLinearMap.apply ℂ OneParticle f).comp pairBlockFamily)
  change L (∫ x, (source d x:ℂ) •
    HilbertTensor.tmul (J (vector d j a (t,x))) (vector d i a (t,x)))=_
  rw [← L.integral_comp_comm (legIntegrand_integrable d i j a t)]
  change (∫ x,inner ℂ h (pairBlock ((source d x:ℂ) •
    HilbertTensor.tmul (J (vector d j a (t,x))) (vector d i a (t,x))) f))=_
  rw [primitive_sandwich_inner]
  apply integral_congr_ae
  filter_upwards [wave_vector_ae d i a t h,wave_vector_ae d j a t f] with x hh hf
  simp (config := {congrConsts := false}) only [pairBlock_smul,ContinuousLinearMap.smul_apply,pairBlock_apply,leftSlice_tmul,
    J_inner,inner_smul_right]
  rw [hh,hf,primitive_star_inner]
  ring

private theorem primitive_sourceMul_inner (d : PhysicalData) (u v : Position) :
    inner ℂ (sourceMul d u) v=inner ℂ u (sourceMul d v) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [primitive_sourceMul_ae d u,primitive_sourceMul_ae d v] with x hu hv
  rw [hu,hv]
  simp (config := {congrConsts := false}) only [RCLike.inner_apply',starRingEnd_apply,star_mul,primitive_star_real]
  ring

private theorem sandwich_adjoint (d : PhysicalData) (i j : Fin 2) (a : Bool) (t : ℝ) :
    (sandwich d i j a t).adjoint=sandwich d j i a t := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro h
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ ((wave d i a t).adjoint (sourceMul d (wave d j a t h))) f=
    inner ℂ h ((wave d j a t).adjoint (sourceMul d (wave d i a t f)))
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  exact primitive_sourceMul_inner d _ _

private theorem sandwich_transpose (d : PhysicalData) (a : Bool) (t : ℝ) :
    transposeOp (sandwich d 1 1 a t)=sandwich d 0 0 a t := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro h
  rw [transposeOp_apply,sandwich_adjoint]
  have hj : inner ℂ h (J (sandwich d 1 1 a t (J f)))=
      inner ℂ (sandwich d 1 1 a t (J f)) (J h) := by
    simpa (config := {congrConsts := false}) only [J_involutive] using J_inner (J h) (sandwich d 1 1 a t (J f))
  rw [hj,← ContinuousLinearMap.adjoint_inner_right (sandwich d 1 1 a t) (J f) (J h),
    sandwich_adjoint,primitive_sandwich_inner,primitive_sandwich_inner]
  have hf : (wave d 0 a t f : Space → ℂ)=ᵐ[volume]
      fun x => star ((wave d 1 a t (J f)) x) := by
    rw [primitive_wave_zero_apply]
    exact Lp.coeFn_star _
  have hh : (wave d 0 a t h : Space → ℂ)=ᵐ[volume]
      fun x => star ((wave d 1 a t (J h)) x) := by
    rw [primitive_wave_zero_apply]
    exact Lp.coeFn_star _
  apply integral_congr_ae
  filter_upwards [hf,hh] with x h1 h2
  rw [h1,h2,star_star]
  ring

private def primitive_sourceNumber (d : PhysicalData) (t : ℝ) : OneOp :=
  numberOperator (c := d.c) (Lambda := d.Lambda) d.hmu d.chi d.hchi d.hbar (phi d) t
private def primitive_sourcePair (d : PhysicalData) (t : ℝ) : PairTensor :=
  pairTensor (c := d.c) (Lambda := d.Lambda) d.hmu d.chi d.hchi d.hbar (phi d) t

private theorem primitive_physicalSourceMul (d : PhysicalData) :
    sourceMultiplication (phi d) (physicalSource_integrable d.hR d.hB d.centers d.eta)
      (3*d.c^2) (physicalSource_bound d.hR d.centers d.eta)=
        (d.c^2:ℂ) • sourceMul d := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hp : (sourceMultiplication (phi d)
      (physicalSource_integrable d.hR d.hB d.centers d.eta) (3*d.c^2)
      (physicalSource_bound d.hR d.centers d.eta) f : Space → ℂ)=ᵐ[volume]
        fun x => (phi d x:ℂ)*f x := mulL2_ae volume _ _ _ _ f
  filter_upwards [hp,primitive_sourceMul_ae d f,
    Lp.coeFn_smul (d.c^2:ℂ) (sourceMul d f)] with x h1 h2 h3
  change (sourceMultiplication (phi d)
    (physicalSource_integrable d.hR d.hB d.centers d.eta) (3*d.c^2)
    (physicalSource_bound d.hR d.centers d.eta) f) x=
      ((d.c^2:ℂ) • sourceMul d f) x
  change ((d.c^2:ℂ) • sourceMul d f) x=(d.c^2:ℂ)*(sourceMul d f) x at h3
  rw [h1,h3,h2]
  change ((d.c^2*source d x:ℝ):ℂ)*f x=(d.c^2:ℂ)*((source d x:ℂ)*f x)
  push_cast
  ring

private theorem primitive_prefactor_scale (d : PhysicalData) :
    (prefactor d.c d.hbar:ℂ)*(d.c^2:ℂ)=2*(d.hbar:ℂ) := by
  have hc : (d.c:ℂ)≠0 := Complex.ofReal_ne_zero.mpr d.hc.ne'
  change ((2*d.hbar/d.c^2:ℝ):ℂ)*(d.c^2:ℂ)=2*(d.hbar:ℂ)
  push_cast
  field_simp [hc] <;> ring

private theorem primitive_number_sandwich (d : PhysicalData) (t : ℝ) :
    primitive_sourceNumber d t=(2*(d.hbar:ℂ)) •
      (sandwich d 1 1 true t-(d.mu^2/2:ℂ) • sandwich d 1 1 false t) := by
  have hA := actual_number_fourier_identity (c := d.c) d.hmu d.hLambda
    d.chi d.hchi d.hchi01 d.hbar (phi d)
    (physicalSource_integrable d.hR d.hB d.centers d.eta) (3*d.c^2)
    (physicalSource_bound d.hR d.centers d.eta) t
  change numberOperator (c := d.c) (Lambda := d.Lambda)
    d.hmu d.chi d.hchi d.hbar (phi d) t=_
  rw [hA]
  change (prefactor d.c d.hbar:ℂ) •
    ((wave d 1 true t).adjoint.comp
      ((sourceMultiplication (phi d) (physicalSource_integrable d.hR d.hB d.centers d.eta)
        (3*d.c^2) (physicalSource_bound d.hR d.centers d.eta)).comp (wave d 1 true t))-
      (d.mu^2/2:ℂ) • (wave d 1 false t).adjoint.comp
      ((sourceMultiplication (phi d) (physicalSource_integrable d.hR d.hB d.centers d.eta)
        (3*d.c^2) (physicalSource_bound d.hR d.centers d.eta)).comp (wave d 1 false t)))=_
  simp (config := {congrConsts := false}) only [primitive_physicalSourceMul,ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp]
  change (prefactor d.c d.hbar:ℂ) •
    ((d.c^2:ℂ) • sandwich d 1 1 true t-
      (d.mu^2/2:ℂ) • ((d.c^2:ℂ) • sandwich d 1 1 false t))=_
  calc
    _ = ((prefactor d.c d.hbar:ℂ)*(d.c^2:ℂ)) •
        (sandwich d 1 1 true t-(d.mu^2/2:ℂ) • sandwich d 1 1 false t) := by module
    _ = _ := by rw [primitive_prefactor_scale]

private theorem primitive_pair_sandwich (d : PhysicalData) (t : ℝ) :
    pairBlock (primitive_sourcePair d t)=-(2*(d.hbar:ℂ)) •
      (sandwich d 1 0 true t+(d.mu^2/2:ℂ) • sandwich d 1 0 false t) := by
  have hC := actual_pair_fourier_identity (c := d.c) d.hmu d.hLambda
    d.chi d.hchi d.hchi01 d.hbar (phi d)
    (physicalSource_integrable d.hR d.hB d.centers d.eta) (3*d.c^2)
    (physicalSource_bound d.hR d.centers d.eta) t
  change pairBlock (pairTensor (c := d.c) (Lambda := d.Lambda)
    d.hmu d.chi d.hchi d.hbar (phi d) t)=_
  rw [hC]
  change -(prefactor d.c d.hbar:ℂ) •
    ((wave d 1 true t).adjoint.comp
      ((sourceMultiplication (phi d) (physicalSource_integrable d.hR d.hB d.centers d.eta)
        (3*d.c^2) (physicalSource_bound d.hR d.centers d.eta)).comp (wave d 0 true t))+
      (d.mu^2/2:ℂ) • (wave d 1 false t).adjoint.comp
      ((sourceMultiplication (phi d) (physicalSource_integrable d.hR d.hB d.centers d.eta)
        (3*d.c^2) (physicalSource_bound d.hR d.centers d.eta)).comp (wave d 0 false t)))=_
  simp (config := {congrConsts := false}) only [primitive_physicalSourceMul,ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp]
  change -(prefactor d.c d.hbar:ℂ) •
    ((d.c^2:ℂ) • sandwich d 1 0 true t+
      (d.mu^2/2:ℂ) • ((d.c^2:ℂ) • sandwich d 1 0 false t))=_
  calc
    _ = -((prefactor d.c d.hbar:ℂ)*(d.c^2:ℂ)) •
        (sandwich d 1 0 true t+(d.mu^2/2:ℂ) • sandwich d 1 0 false t) := by module
    _ = _ := by rw [primitive_prefactor_scale]

private theorem primitive_transpose_number (d : PhysicalData) (t : ℝ) :
    transposeOp (primitive_sourceNumber d t)=(2*(d.hbar:ℂ)) •
      (sandwich d 0 0 true t-(d.mu^2/2:ℂ) • sandwich d 0 0 false t) := by
  rw [primitive_number_sandwich,primitive_transpose_smul,primitive_transpose_sub,
    primitive_transpose_smul,sandwich_transpose,sandwich_transpose]

private theorem primitive_pair_adjoint (d : PhysicalData) (t : ℝ) :
    (pairBlock (primitive_sourcePair d t)).adjoint=-(2*(d.hbar:ℂ)) •
      (sandwich d 0 1 true t+(d.mu^2/2:ℂ) • sandwich d 0 1 false t) := by
  have hh : star (-(2*(d.hbar:ℂ)))=-(2*(d.hbar:ℂ)) := by simp
  have hm : star (d.mu^2/2:ℂ)=(d.mu^2/2:ℂ) := by simp
  rw [primitive_pair_sandwich,map_smulₛₗ,map_add,map_smulₛₗ]
  simp (config := {congrConsts := false}) only [starRingEnd_apply,hh,hm,sandwich_adjoint]

/- Typed reduction of the OLD profileGenerator. The proof is definitionally
the checked coefficients and generator; no generator equation is an input. -/
private theorem primitive_generator_apply (d : PhysicalData) (t : Window d.T) (z : Profile) :
    generator d t z=(-phaseRate d.hbar) •
      (transposeOp ((d.g:ℂ) • primitive_sourceNumber d t) z.1-
          (pairBlock ((d.g:ℂ) • primitive_sourcePair d t)).adjoint z.2,
        pairBlock ((d.g:ℂ) • primitive_sourcePair d t) z.1-
          ((d.g:ℂ) • primitive_sourceNumber d t) z.2) := rfl

private theorem primitive_generator_entry (d : PhysicalData) (t : Window d.T) (i j : Fin 2) :
    entry (generator d t) i j=
      if i=0 then
        if j=0 then (-phaseRate d.hbar) • transposeOp ((d.g:ℂ) • primitive_sourceNumber d t)
        else phaseRate d.hbar • (pairBlock ((d.g:ℂ) • primitive_sourcePair d t)).adjoint
      else
        if j=0 then (-phaseRate d.hbar) • pairBlock ((d.g:ℂ) • primitive_sourcePair d t)
        else phaseRate d.hbar • ((d.g:ℂ) • primitive_sourceNumber d t) := by
  fin_cases i <;> fin_cases j
  all_goals
    simp (config := {congrConsts := false}) only [Fin.mk_zero,Fin.mk_one]
    apply ContinuousLinearMap.ext
    intro f
    rw [primitive_entry_apply,primitive_generator_apply]
    simp (config := {congrConsts := false}) only [injection,projection,Fin.isValue,reduceIte,ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
      show (1 : Fin 2)≠0 by decide,show (0 : Fin 2)≠1 by decide,
      map_zero,sub_zero,zero_sub,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_neg,Prod.snd_neg,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply,smul_neg,neg_smul,neg_neg]

theorem generator_entry_formula (d : PhysicalData) (t : Window d.T) (i j : Fin 2) :
    entry (generator d t) i j=rowScale d i •
      ∑ a : Bool,weight d i j a • sandwich d i j a t := by
  rw [primitive_generator_entry]
  fin_cases i <;> fin_cases j
  all_goals simp (config := {congrConsts := false}) only [Fin.mk_zero,Fin.mk_one,Fin.isValue,show (1 : Fin 2)≠0 by decide,
    show (0 : Fin 2)≠1 by decide,reduceIte]
  · rw [primitive_transpose_smul,primitive_transpose_number]
    simp (config := {congrConsts := false}) only [Fintype.sum_bool,weight,rowScale,
      Bool.false_eq_true,show (1 : Fin 2)≠0 by decide,
      show (0 : Fin 2)≠1 by decide,reduceIte,one_smul]
    module
  · rw [pairBlock_smul,map_smulₛₗ,primitive_pair_adjoint]
    simp (config := {congrConsts := false}) only [starRingEnd_apply,primitive_star_real,
      Fintype.sum_bool,weight,rowScale,Bool.false_eq_true,
      show (1 : Fin 2)≠0 by decide,show (0 : Fin 2)≠1 by decide,reduceIte,one_smul]
    module
  · rw [pairBlock_smul,primitive_pair_sandwich]
    simp (config := {congrConsts := false}) only [Fintype.sum_bool,weight,rowScale,
      Bool.false_eq_true,show (1 : Fin 2)≠0 by decide,
      show (0 : Fin 2)≠1 by decide,reduceIte,one_smul]
    module
  · rw [primitive_number_sandwich]
    simp (config := {congrConsts := false}) only [Fintype.sum_bool,weight,rowScale,
      Bool.false_eq_true,show (1 : Fin 2)≠0 by decide,
      show (0 : Fin 2)≠1 by decide,reduceIte,one_smul]
    module

theorem primitiveTensor_represents (d : PhysicalData) (t : Window d.T) :
    represent (primitiveTensor d t)=generator d t := by
  apply entry_ext
  intro i j
  rw [represent_entry,generator_entry_formula]
  change pairBlock (rowScale d i • ∑ a : Bool,weight d i j a • legTensor d i j a t)=_
  simp (config := {congrConsts := false}) only [pairBlock_smul,pairBlock_sum,legTensor_represents]

theorem primitiveTensor_lowerLeft (d : PhysicalData) (t : ℝ) :
    primitiveTensor d t 1 0=(-phaseRate d.hbar) • ((d.g:ℂ) •
      pairTensor (c := d.c) (Lambda := d.Lambda) d.hmu d.chi d.hchi d.hbar (phi d) t) := by
  apply pairBlock_faithful
  change pairBlock (rowScale d 1 •
    ∑ a : Bool,weight d 1 0 a • legTensor d 1 0 a t)=
      pairBlock ((-phaseRate d.hbar) • ((d.g:ℂ) • primitive_sourcePair d t))
  simp (config := {congrConsts := false}) only [pairBlock_smul,pairBlock_sum,legTensor_represents]
  rw [primitive_pair_sandwich]
  simp (config := {congrConsts := false}) only [Fintype.sum_bool,weight,rowScale,
    Fin.isValue,Bool.false_eq_true,show (1 : Fin 2)≠0 by decide,
    show (0 : Fin 2)≠1 by decide,reduceIte,one_smul]
  module

def twoGeneratorTensor (d : PhysicalData) (s r : Window d.T) : PairArray :=
  leftAction (generator d s) (primitiveTensor d r)

theorem twoGeneratorTensor_represents (d : PhysicalData) (s r : Window d.T) :
    represent (twoGeneratorTensor d s r)=(generator d s).comp (generator d r) := by
  rw [twoGeneratorTensor,leftAction_represents,primitiveTensor_represents]

theorem twoGeneratorTensor_jointContinuous (d : PhysicalData) :
    Continuous (fun p : Window d.T × Window d.T => twoGeneratorTensor d p.1 p.2) :=
  (leftActionFamily.continuous.comp ((generator d).continuous.comp continuous_fst)).clm_apply
    ((primitiveTensor_continuous d).comp (continuous_subtype_val.comp continuous_snd))

/- Actual conjugation/reflection adapters. SOURCE ONLY / UNCOMPILED /
UNCREDITED. The independent inverse-integral identity is extended to full L2;
no source parity or eta regularity is used. -/

private theorem reflected_J_ae (f : OneParticle) :
    (J f : Space → ℂ)=ᵐ[momentumMeasure] fun k => star (f k) := by
  have he : J f=(star f : OneParticle) := rfl
  rw [he]
  exact Lp.coeFn_star f

private theorem reflected_positionJ_ae (f : Position) :
    (positionJ f : Space → ℂ)=ᵐ[volume] fun x => star (f x) := by
  have he : positionJ f=(star f : Position) := rfl
  rw [he]
  exact Lp.coeFn_star f

private theorem reflected_positionConjugation_apply (f : Position) :
    positionConjugation f=positionJ f := rfl

private theorem reflected_conjugateBandWave_apply (d : PhysicalData)
    (a : Bool) (t : ℝ) (f : OneParticle) :
    conjugateBandWave (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t f=
      positionJ (bandWave (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t (J f)) := rfl

private theorem reflected_bandWave_apply (d : PhysicalData)
    (a : Bool) (t : ℝ) (f : OneParticle) :
    bandWave (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t f=
      physicalFourier.symm (bandMultiplier (c := d.c) d.hmu d.hLambda
        d.chi d.hchi d.hchi01 a t f) := rfl

private theorem reflected_bandMultiplier_ae (d : PhysicalData)
    (a : Bool) (t : ℝ) (f : OneParticle) :
    (bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t f : Space → ℂ)
      =ᵐ[momentumMeasure] fun k => bandSymbol d.c d.mu d.Lambda d.chi a t k*f k := by
  delta bandMultiplier
  exact mulL2_ae momentumMeasure _ _ _ _ f

private theorem reflected_sourceMul_ae (d : PhysicalData) (f : Position) :
    (sourceMul d f : Space → ℂ)=ᵐ[volume] fun x => (source d x:ℂ)*f x := by
  unfold sourceMul
  change (mulL2 volume _ _ _ _ f : Space → ℂ)=ᵐ[volume] _
  exact mulL2_ae volume _ _ _ _ f

def positionReflection : Position →ₗᵢ[ℂ] Position :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Space => -x) (Measure.measurePreserving_neg volume)

private theorem positionReflection_ae (f : Position) :
    (positionReflection f : Space → ℂ)=ᵐ[volume] fun x => f (-x) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

private theorem positionReflection_involutive (f : Position) :
    positionReflection (positionReflection f)=f := by
  apply Lp.ext
  filter_upwards [positionReflection_ae (positionReflection f),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (positionReflection_ae f)] with x hx hy
  simpa (config := {congrConsts := false}) only [neg_neg] using hx.trans hy

private theorem inverse_conjugation_integrable (f : OneParticle)
    (hf : Integrable (f : Space → ℂ) momentumMeasure) :
    positionJ (physicalFourier.symm (J f))=positionReflection (physicalFourier.symm f) := by
  have hJ : Integrable (J f : Space → ℂ) momentumMeasure := by
    apply hf.mono (Lp.aestronglyMeasurable (J f))
    filter_upwards [reflected_J_ae f] with k hk
    rw [hk,norm_star]
  apply Lp.ext
  filter_upwards [reflected_positionJ_ae (physicalFourier.symm (J f)),
    physical_inverse_integral_ae (J f) hJ,
    positionReflection_ae (physicalFourier.symm f),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
      (physical_inverse_integral_ae f hf)] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  change (starRingEnd ℂ) (∫ k, J f k*phase (inner ℝ k x) ∂momentumMeasure)=
    ∫ k, f k*phase (inner ℝ k (-x)) ∂momentumMeasure
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [reflected_J_ae f] with k hk
  change star (J f k*phase (inner ℝ k x))=f k*phase (inner ℝ k (-x))
  rw [hk,star_mul,star_phase,inner_neg_right,star_star]
  ring

theorem inverse_conjugation (f : OneParticle) :
    positionJ (physicalFourier.symm (J f))=positionReflection (physicalFourier.symm f) := by
  have hl : Continuous (fun q : OneParticle => positionJ (physicalFourier.symm (J q))) := by
    simpa (config := {congrConsts := false}) only [reflected_positionConjugation_apply,conjugation_apply] using
      positionConjugation.continuous.comp
        (physicalFourier.symm.continuous.comp conjugation.continuous)
  have hr : Continuous (fun q : OneParticle => positionReflection (physicalFourier.symm q)) :=
    positionReflection.continuous.comp physicalFourier.symm.continuous
  refine (Lp.simpleFunc.denseRange (E := ℂ) (p := 2) (μ := momentumMeasure) (by norm_num)).induction_on f
    (isClosed_eq hl hr) ?_
  intro s
  have hs : Integrable (s : Space → ℂ) momentumMeasure := by
    have hi := (SimpleFunc.memLp_iff_integrable (by norm_num : (2:ℝ≥0∞)≠0)
      (by norm_num : (2:ℝ≥0∞)≠⊤)).mp (Lp.simpleFunc.memLp s)
    exact hi.congr (Lp.simpleFunc.toSimpleFunc_eq_toFun s)
  exact inverse_conjugation_integrable s hs

private theorem reflected_bandSymbol_formula (d : PhysicalData)
    (a : Bool) (t : ℝ) (k : Space) :
    bandSymbol d.c d.mu d.Lambda d.chi a t k=
      (cutBall d.Lambda).indicator (fun q =>
        (if a then (omega d.c d.mu q:ℂ) else 1)*
          ((d.chi q:ℂ)/(Real.sqrt (omega d.c d.mu q):ℂ))*phase (-omega d.c d.mu q*t)) k := rfl

private theorem bandSymbol_star (d : PhysicalData) (a : Bool) (t : ℝ) (k : Space) :
    star (bandSymbol d.c d.mu d.Lambda d.chi a t k)=
      bandSymbol d.c d.mu d.Lambda d.chi a (-t) k := by
  have hp : star (phase (-omega d.c d.mu k*t))=phase (-omega d.c d.mu k*(-t)) := by
    rw [star_phase]
    congr 1
    ring
  by_cases hk : k∈cutBall d.Lambda
  · cases a <;>
      simp (config := {congrConsts := false}) [reflected_bandSymbol_formula,hk,star_mul,star_div,hp] <;> ring
  · simp (config := {congrConsts := false}) only [reflected_bandSymbol_formula,Set.indicator_of_notMem hk,star_zero]

private theorem bandMultiplier_conjugation (d : PhysicalData) (a : Bool) (t : ℝ) (f : OneParticle) :
    J (bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t (J f))=
      bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a (-t) f := by
  apply Lp.ext
  filter_upwards [reflected_J_ae (bandMultiplier (c := d.c) d.hmu d.hLambda
    d.chi d.hchi d.hchi01 a t (J f)),reflected_J_ae f,
    reflected_bandMultiplier_ae d a t (J f),reflected_bandMultiplier_ae d a (-t) f] with k h1 h2 h3 h4
  rw [h1,h3,h4,h2,star_mul,star_star,bandSymbol_star]
  ring

theorem conjugateBandWave_reflection (d : PhysicalData) (a : Bool) (t : ℝ) :
    conjugateBandWave (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t=
      positionReflection.toContinuousLinearMap.comp
        (bandWave (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a (-t)) := by
  apply ContinuousLinearMap.ext
  intro f
  rw [reflected_conjugateBandWave_apply,reflected_bandWave_apply]
  have hb := bandMultiplier_conjugation d a t f
  have hh := inverse_conjugation
    (J (bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t (J f)))
  rw [J_involutive,hb] at hh
  exact hh

private def reflectIf (k : Fin 2) : Position →L[ℂ] Position :=
  if k=0 then positionReflection.toContinuousLinearMap else ContinuousLinearMap.id ℂ Position
private def F : Position →L[ℂ] OneParticle := physicalFourier.toLinearIsometry.toContinuousLinearMap
private def Fi : OneParticle →L[ℂ] Position := physicalFourier.symm.toLinearIsometry.toContinuousLinearMap
private def leftLeg (d : PhysicalData) (i k : Fin 2) (a : Bool) (s : ℝ) : OneOp :=
  (wave d i a s).adjoint.comp ((reflectIf k).comp Fi)
private def rightLeg (d : PhysicalData) (k j : Fin 2) (b : Bool) (r : ℝ) : OneOp :=
  F.comp ((reflectIf k).comp (wave d j b r))
private def twoVertexLeg (d : PhysicalData) (k : Fin 2) (a b : Bool) (s r : ℝ) : PairTensor :=
  actualSphereTwoVertexTensor (c := d.c) d.hmu d.hLambda d.hR d.centers d.eta
    d.chi d.hchi d.hchi01 (decide (k=0)) (decide (k=0)) a b false
    (if k=0 then -s else s) (if k=0 then r else -r)
private def vertexProductTensor (d : PhysicalData) (i k j : Fin 2) (a b : Bool) (s r : ℝ) : PairTensor :=
  outerTensor (leftLeg d i k a s) (rightLeg d k j b r) (twoVertexLeg d k a b s r)

private theorem reflectedSource_integrable (d : PhysicalData) (k : Fin 2) :
    Integrable (fun x => source d (if k=0 then -x else x)) := by
  by_cases hk : k=0
  · simpa (config := {congrConsts := false}) only [hk,if_pos rfl] using
      (Measure.measurePreserving_neg volume).integrable_comp_of_integrable
        (regulated_integrable d.hR d.hB d.centers d.eta)
  · simpa (config := {congrConsts := false}) only [if_neg hk] using regulated_integrable d.hR d.hB d.centers d.eta
private def reflectedSourceMul (d : PhysicalData) (k : Fin 2) : Position →L[ℂ] Position :=
  sourceMultiplication (fun x => source d (if k=0 then -x else x))
    (reflectedSource_integrable d k) 3 (fun x => regulated_bound d.hR d.centers d.eta _)

private theorem reflected_sourceMulAt_ae (d : PhysicalData) (k : Fin 2) (f : Position) :
    (reflectedSourceMul d k f : Space → ℂ)=ᵐ[volume]
      fun x => (source d (if k=0 then -x else x):ℂ)*f x := by
  unfold reflectedSourceMul
  change (mulL2 volume _ _ _ _ f : Space → ℂ)=ᵐ[volume] _
  exact mulL2_ae volume _ _ _ _ f

private theorem real_source_reflection (d : PhysicalData) (k : Fin 2) :
    (sourceMul d).comp (reflectIf k)=(reflectIf k).comp (reflectedSourceMul d k) := by
  apply ContinuousLinearMap.ext
  intro f
  by_cases hk : k=0
  · change sourceMul d (reflectIf k f)=reflectIf k (reflectedSourceMul d k f)
    rw [show reflectIf k=positionReflection.toContinuousLinearMap by simp (config := {congrConsts := false}) only [reflectIf,if_pos hk]]
    change sourceMul d (positionReflection f)=positionReflection (reflectedSourceMul d k f)
    apply Lp.ext
    filter_upwards [reflected_sourceMul_ae d (positionReflection f),
      positionReflection_ae f,positionReflection_ae (reflectedSourceMul d k f),
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        (reflected_sourceMulAt_ae d k f)] with x h1 h2 h3 h4
    rw [h1,h2,h3,h4]
    simp (config := {congrConsts := false}) only [if_pos hk,neg_neg]
  · change sourceMul d (reflectIf k f)=reflectIf k (reflectedSourceMul d k f)
    rw [show reflectIf k=ContinuousLinearMap.id ℂ Position by simp (config := {congrConsts := false}) only [reflectIf,if_neg hk]]
    change sourceMul d f=reflectedSourceMul d k f
    apply Lp.ext
    filter_upwards [reflected_sourceMul_ae d f,reflected_sourceMulAt_ae d k f] with x h1 h2
    rw [h1,h2,if_neg hk]

private theorem reflected_reflectIf_involutive (k : Fin 2) (f : Position) :
    reflectIf k (reflectIf k f)=f := by
  by_cases hk : k=0
  · simpa (config := {congrConsts := false}) only [reflectIf,if_pos hk] using positionReflection_involutive f
  · simp (config := {congrConsts := false}) only [reflectIf,if_neg hk,ContinuousLinearMap.id_apply]

private theorem real_source_reflection_right (d : PhysicalData) (k : Fin 2) :
    (reflectedSourceMul d k).comp (reflectIf k)=(reflectIf k).comp (sourceMul d) := by
  apply ContinuousLinearMap.ext
  intro f
  have he := congrArg (fun A : Position →L[ℂ] Position => reflectIf k (A (reflectIf k f)))
    (real_source_reflection d k)
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,reflected_reflectIf_involutive] using he.symm

private theorem bandMultiplier_adjoint (d : PhysicalData) (a : Bool) (s : ℝ) :
    (bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a s).adjoint=
      bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a (-s) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro h
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [reflected_bandMultiplier_ae d a s h,
    reflected_bandMultiplier_ae d a (-s) f] with k h1 h2
  simp (config := {congrConsts := false}) only [RCLike.inner_apply',starRingEnd_apply]
  rw [h1,h2,star_mul,bandSymbol_star]
  ring

private theorem positionReflection_adjoint :
    positionReflection.toContinuousLinearMap.adjoint=positionReflection.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro h
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hi := positionReflection.inner_map_map h (positionReflection f)
  simpa (config := {congrConsts := false}) only [positionReflection_involutive] using hi

private theorem F_Fi : F.comp Fi=ContinuousLinearMap.id ℂ OneParticle := by
  apply ContinuousLinearMap.ext
  intro f
  exact physicalFourier.apply_symm_apply f
private theorem Fi_F : Fi.comp F=ContinuousLinearMap.id ℂ Position := by
  apply ContinuousLinearMap.ext
  intro f
  exact physicalFourier.symm_apply_apply f
private theorem Fi_adjoint : Fi.adjoint=F := physicalFourier.symm.adjoint_eq_symm
private theorem F_adjoint : F.adjoint=Fi := physicalFourier.adjoint_eq_symm
private theorem wave_fourier (d : PhysicalData) (k : Fin 2) (a : Bool) (s : ℝ) :
    wave d k a s=(reflectIf k).comp (Fi.comp
      (bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a
        (if k=0 then -s else s))) := by
  by_cases hk : k=0
  · simpa (config := {congrConsts := false}) only [wave,if_pos hk,reflectIf] using conjugateBandWave_reflection d a s
  · apply ContinuousLinearMap.ext
    intro f
    simp (config := {congrConsts := false}) only [wave,if_neg hk,reflectIf,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
    exact reflected_bandWave_apply d a s f
private theorem reflectIf_adjoint (k : Fin 2) : (reflectIf k).adjoint=reflectIf k := by
  by_cases hk : k=0
  · simpa (config := {congrConsts := false}) only [reflectIf,if_pos hk] using positionReflection_adjoint
  · simp (config := {congrConsts := false}) only [reflectIf,if_neg hk,ContinuousLinearMap.adjoint_id]

private theorem middleMultiplier_comp (d : PhysicalData) (a b : Bool) (u v : ℝ)
    (M : ℝ) (hM : ∀ᵐ q ∂momentumMeasure,
      ‖(middleProduct (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a b false u v) q‖≤M) :
    mulL2 momentumMeasure
      (middleProduct (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a b false u v : Space → ℂ)
      (Lp.aestronglyMeasurable _) M hM=
      (bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a u).comp
        (bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 b v) := by
  have hm : (middleProduct (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a b false u v : Space → ℂ)=ᵐ[momentumMeasure]
      middleSymbol d.c d.mu d.Lambda d.chi a b false u v := by
    delta middleProduct
    exact MemLp.coeFn_toLp _
  apply ContinuousLinearMap.ext
  intro f
  change mulL2 momentumMeasure _ _ M hM f=
    bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a u
      (bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 b v f)
  apply Lp.ext
  filter_upwards [mulL2_ae momentumMeasure _ (Lp.aestronglyMeasurable _) M hM f,hm,
    reflected_bandMultiplier_ae d a u
      (bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 b v f),
    reflected_bandMultiplier_ae d b v f] with q h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  change (bandSymbol d.c d.mu d.Lambda d.chi a u q*
      bandSymbol d.c d.mu d.Lambda d.chi b v q)*f q=
    bandSymbol d.c d.mu d.Lambda d.chi a u q*(bandSymbol d.c d.mu d.Lambda d.chi b v q*f q)
  ring

/- Typed rfl unfolding of the imported diagram avoids generated eq_1 helpers. -/
private theorem reflected_twoVertexPositionOperator_formula
    (v w : Space → ℂ) (hv : Measurable v) (hw : Measurable w)
    (M N : ℝ) (hM : ∀ x,‖v x‖≤M) (hN : ∀ x,‖w x‖≤N)
    (h : OneParticle) (H : ℝ) (hH : ∀ᵐ k ∂momentumMeasure,‖h k‖≤H) :
    twoVertexPositionOperator v w hv hw M N hM hN h H hH=
      (mulL2 volume v hv.aestronglyMeasurable M (Eventually.of_forall hM)).comp
        (Fi.comp ((mulL2 momentumMeasure (h : Space → ℂ)
          (Lp.aestronglyMeasurable h) H hH).comp
          (F.comp (mulL2 volume w hw.aestronglyMeasurable N (Eventually.of_forall hN))))) := rfl

private theorem reflected_signedRegulated_formula (d : PhysicalData) (k : Fin 2) (x : Space) :
    signedRegulated d.R d.centers d.eta (decide (k=0)) x=
      (source d (if k=0 then -x else x):ℂ) := by
  change (regulated d.R d.centers d.eta (if decide (k=0) then -x else x):ℂ)=_
  by_cases hk : k=0 <;> simp (config := {congrConsts := false}) [hk,source]

/- The independent composition law uses only the inverse Fourier diagram and
M R=R Mr, Mr R=R M. It has no kernel, HS, source or target premise. -/
private theorem reflected_composition_diagram
    (A : Position →L[ℂ] OneParticle) (Q : OneParticle →L[ℂ] Position)
    (R M Mr : Position →L[ℂ] Position) (Da Db : OneOp)
    (hRM : M.comp R=R.comp Mr) (hMR : Mr.comp R=R.comp M) :
    (A.comp (R.comp Fi)).comp
      ((F.comp (Mr.comp (Fi.comp (Da.comp (Db.comp (F.comp (Mr.comp Fi))))))).comp
        (F.comp (R.comp Q)))=
      A.comp (M.comp (R.comp (Fi.comp (Da.comp (Db.comp (F.comp (R.comp (M.comp Q)))))))) := by
  have hcancel (x : Position) : Fi (F x)=x := physicalFourier.symm_apply_apply x
  have hRM' (x : Position) : R (Mr x)=M (R x) :=
    (congrArg (fun U : Position →L[ℂ] Position => U x) hRM).symm
  have hMR' (x : Position) : Mr (R x)=R (M x) :=
    congrArg (fun U : Position →L[ℂ] Position => U x) hMR
  apply ContinuousLinearMap.ext
  intro f
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,hcancel,hRM',hMR']

/- These proof arguments are quantified DIRECTLY, rather than attempting to
match through Measurable.aestronglyMeasurable or Eventually.of_forall. -/
private theorem reflected_signedMul_eq (d : PhysicalData) (k : Fin 2)
    (hb : AEStronglyMeasurable (signedRegulated d.R d.centers d.eta (decide (k=0))) volume)
    (hM : ∀ᵐ x ∂volume, ‖signedRegulated d.R d.centers d.eta (decide (k=0)) x‖≤3) :
    mulL2 volume (signedRegulated d.R d.centers d.eta (decide (k=0))) hb 3 hM=
      reflectedSourceMul d k := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [mulL2_ae volume _ hb 3 hM f,reflected_sourceMulAt_ae d k f] with x h1 h2
  rw [h1,h2,reflected_signedRegulated_formula]

/- The actual accepted kernel identity is qualified separately from the outer
operator diagram, so each step has an explicit, bounded elaboration problem. -/
private theorem reflected_twoVertexLeg_represents (d : PhysicalData)
    (k : Fin 2) (a b : Bool) (s r : ℝ) :
    pairBlock (twoVertexLeg d k a b s r)=
      F.comp ((reflectedSourceMul d k).comp (Fi.comp
        ((bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a
          (if k=0 then -s else s)).comp
        ((bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 b
          (if k=0 then r else -r)).comp
        (F.comp ((reflectedSourceMul d k).comp Fi)))))) := by
  have ht := actualSphere_twoVertex_identity (c := d.c) d.hmu d.hLambda d.hR d.hB
    d.centers d.eta d.chi d.hchi d.hchi01 (decide (k=0)) (decide (k=0)) a b false
    (if k=0 then -s else s) (if k=0 then r else -r)
  rw [reflected_twoVertexPositionOperator_formula,middleMultiplier_comp] at ht
  rw [reflected_signedMul_eq] at ht
  change pairBlock (twoVertexLeg d k a b s r)=
    F.comp (((reflectedSourceMul d k).comp (Fi.comp
      (((bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a
        (if k=0 then -s else s)).comp
        (bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 b
          (if k=0 then r else -r))).comp
        (F.comp (reflectedSourceMul d k))))).comp Fi) at ht
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_assoc] using ht

private theorem reflected_adjoint_diagram (R : Position →L[ℂ] Position)
    (D E : OneOp) (hR : R.adjoint=R) (hD : D.adjoint=E) :
    (R.comp (Fi.comp D)).adjoint=E.comp (F.comp R) := by
  have h1 : (R.comp (Fi.comp D)).adjoint=(Fi.comp D).adjoint.comp R.adjoint :=
    ContinuousLinearMap.adjoint_comp R (Fi.comp D)
  have h2 : (Fi.comp D).adjoint=D.adjoint.comp Fi.adjoint :=
    ContinuousLinearMap.adjoint_comp Fi D
  calc
    _ = (Fi.comp D).adjoint.comp R.adjoint := h1
    _ = (D.adjoint.comp Fi.adjoint).comp R.adjoint :=
      congrArg (fun K : Position →L[ℂ] OneParticle => K.comp R.adjoint) h2
    _ = (E.comp F).comp R :=
      congrArg₂ (fun (K : Position →L[ℂ] OneParticle) (L : Position →L[ℂ] Position) => K.comp L)
        (congrArg₂ (fun (K : OneOp) (L : Position →L[ℂ] OneParticle) => K.comp L) hD Fi_adjoint) hR
    _ = _ := ContinuousLinearMap.comp_assoc E F R

private theorem reflected_wave_adjoint_formula (d : PhysicalData)
    (k : Fin 2) (b : Bool) (r : ℝ) :
    (wave d k b r).adjoint=
      (bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 b
        (if k=0 then r else -r)).comp (F.comp (reflectIf k)) := by
  have htime : -(if k=0 then -r else r)=(if k=0 then r else -r) := by
    split_ifs <;> ring
  have hD :
      (bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 b
        (if k=0 then -r else r)).adjoint=
      bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 b
        (if k=0 then r else -r) :=
    (bandMultiplier_adjoint d b (if k=0 then -r else r)).trans
      (congrArg (fun u : ℝ => bandMultiplier (c := d.c) d.hmu d.hLambda
        d.chi d.hchi d.hchi01 b u) htime)
  exact (congrArg ContinuousLinearMap.adjoint (wave_fourier d k b r)).trans
    (reflected_adjoint_diagram (reflectIf k) _ _ (reflectIf_adjoint k) hD)

private theorem reflected_sandwich_product_formula (d : PhysicalData)
    (i k j : Fin 2) (a b : Bool) (s r : ℝ) :
    (sandwich d i k a s).comp (sandwich d k j b r)=
      (wave d i a s).adjoint.comp ((sourceMul d).comp ((reflectIf k).comp (Fi.comp
        ((bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a
          (if k=0 then -s else s)).comp
        ((bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 b
          (if k=0 then r else -r)).comp
        (F.comp ((reflectIf k).comp ((sourceMul d).comp (wave d j b r))))))))) := by
  change ((wave d i a s).adjoint.comp ((sourceMul d).comp (wave d k a s))).comp
    ((wave d k b r).adjoint.comp ((sourceMul d).comp (wave d j b r)))=_
  let A : Position →L[ℂ] OneParticle := (wave d i a s).adjoint
  let M : Position →L[ℂ] Position := sourceMul d
  let Q : OneParticle →L[ℂ] Position := wave d j b r
  have he := congrArg₂
    (fun (X : OneParticle →L[ℂ] Position) (Y : Position →L[ℂ] OneParticle) =>
      (A.comp (M.comp X)).comp (Y.comp (M.comp Q)))
    (wave_fourier d k a s) (reflected_wave_adjoint_formula d k b r)
  exact he.trans (by simp (config := {congrConsts := false}) only [ContinuousLinearMap.comp_assoc,A,M,Q])

/-- One identity covers both intermediate conjugation choices. In the first
choice BOTH source factors reflect and the phase times become (-s,r). In the
second choice neither source reflects and the times are (s,-r). No parity of chi
or of the regulated source is used. -/
theorem vertexProductTensor_represents (d : PhysicalData) (i k j : Fin 2)
    (a b : Bool) (s r : ℝ) :
    pairBlock (vertexProductTensor d i k j a b s r)=
      (sandwich d i k a s).comp (sandwich d k j b r) := by
  rw [vertexProductTensor,outerTensor_pairBlock,reflected_twoVertexLeg_represents]
  exact (reflected_composition_diagram (wave d i a s).adjoint (wave d j b r)
    (reflectIf k) (sourceMul d) (reflectedSourceMul d k)
    (bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a
      (if k=0 then -s else s))
    (bandMultiplier (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 b
      (if k=0 then r else -r))
    (real_source_reflection d k) (real_source_reflection_right d k)).trans
      (reflected_sandwich_product_formula d i k j a b s r).symm

private def uniformKernelBudget (d : PhysicalData) : ℝ≥0∞ :=
  fourthMass (fun x => (bare d.R d.centers x:ℂ))*momentumMeasure (cutBall d.Lambda)*
    (ENNReal.ofReal (bandBound d.c d.mu d.Lambda))^4
def vertexConstant (d : PhysicalData) : ℝ := Real.sqrt (uniformKernelBudget d).toReal
def twoSourceConstant (d : PhysicalData) : ℝ :=
  128*|d.g| ^2*(1+d.mu^2/2)^2*(bandBound d.c d.mu d.Lambda)^2*vertexConstant d

private theorem twoVertexLeg_bound (d : PhysicalData) (k : Fin 2) (a b : Bool) (s r : ℝ) :
    ‖twoVertexLeg d k a b s r‖≤vertexConstant d := by
  have hb := actualSphere_twoVertex_uniform (c := d.c) d.hmu d.hLambda d.hR
    d.centers d.eta d.chi d.hchi d.hchi01 (decide (k=0)) (decide (k=0)) a b false
    (if k=0 then -s else s) (if k=0 then r else -r)
  have hf := actualSphere_twoVertex_budget_finite (c := d.c) (Lambda := d.Lambda) d.hmu d.hR d.centers
  have hr : ‖twoVertexLeg d k a b s r‖^2≤(uniformKernelBudget d).toReal := by
    have hreal := ENNReal.toReal_mono hf.ne hb
    simpa (config := {congrConsts := false}) only [twoVertexLeg,uniformKernelBudget,ENNReal.toReal_pow,toReal_enorm] using hreal
  exact (Real.le_sqrt (norm_nonneg _) ENNReal.toReal_nonneg).2 hr

private theorem reflected_bandBound_nonneg (d : PhysicalData) : 0≤bandBound d.c d.mu d.Lambda := by
  change 0≤(1+omegaMax d.c d.mu d.Lambda)*(Real.sqrt d.mu)⁻¹
  delta omegaMax
  positivity

private theorem wave_norm (d : PhysicalData) (i : Fin 2) (a : Bool) (t : ℝ) :
    ‖wave d i a t‖≤bandBound d.c d.mu d.Lambda := by
  apply ContinuousLinearMap.opNorm_le_bound _ (reflected_bandBound_nonneg d)
  intro f
  by_cases hi : i=0
  · change ‖(if i=0 then conjugateBandWave (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t
        else bandWave (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t) f‖≤_
    rw [if_pos hi,reflected_conjugateBandWave_apply,positionJ_norm]
    simpa (config := {congrConsts := false}) only [J_norm] using
      (bandWave (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t).le_of_opNorm_le
        (bandWave_norm_le (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t) (J f)
  · change ‖(if i=0 then conjugateBandWave (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t
        else bandWave (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t) f‖≤_
    rw [if_neg hi]
    exact (bandWave (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t).le_of_opNorm_le
      (bandWave_norm_le (c := d.c) d.hmu d.hLambda d.chi d.hchi d.hchi01 a t) f

private theorem reflected_reflectIf_norm (k : Fin 2) (f : Position) : ‖reflectIf k f‖=‖f‖ := by
  by_cases hk : k=0
  · change ‖(if k=0 then positionReflection.toContinuousLinearMap else ContinuousLinearMap.id ℂ Position) f‖=_
    rw [if_pos hk]
    exact positionReflection.norm_map f
  · simp (config := {congrConsts := false}) only [reflectIf,if_neg hk,ContinuousLinearMap.id_apply]

private theorem vertexProductTensor_bound (d : PhysicalData) (i k j : Fin 2)
    (a b : Bool) (s r : ℝ) :
    ‖vertexProductTensor d i k j a b s r‖≤
      (bandBound d.c d.mu d.Lambda)^2*vertexConstant d := by
  have hleft : ‖leftLeg d i k a s‖≤bandBound d.c d.mu d.Lambda := by
    apply ContinuousLinearMap.opNorm_le_bound _ (reflected_bandBound_nonneg d)
    intro f
    change ‖(wave d i a s).adjoint (reflectIf k (Fi f))‖≤_
    calc
      _ ≤ ‖(wave d i a s).adjoint‖*‖reflectIf k (Fi f)‖ :=
        (wave d i a s).adjoint.le_opNorm _
      _ = ‖wave d i a s‖*‖f‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map,reflected_reflectIf_norm]
        change ‖wave d i a s‖*‖physicalFourier.symm f‖=_
        rw [physicalFourier.symm.norm_map]
      _ ≤ _ := mul_le_mul_of_nonneg_right (wave_norm d i a s) (norm_nonneg f)
  have hright : ‖rightLeg d k j b r‖≤bandBound d.c d.mu d.Lambda := by
    apply ContinuousLinearMap.opNorm_le_bound _ (reflected_bandBound_nonneg d)
    intro f
    change ‖physicalFourier (reflectIf k (wave d j b r f))‖≤_
    rw [physicalFourier.norm_map,reflected_reflectIf_norm]
    exact (wave d j b r).le_of_opNorm_le (wave_norm d j b r) f
  calc
    _ ≤ (‖leftLeg d i k a s‖*‖rightLeg d k j b r‖)*‖twoVertexLeg d k a b s r‖ :=
      outerTensor_norm_le _ _ _
    _ ≤ (bandBound d.c d.mu d.Lambda*bandBound d.c d.mu d.Lambda)*vertexConstant d :=
      mul_le_mul (mul_le_mul hleft hright (norm_nonneg _) (reflected_bandBound_nonneg d))
        (twoVertexLeg_bound d k a b s r) (norm_nonneg _)
          (mul_nonneg (reflected_bandBound_nonneg d) (reflected_bandBound_nonneg d))
    _ = _ := by ring

private def kernelTwoGeneratorTensor (d : PhysicalData) (s r : ℝ) : PairArray :=
  fun i j => ∑ k : Fin 2,∑ a : Bool,∑ b : Bool,
    (rowScale d i*rowScale d k*weight d i k a*weight d k j b) •
      vertexProductTensor d i k j a b s r

/- This finite bilinear law is established before the physical instantiation.
It keeps the two Boolean sums in their literal order. -/
private theorem reflected_weighted_sum_comp (α β : ℂ) (u v : Bool → ℂ)
    (A B : Bool → OneOp) :
    (α • ∑ a : Bool,u a • A a).comp (β • ∑ b : Bool,v b • B b)=
      ∑ a : Bool,∑ b : Bool,(α*β*u a*v b) • (A a).comp (B b) := by
  simp (config := {congrConsts := false}) only [Fintype.sum_bool,smul_add,ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add,
    ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,smul_smul]
  module

theorem twoGeneratorTensor_kernelIdentity (d : PhysicalData) (s r : Window d.T) :
    twoGeneratorTensor d s r=kernelTwoGeneratorTensor d s r := by
  apply represent_faithful
  rw [twoGeneratorTensor_represents]
  apply entry_ext
  intro i j
  rw [entry_comp,represent_entry]
  change (∑ k : Fin 2,(entry (generator d s) i k).comp (entry (generator d r) k j))=
    pairBlock (∑ k : Fin 2,∑ a : Bool,∑ b : Bool,
      (rowScale d i*rowScale d k*weight d i k a*weight d k j b) •
        vertexProductTensor d i k j a b s r)
  simp (config := {congrConsts := false}) only [pairBlock_sum,pairBlock_smul,vertexProductTensor_represents]
  apply Finset.sum_congr rfl
  intro k _
  rw [generator_entry_formula,generator_entry_formula]
  exact reflected_weighted_sum_comp (rowScale d i) (rowScale d k)
    (weight d i k) (weight d k j) (fun a => sandwich d i k a s) (fun b => sandwich d k j b r)

private theorem rowScale_norm (d : PhysicalData) (i : Fin 2) : ‖rowScale d i‖=2*|d.g| := by
  unfold rowScale phaseRate
  fin_cases i <;> simp (config := {congrConsts := false}) [norm_mul,norm_div,Complex.norm_real,abs_of_pos d.hhbar,
    d.hhbar.ne',mul_assoc,mul_div_cancel_right₀]

private theorem weight_norm (d : PhysicalData) (i j : Fin 2) (a : Bool) :
    ‖weight d i j a‖≤1+d.mu^2/2 := by
  cases a <;> by_cases hij : i=j <;>
    simp (config := {congrConsts := false}) [weight,hij,Complex.norm_real,abs_of_nonneg (sq_nonneg d.mu)]
  all_goals positivity

theorem twoGeneratorTensor_uniform (d : PhysicalData) (s r : Window d.T) :
    ‖twoGeneratorTensor d s r‖≤twoSourceConstant d := by
  have hV : 0≤vertexConstant d := Real.sqrt_nonneg _
  have hW : 0≤1+d.mu^2/2 := by positivity
  have hK : 0≤(bandBound d.c d.mu d.Lambda)^2*vertexConstant d :=
    mul_nonneg (sq_nonneg _) hV
  have hC : 0≤twoSourceConstant d := by unfold twoSourceConstant; positivity
  rw [twoGeneratorTensor_kernelIdentity]
  apply (pi_norm_le_iff_of_nonneg hC).2
  intro i
  apply (pi_norm_le_iff_of_nonneg hC).2
  intro j
  change ‖∑ k : Fin 2,∑ a : Bool,∑ b : Bool,
    (rowScale d i*rowScale d k*weight d i k a*weight d k j b) •
      vertexProductTensor d i k j a b s r‖≤_
  calc
    _ ≤ ∑ k : Fin 2,∑ a : Bool,∑ b : Bool,
      ‖(rowScale d i*rowScale d k*weight d i k a*weight d k j b) •
        vertexProductTensor d i k j a b s r‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => norm_sum_le _ _))))
    _ ≤ ∑ _k : Fin 2,∑ _a : Bool,∑ _b : Bool,
      (2*|d.g|)^2*(1+d.mu^2/2)^2*
        ((bandBound d.c d.mu d.Lambda)^2*vertexConstant d) := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      rw [norm_smul,norm_mul,norm_mul,norm_mul,rowScale_norm,rowScale_norm]
      have hwprod : ‖weight d i k a‖*‖weight d k j b‖≤(1+d.mu^2/2)^2 := by
        calc
          _ ≤ (1+d.mu^2/2)*(1+d.mu^2/2) :=
            mul_le_mul (weight_norm d i k a) (weight_norm d k j b) (norm_nonneg _) hW
          _ = _ := by ring
      calc
        _ = ((2*|d.g|)^2*(‖weight d i k a‖*‖weight d k j b‖))*
            ‖vertexProductTensor d i k j a b s r‖ := by ring
        _ ≤ ((2*|d.g|)^2*(1+d.mu^2/2)^2)*
            ((bandBound d.c d.mu d.Lambda)^2*vertexConstant d) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hwprod (sq_nonneg _))
            (vertexProductTensor_bound d i k j a b s r) (norm_nonneg _) (by positivity)
    _ = 32*(|d.g|^2*(1+d.mu^2/2)^2*(bandBound d.c d.mu d.Lambda)^2*vertexConstant d) := by
      simp (config := {congrConsts := false}) only [Fin.sum_univ_two,Fintype.sum_bool]
      ring
    _ ≤ 128*(|d.g|^2*(1+d.mu^2/2)^2*(bandBound d.c d.mu d.Lambda)^2*vertexConstant d) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = twoSourceConstant d := by unfold twoSourceConstant; ring



/- ONE inhomogeneous Volterra equation sums all orders at once. -/
section Primitive
variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [NormedSpace ℝ F']
  [IsScalarTower ℝ ℂ F'] [CompleteSpace F']

def integralCurve {T : ℝ} (hT : 0≤T) (f : Curves T E) : Curves T E :=
  ⟨fun t => ∫ s in (0:ℝ)..(t:ℝ),extend hT f s,
    (continuous_iff_continuousAt.2 (fun t =>
      ((extend hT f).continuous.integral_hasStrictDerivAt 0 t).continuousAt)).comp continuous_subtype_val⟩

theorem integralCurve_map {T : ℝ} (hT : 0≤T) (L : E →L[ℂ] F') (f : Curves T E)
    (t : Window T) :
    L (integralCurve hT f t)=∫ s in (0:ℝ)..(t:ℝ),L (extend hT f s) := by
  exact (L.intervalIntegral_comp_comm ((extend hT f).continuous.intervalIntegrable _ _)).symm

private theorem exponential_majorant {V : Type*} [NormedAddCommGroup V]
    [CompleteSpace V] (f : ℕ → V) (K : ℝ)
    (hbound : ∀ n : ℕ, ‖f n‖≤K^n/(n.factorial:ℝ)) :
    ‖∑' n : ℕ, f n‖≤Real.exp K := by
  have hmajor : Summable (fun n:ℕ => K^n/(n.factorial:ℝ)) :=
    Real.summable_pow_div_factorial K
  have hnorm : Summable (fun n:ℕ => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg (f n)) hbound hmajor
  calc
    _ ≤ ∑' n : ℕ,‖f n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ,K^n/(n.factorial:ℝ) :=
      Summable.tsum_le_tsum hbound hnorm hmajor
    _ = _ := by
      rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

theorem resolvent_norm {T : ℝ} (hT : 0≤T) (A : Curves T (E →L[ℂ] E)) :
    ‖resolvent hT A‖≤Real.exp (‖A‖*T) :=
  exponential_majorant (fun n : ℕ => (volterra hT A)^n) (‖A‖*T)
    (iterate_norm_bound hT A)

private theorem solution_norm_bound {T : ℝ} (hT : 0≤T)
    (A : Curves T (E →L[ℂ] E)) (x : E) :
    ‖solutionMap hT A x‖≤Real.exp (‖A‖*T)*‖x‖ := by
  have hc : ‖ContinuousMap.const (Window T) x‖≤‖x‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg x)).2 (fun _ => le_rfl)
  exact ((resolvent hT A).le_opNorm (ContinuousMap.const (Window T) x)).trans
    (mul_le_mul (resolvent_norm hT A) hc (norm_nonneg _) (Real.exp_pos _).le)

private theorem integralCurve_quadratic_bound {T : ℝ} (hT : 0≤T)
    (f : Curves T E) (C : ℝ) (hC : 0≤C)
    (hf : ∀ t : Window T, ‖f t‖≤C*(t:ℝ)) :
    ‖integralCurve hT f‖≤C*T^2/2 := by
  have hbudget : 0≤C*T^2/2 :=
    div_nonneg (mul_nonneg hC (sq_nonneg T)) (by norm_num)
  apply (ContinuousMap.norm_le _ hbudget).2
  intro t
  change ‖∫ s in (0:ℝ)..(t:ℝ),extend hT f s‖≤_
  calc
    _ ≤ ∫ s in (0:ℝ)..(t:ℝ),C*s := by
      apply intervalIntegral.norm_integral_le_of_norm_le t.property.1 _
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      apply Eventually.of_forall
      intro s hs
      have hsT : s∈Window T := ⟨hs.1.le,hs.2.trans t.property.2⟩
      exact (congrArg norm (extend_on_window hT f ⟨s,hsT⟩)).le.trans (hf ⟨s,hsT⟩)
    _ = C*(t:ℝ)^2/2 := by
      rw [intervalIntegral.integral_const_mul,integral_id]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ t.property.1 hT).mpr t.property.2) hC)
      (by norm_num)

def inhomogeneousSolution {T : ℝ} (hT : 0≤T)
    (A : Curves T (E →L[ℂ] E)) (J : Curves T E) : Curves T E := resolvent hT A J

theorem inhomogeneous_equation {T : ℝ} (hT : 0≤T)
    (A : Curves T (E →L[ℂ] E)) (J : Curves T E) :
    inhomogeneousSolution hT A J=J+volterra hT A (inhomogeneousSolution hT A J) := by
  have h := congrArg (fun L : Curves T E →L[ℂ] Curves T E => L J) (resolvent_left_inverse hT A)
  change inhomogeneousSolution hT A J-volterra hT A (inhomogeneousSolution hT A J)=J at h
  exact sub_eq_iff_eq_add.mp h

theorem inhomogeneous_unique {T : ℝ} (hT : 0≤T)
    (A : Curves T (E →L[ℂ] E)) (J f : Curves T E)
    (hf : f=J+volterra hT A f) : f=inhomogeneousSolution hT A J := by
  have he : (1-volterra hT A) f=J := by
    change f-volterra hT A f=J
    exact sub_eq_of_eq_add hf
  have h := congrArg (resolvent hT A) he
  change (resolvent hT A*(1-volterra hT A)) f=inhomogeneousSolution hT A J at h
  simpa (config := {congrConsts := false}) only [resolvent_right_inverse,ContinuousLinearMap.one_apply] using h
end Primitive

private theorem twoSourceConstant_nonneg (d:PhysicalData) : 0≤twoSourceConstant d := by
  unfold twoSourceConstant vertexConstant
  positivity

private def primitiveCurve (d : PhysicalData) : Curves d.T PairArray :=
  ⟨fun t => primitiveTensor d t,(primitiveTensor_continuous d).comp continuous_subtype_val⟩
def firstTensorIntegral (d : PhysicalData) : Curves d.T PairArray :=
  integralCurve d.hT (primitiveCurve d)
def tensorForcing (d : PhysicalData) : Curves d.T PairArray :=
  ⟨fun s => tensorGenerator d s (firstTensorIntegral d s),
    (tensorGenerator d).continuous.clm_apply (firstTensorIntegral d).continuous⟩
def tensorInhomogeneity (d : PhysicalData) : Curves d.T PairArray :=
  integralCurve d.hT (tensorForcing d)
def pairRemainder (d : PhysicalData) : Curves d.T PairArray :=
  inhomogeneousSolution d.hT (tensorGenerator d) (tensorInhomogeneity d)

theorem tensorForcing_integral (d : PhysicalData) (s : Window d.T) :
    tensorForcing d s=∫ r in (0:ℝ)..(s:ℝ),
      twoGeneratorTensor d s (clip d.T d.hT r) := by
  exact ((tensorGenerator d s).intervalIntegral_comp_comm
    ((extend d.hT (primitiveCurve d)).continuous.intervalIntegrable _ _)).symm

theorem tensorForcing_uniform (d : PhysicalData) (s : Window d.T) :
    ‖tensorForcing d s‖≤twoSourceConstant d*(s:ℝ) := by
  rw [tensorForcing_integral]
  calc
    _ ≤ ∫ _r in (0:ℝ)..(s:ℝ),twoSourceConstant d :=
      intervalIntegral.norm_integral_le_of_norm_le s.property.1
        (Eventually.of_forall (fun r _ => twoGeneratorTensor_uniform d s (clip d.T d.hT r)))
        intervalIntegrable_const
    _ = _ := by rw [intervalIntegral.integral_const]; simp (config := {congrConsts := false}) [smul_eq_mul,mul_comm]

theorem tensorInhomogeneity_uniform (d : PhysicalData) :
    ‖tensorInhomogeneity d‖≤twoSourceConstant d*d.T^2/2 :=
  integralCurve_quadratic_bound d.hT (tensorForcing d) (twoSourceConstant d)
    (twoSourceConstant_nonneg d) (tensorForcing_uniform d)

def remainderConstant (d : PhysicalData) : ℝ :=
  (twoSourceConstant d*d.T^2/2)*Real.exp (2*primitiveConstant d*d.T)

theorem pairRemainder_uniform (d : PhysicalData) : ‖pairRemainder d‖≤remainderConstant d := by
  have hbudget : 0≤twoSourceConstant d*d.T^2/2 :=
    div_nonneg (mul_nonneg (twoSourceConstant_nonneg d) (sq_nonneg _)) (by norm_num)
  calc
    _ ≤ ‖resolvent d.hT (tensorGenerator d)‖*‖tensorInhomogeneity d‖ :=
      (resolvent d.hT (tensorGenerator d)).le_opNorm _
    _ ≤ Real.exp (‖tensorGenerator d‖*d.T)*(twoSourceConstant d*d.T^2/2) :=
      mul_le_mul (resolvent_norm d.hT (tensorGenerator d)) (tensorInhomogeneity_uniform d)
        (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp ((2*primitiveConstant d)*d.T)*(twoSourceConstant d*d.T^2/2) :=
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (tensorGenerator_uniform d) d.hT)) hbudget
    _ = remainderConstant d := by unfold remainderConstant; ring

private def opLeft (A : ProfileOp) : ProfileOp →L[ℂ] ProfileOp :=
  ContinuousLinearMap.compL ℂ Profile Profile Profile A
private def operatorGenerator (d : PhysicalData) : Curves d.T (ProfileOp →L[ℂ] ProfileOp) :=
  ⟨fun t => opLeft (generator d t),
    (ContinuousLinearMap.compL ℂ Profile Profile Profile).continuous.comp (generator d).continuous⟩
private def operatorSolution (d : PhysicalData) : Curves d.T ProfileOp :=
  solutionMap d.hT (operatorGenerator d) (ContinuousLinearMap.id ℂ Profile)
private theorem operatorSolution_resolvent (d : PhysicalData) :
    operatorSolution d=resolvent d.hT (operatorGenerator d)
      (ContinuousMap.const (Window d.T) (ContinuousLinearMap.id ℂ Profile)) := rfl
private def operatorFirstIntegral (d : PhysicalData) : Curves d.T ProfileOp :=
  integralCurve d.hT (generator d)
private def representedCurve (d : PhysicalData) (f : Curves d.T PairArray) : Curves d.T ProfileOp :=
  ⟨fun t => represent (f t),represent.continuous.comp f.continuous⟩

private theorem representedCurve_add (d:PhysicalData) (f g:Curves d.T PairArray) :
    representedCurve d (f+g)=representedCurve d f+representedCurve d g := by
  apply ContinuousMap.ext
  intro t
  exact map_add represent (f t) (g t)

private theorem represented_integral (d : PhysicalData) (f : Curves d.T PairArray) :
    representedCurve d (integralCurve d.hT f)=integralCurve d.hT (representedCurve d f) := by
  apply ContinuousMap.ext
  intro t
  change represent (∫ s in (0:ℝ)..(t:ℝ),extend d.hT f s)=
    ∫ s in (0:ℝ)..(t:ℝ),represent (extend d.hT f s)
  exact (represent.intervalIntegral_comp_comm
    ((extend d.hT f).continuous.intervalIntegrable (0:ℝ) (t:ℝ))).symm

private theorem represented_volterra (d : PhysicalData) (f : Curves d.T PairArray) :
    representedCurve d (volterra d.hT (tensorGenerator d) f)=
      volterra d.hT (operatorGenerator d) (representedCurve d f) := by
  apply ContinuousMap.ext
  intro t
  change represent (volterra d.hT (tensorGenerator d) f t)=
    volterra d.hT (operatorGenerator d) (representedCurve d f) t
  rw [volterra_apply,volterra_apply,← represent.intervalIntegral_comp_comm
    ((integrand d.hT (tensorGenerator d) f).continuous.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro s _
  exact leftAction_represents (generator d (clip d.T d.hT s)) (f (clip d.T d.hT s))

private theorem operatorSolution_actual (d : PhysicalData) (t : Window d.T) :
    operatorSolution d t=transport d t := by
  apply ContinuousLinearMap.ext
  intro z
  let L : ProfileOp →L[ℂ] Profile := ContinuousLinearMap.apply ℂ Profile z
  have hL (s:Window d.T) (A:ProfileOp) :
      L (operatorGenerator d s A)=generator d s (L A) := rfl
  exact propagator_intertwining d.hT (operatorGenerator d) (generator d) L hL
    (ContinuousLinearMap.id ℂ Profile) t

private theorem represented_firstIntegral (d : PhysicalData) :
    representedCurve d (firstTensorIntegral d)=operatorFirstIntegral d := by
  rw [firstTensorIntegral,represented_integral]
  have he : representedCurve d (primitiveCurve d)=generator d := by
    apply ContinuousMap.ext
    intro t
    exact primitiveTensor_represents d t
  exact congrArg (integralCurve d.hT) he

private theorem represented_inhomogeneity (d : PhysicalData) :
    representedCurve d (tensorInhomogeneity d)=
      volterra d.hT (operatorGenerator d) (operatorFirstIntegral d) := by
  rw [tensorInhomogeneity,represented_integral]
  apply ContinuousMap.ext
  intro t
  change (∫ s in (0:ℝ)..(t:ℝ),extend d.hT (representedCurve d (tensorForcing d)) s)=
    ∫ s in (0:ℝ)..(t:ℝ),integrand d.hT (operatorGenerator d) (operatorFirstIntegral d) s
  apply intervalIntegral.integral_congr
  intro s _
  have hs := DFunLike.congr_fun (represented_firstIntegral d) (clip d.T d.hT s)
  change represent (firstTensorIntegral d (clip d.T d.hT s))=
    operatorFirstIntegral d (clip d.T d.hT s) at hs
  exact (leftAction_represents (generator d (clip d.T d.hT s))
    (firstTensorIntegral d (clip d.T d.hT s))).trans
    (congrArg (fun A:ProfileOp => (generator d (clip d.T d.hT s)).comp A) hs)

private theorem linear_second_remainder {V:Type*} [AddCommGroup V] [Module ℂ V]
    (K:V →ₗ[ℂ] V) (N I A:V) (hN:N=I+K N) (hA:K I=A) :
    N-I-A=K A+K (N-I-A) := by
  have he : N-I=K N := sub_eq_iff_eq_add.mpr (hN.trans (add_comm I (K N)))
  calc
    _ = K N-A := congrArg (fun x:V => x-A) he
    _ = _ := by rw [map_sub,map_sub,hA]; abel

theorem pairRemainder_represents (d : PhysicalData) (t : Window d.T) :
    represent (pairRemainder d t)=
      transport d t-ContinuousLinearMap.id ℂ Profile-operatorFirstIntegral d t := by
  let R : Curves d.T ProfileOp := operatorSolution d-
    ContinuousMap.const (Window d.T) (ContinuousLinearMap.id ℂ Profile)-operatorFirstIntegral d
  have hN := solution_integral_equation d.hT (operatorGenerator d) (ContinuousLinearMap.id ℂ Profile)
  have hA : volterra d.hT (operatorGenerator d)
      (ContinuousMap.const (Window d.T) (ContinuousLinearMap.id ℂ Profile))=operatorFirstIntegral d := by
    apply ContinuousMap.ext
    intro s
    change (∫ r in (0:ℝ)..(s:ℝ),(generator d (clip d.T d.hT r)).comp
      (ContinuousLinearMap.id ℂ Profile))=
        ∫ r in (0:ℝ)..(s:ℝ),generator d (clip d.T d.hT r)
    apply intervalIntegral.integral_congr
    intro r _
    exact ContinuousLinearMap.comp_id _
  have hR : R=volterra d.hT (operatorGenerator d) (operatorFirstIntegral d)+
      volterra d.hT (operatorGenerator d) R := by
    exact linear_second_remainder (volterra d.hT (operatorGenerator d)).toLinearMap
      (operatorSolution d) (ContinuousMap.const (Window d.T) (ContinuousLinearMap.id ℂ Profile))
      (operatorFirstIntegral d) hN hA
  have hD : representedCurve d (pairRemainder d)=
      volterra d.hT (operatorGenerator d) (operatorFirstIntegral d)+
      volterra d.hT (operatorGenerator d) (representedCurve d (pairRemainder d)) := by
    have he := congrArg (representedCurve d)
      (inhomogeneous_equation d.hT (tensorGenerator d) (tensorInhomogeneity d))
    change representedCurve d (pairRemainder d)=representedCurve d
      (tensorInhomogeneity d+volterra d.hT (tensorGenerator d) (pairRemainder d)) at he
    rw [representedCurve_add,represented_inhomogeneity,represented_volterra] at he
    exact he
  have hu := (inhomogeneous_unique d.hT (operatorGenerator d) _ _ hD).trans
    (inhomogeneous_unique d.hT (operatorGenerator d) _ R hR).symm
  have ht := DFunLike.congr_fun hu t
  change represent (pairRemainder d t)=operatorSolution d t-
    ContinuousLinearMap.id ℂ Profile-operatorFirstIntegral d t at ht
  rw [operatorSolution_actual] at ht
  exact ht

/-- The literal LOWER-LEFT profile block used by ROOT's actual event consumer. -/
def gamma (d : PhysicalData) (t : Window d.T) : OneOp := entry (transport d t) 1 0
/-- The literal UPPER-LEFT profile block, without a relabelled diagonal. -/
def alpha (d : PhysicalData) (t : Window d.T) : OneOp := entry (transport d t) 0 0
def firstPairTensor (d : PhysicalData) (t : Window d.T) : PairTensor :=
  ∫ s in (0:ℝ)..(t:ℝ),(-phaseRate d.hbar) • ((d.g:ℂ) •
    pairTensor (c := d.c) (Lambda := d.Lambda) d.hmu d.chi d.hchi d.hbar (phi d) s)
def higherPairTensor (d : PhysicalData) (t : Window d.T) : PairTensor := pairRemainder d t 1 0
def totalPairTensor (d : PhysicalData) (t : Window d.T) : PairTensor :=
  firstPairTensor d t+higherPairTensor d t

private theorem firstIntegral_lowerLeft (d : PhysicalData) (t : Window d.T) :
    firstTensorIntegral d t 1 0=firstPairTensor d t := by
  let L0 : (Fin 2 → PairTensor) →L[ℂ] PairTensor :=
    ContinuousLinearMap.proj (R := ℂ) (i := (0:Fin 2))
  let L1 : PairArray →L[ℂ] (Fin 2 → PairTensor) :=
    ContinuousLinearMap.proj (R := ℂ) (i := (1:Fin 2))
  let L : PairArray →L[ℂ] PairTensor := L0.comp L1
  have he := integralCurve_map d.hT L (primitiveCurve d) t
  change L (integralCurve d.hT (primitiveCurve d) t)=_
  apply he.trans
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s∈Icc (0:ℝ) (t:ℝ) := by simpa only [uIcc_of_le t.property.1] using hs
  have hsT : s∈Window d.T := ⟨hs'.1,hs'.2.trans t.property.2⟩
  exact (congrArg L (extend_on_window d.hT (primitiveCurve d) ⟨s,hsT⟩)).trans
    (primitiveTensor_lowerLeft d s)

private theorem entry_sub (A B:ProfileOp) (i j:Fin 2) :
    entry (A-B) i j=entry A i j-entry B i j := by
  apply ContinuousLinearMap.ext
  intro f
  exact map_sub (projection i) (A (injection j f)) (B (injection j f))

private theorem entry_identity_lower : entry (ContinuousLinearMap.id ℂ Profile) 1 0=0 := by
  apply ContinuousLinearMap.ext
  intro f
  rfl

theorem actual_gamma_pairBlock (d : PhysicalData) (t : Window d.T) :
    gamma d t=pairBlock (totalPairTensor d t) := by
  have he : entry (represent (pairRemainder d t)) 1 0=
      entry (transport d t-ContinuousLinearMap.id ℂ Profile-operatorFirstIntegral d t) 1 0 :=
    congrArg (fun A:ProfileOp => entry A 1 0) (pairRemainder_represents d t)
  have hF := DFunLike.congr_fun (represented_firstIntegral d) t
  have hA : entry (represent (firstTensorIntegral d t)) 1 0=entry (operatorFirstIntegral d t) 1 0 :=
    congrArg (fun A:ProfileOp => entry A 1 0) hF
  rw [represent_entry,firstIntegral_lowerLeft] at hA
  rw [represent_entry,entry_sub,entry_sub,entry_identity_lower,sub_zero] at he
  rw [← hA] at he
  change pairBlock (higherPairTensor d t)=gamma d t-pairBlock (firstPairTensor d t) at he
  rw [totalPairTensor,pairBlock_add,he]
  abel

theorem higherPairTensor_uniform (d : PhysicalData) (t : Window d.T) :
    ‖higherPairTensor d t‖≤remainderConstant d :=
  ((norm_le_pi_norm (pairRemainder d t 1) 0).trans
    ((norm_le_pi_norm (pairRemainder d t) 1).trans ((pairRemainder d).norm_coe_le_norm t))).trans
      (pairRemainder_uniform d)

private theorem operatorGenerator_norm (d : PhysicalData) :
    ‖operatorGenerator d‖≤primitiveConstant d := by
  apply (ContinuousMap.norm_le _ (primitiveConstant_nonneg d)).2
  intro t
  exact (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun A =>
    ContinuousLinearMap.opNorm_comp_le _ _)).trans (generator_uniform d t)

theorem actual_alpha_uniform (d : PhysicalData) (t : Window d.T) :
    ‖alpha d t‖≤Real.exp (primitiveConstant d*d.T) := by
  apply (entry_norm (transport d t) 0 0).trans
  rw [← operatorSolution_actual]
  calc
    _ ≤ ‖operatorSolution d‖ := (operatorSolution d).norm_coe_le_norm t
    _ ≤ Real.exp (‖operatorGenerator d‖*d.T)*1 :=
      (solution_norm_bound d.hT (operatorGenerator d) (ContinuousLinearMap.id ℂ Profile)).trans
        (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.exp_pos _).le)
    _ ≤ Real.exp (primitiveConstant d*d.T) := by
      rw [mul_one]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (operatorGenerator_norm d) d.hT)

/-- Exact actual exterior consumer. Neither the first-order norm lower bound
nor a global event conclusion is smuggled in: ROOT supplies/constructs that
separate analytic lower bound against this SAME literal firstPairTensor. -/
theorem actual_uniform_pair_remainder (d : PhysicalData) (t : Window d.T) :
    gamma d t=pairBlock (firstPairTensor d t+higherPairTensor d t) ∧
    ‖higherPairTensor d t‖≤remainderConstant d ∧
    ‖alpha d t‖≤Real.exp (primitiveConstant d*d.T) :=
  ⟨actual_gamma_pairBlock d t,higherPairTensor_uniform d t,actual_alpha_uniform d t⟩

theorem actual_totalPair_lower_bound (d : PhysicalData) (t : Window d.T) :
    ‖firstPairTensor d t‖-remainderConstant d≤‖totalPairTensor d t‖ := by
  have h := norm_sub_le (totalPairTensor d t) (higherPairTensor d t)
  have he : totalPairTensor d t-higherPairTensor d t=firstPairTensor d t := by
    rw [totalPairTensor]; abel
  rw [he] at h
  linarith [higherPairTensor_uniform d t]

end SixBirdsQGGR.Literature.ActualUniformPairRemainder
end
