import SixBirdsQGGR.Literature.ActualHeatLocalization
import SixBirdsQGGR.Literature.ActualSharpEnergyReturn
import SixBirdsQGGR.Literature.ActualPhysicalNormalOrdering
import SixBirdsQGGR.Literature.ActualConnectedSourceReturn
import SixBirdsQGGR.Literature.ActualPhysicalFourierState
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend

open scoped ContDiff



/-! Actual positive-time Newton return for the ORIGINAL sharp packet.
The spatial profile is the already independently defined physical Fourier
multiplier. A bounded positive part of the true Newton kernel is sufficient;
no totalized nonintegrable real integral is treated as an infinite energy.
This file does not by itself prove the exact sharp-state form-domain return
or identify the full-T00 occupation expectation. Those are separate inputs
to the original Eq88 conclusion, not supplied assumptions of this estimate.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal

namespace SixBirdsQGGR.Literature.ActualSharpSourceDomainReturn.HeatNewton

open ActualHeatLocalization ActualHeatLocalization.Continuation
open FiniteTimeScalarAdapter
abbrev Energy := ActualSharpEnergyReturn.heatEnergy

/-- A total auxiliary parameterization; only the positive heat-time filter
is used. It leaves the prepared state fixed. -/
def heatedPacket (mu R : ℝ) (X : Space) (epsilon : ℝ) : Position :=
  if he : 0 < epsilon then timeProfile he mu (Source.packet R X) else 0

def inside (R delta : ℝ) (X : Space) : Set Space :=
  (exteriorSet R delta X)ᶜ

def observationBudget (R delta : ℝ) (q X : Space) : ℝ :=
  dist q X + R + delta + 1

/-- An integrable bounded positive part of the Newton kernel. -/
def lowerNewtonKernel (D : ℝ) (q x : Space) : ℝ :=
  1 / max D (dist q x)

def lowerNewtonValue (D : ℝ) (q : Space) (v : Position) : ℝ :=
  ∫ x, lowerNewtonKernel D q x * ‖v x‖^2

/-- The actual positive Newton form, valued in the extended nonnegative reals.
Its value at the singleton x=q is harmless for Lebesgue integration. -/
def newtonForm (q : Space) (v : Position) : ℝ≥0∞ :=
  ∫⁻ x, (ENNReal.ofReal (dist q x))⁻¹ * ENNReal.ofReal (‖v x‖^2)

private theorem position_norm_sq (v : Position) :
    ‖v‖^2 = ∫ x, ‖v x‖^2 := by
  have hi := congrArg (fun z : ℂ => RCLike.re z) (L2.inner_def v v)
  change RCLike.re (inner ℂ v v) = RCLike.re (∫ x, inner ℂ (v x) (v x)) at hi
  rw [← integral_re (𝕜 := ℂ) (L2.integrable_inner v v)] at hi
  simpa (config := {congrConsts := false}) only [inner_self_eq_norm_sq_to_K,RCLike.re_ofReal_pow] using hi

private theorem square_integrable (v : Position) :
    Integrable (fun x => ‖v x‖^2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)

private theorem mask_norm_sq (S : Set Space) (hS : MeasurableSet S) (v : Position) :
    ‖mask S hS v‖^2 = ∫ x in S, ‖v x‖^2 := by
  rw [position_norm_sq,← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [mask_ae S hS v] with x hx
  rw [hx]
  by_cases hs : x ∈ S
  · simp (config := {congrConsts := false}) only [Set.indicator_of_mem hs]
  · simp [Set.indicator_of_notMem hs]

private theorem heated_norm_energy {epsilon : ℝ} (he : 0 < epsilon)
    (mu R : ℝ) (X : Space) :
    ‖heatedPacket mu R X epsilon‖^2 = Energy mu R X epsilon := by
  have hv : heatedPacket mu R X epsilon = timeProfile he mu (Source.packet R X) := by
    exact dif_pos he
  exact (congrArg (fun v : Position => ‖v‖^2) hv).trans
    (time_profile_norm_sq he mu (Source.packet R X))

private theorem local_energy_lower {mu epsilon delta R : ℝ}
    (hm : 0 < mu) (he : 0 < epsilon) (hd : 0 < delta) (hR : 0 < R) (X : Space) :
    Energy mu R X epsilon - (exteriorConstant mu delta)^2 ≤
      ∫ x in inside R delta X, ‖heatedPacket mu R X epsilon x‖^2 := by
  let v := heatedPacket mu R X epsilon
  have hO := exterior_set_measurable R delta X
  have hsplit := integral_add_compl hO (square_integrable v)
  have hext : (∫ x in exteriorSet R delta X, ‖v x‖^2) ≤
      (exteriorConstant mu delta)^2 := by
    rw [← mask_norm_sq _ hO v]
    have hbound := actual_sharp_exterior_norm hm he hd hR X
    have hv : v = timeProfile he mu (Source.packet R X) := by
      simp (config := {congrConsts := false}) only [v,heatedPacket,dif_pos he]
    rw [← hv] at hbound
    exact (sq_le_sq₀ (norm_nonneg _) (exterior_constant_nonneg hm hd)).mpr hbound
  have hn := heated_norm_energy he mu R X
  rw [position_norm_sq] at hn
  change (∫ x, ‖v x‖^2) = Energy mu R X epsilon at hn
  change Energy mu R X epsilon - _ ≤ ∫ x in (exteriorSet R delta X)ᶜ, ‖v x‖^2
  linarith

private theorem observation_budget_pos {R delta : ℝ} (hR : 0 < R) (hd : 0 < delta)
    (q X : Space) : 0 < observationBudget R delta q X := by
  unfold observationBudget
  linarith [show 0 ≤ dist q X from dist_nonneg]

private theorem lower_kernel_nonneg {D : ℝ} (hD : 0 < D) (q x : Space) :
    0 ≤ lowerNewtonKernel D q x := by
  exact (one_div_pos.mpr (hD.trans_le (le_max_left _ _))).le

private theorem lower_kernel_le {D : ℝ} (hD : 0 < D) (q x : Space) :
    lowerNewtonKernel D q x ≤ 1/D :=
  one_div_le_one_div_of_le hD (le_max_left _ _)

private theorem lower_newton_integrable {D : ℝ} (hD : 0 < D) (q : Space) (v : Position) :
    Integrable (fun x => lowerNewtonKernel D q x * ‖v x‖^2) volume := by
  have hc : Continuous (lowerNewtonKernel D q) := by
    unfold lowerNewtonKernel
    exact continuous_const.div (continuous_const.max (continuous_const.dist continuous_id))
      (fun x => (hD.trans_le (le_max_left D (dist q x))).ne')
  apply ((square_integrable v).const_mul (1/D)).mono'
    (hc.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable v).norm.pow 2))
  exact ae_of_all _ fun x => by
    dsimp only [Pi.mul_apply,Pi.pow_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (lower_kernel_nonneg hD q x) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (lower_kernel_le hD q x) (sq_nonneg _)

private theorem lower_kernel_inside {R delta : ℝ} (q X x : Space)
    (hx : x ∈ inside R delta X) :
    lowerNewtonKernel (observationBudget R delta q X) q x =
      1 / observationBudget R delta q X := by
  have hx' : dist x X ≤ R+delta := by
    change ¬ R+delta < dist x X at hx
    exact le_of_not_gt hx
  have ht := dist_triangle q X x
  rw [dist_comm X x] at ht
  have hle : dist q x ≤ observationBudget R delta q X := by
    unfold observationBudget
    linarith
  rw [lowerNewtonKernel,max_eq_left hle]

/-- One bound, valid for every observation point and every positive heat time.
It is the exact positive Newton comparison consumed by the source obstruction. -/
theorem actual_heat_lower_newton_floor {mu epsilon delta R : ℝ}
    (hm : 0 < mu) (he : 0 < epsilon) (hd : 0 < delta) (hR : 0 < R) (q X : Space) :
    (Energy mu R X epsilon - (exteriorConstant mu delta)^2) /
        observationBudget R delta q X ≤
      lowerNewtonValue (observationBudget R delta q X) q (heatedPacket mu R X epsilon) := by
  let D := observationBudget R delta q X
  let v := heatedPacket mu R X epsilon
  have hD := observation_budget_pos hR hd q X
  have hi := lower_newton_integrable hD q v
  have hpos : 0 ≤ᵐ[volume] (fun x => lowerNewtonKernel D q x * ‖v x‖^2) :=
    ae_of_all _ fun x => mul_nonneg (lower_kernel_nonneg hD q x) (sq_nonneg _)
  have hset := setIntegral_le_integral (s := inside R delta X) hi hpos
  have hconst : (∫ x in inside R delta X, lowerNewtonKernel D q x * ‖v x‖^2) =
      (1/D)*(∫ x in inside R delta X, ‖v x‖^2) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (exterior_set_measurable R delta X).compl
    intro x hx
    dsimp only
    rw [lower_kernel_inside q X x hx]
  rw [hconst] at hset
  have hloc := local_energy_lower hm he hd hR X
  have h := mul_le_mul_of_nonneg_left hloc (one_div_pos.mpr hD).le
  have hdiv : (Energy mu R X epsilon - (exteriorConstant mu delta)^2) / D ≤
      (1/D)*(∫ x in inside R delta X, ‖v x‖^2) := by
    simpa (config := {congrConsts := false}) only [div_eq_mul_inv,one_div,one_mul,mul_comm,D,v] using h
  exact hdiv.trans hset

/-- The same single actual packet gives divergence at every fixed observation
point over the full positive heat-time filter, rather than sampled cutoffs. -/
theorem actual_heat_lower_newton_tendsto {mu delta R : ℝ}
    (hm : 0 < mu) (hd : 0 < delta) (hR : 0 < R) (q X : Space) :
    Tendsto (fun epsilon => lowerNewtonValue (observationBudget R delta q X) q
      (heatedPacket mu R X epsilon)) (𝓝[>] (0:ℝ)) atTop := by
  have hD := observation_budget_pos hR hd q X
  have hE := ActualSharpEnergyReturn.actual_heat_energy_tendsto hR mu X
  apply tendsto_atTop.2
  intro M
  have hlarge := hE.eventually_ge_atTop
    (M * observationBudget R delta q X + (exteriorConstant mu delta)^2)
  filter_upwards [self_mem_nhdsWithin,hlarge] with epsilon he hlarge
  have hfloor := actual_heat_lower_newton_floor hm he hd hR q X
  exact ((le_div_iff₀ hD).mpr (by linarith)).trans hfloor

private theorem lower_newton_le_form {D : ℝ} (hD : 0 < D) (q : Space) (v : Position) :
    ENNReal.ofReal (lowerNewtonValue D q v) ≤ newtonForm q v := by
  have hi := lower_newton_integrable hD q v
  have hn : 0 ≤ᵐ[volume] (fun x => lowerNewtonKernel D q x * ‖v x‖^2) :=
    ae_of_all _ fun x => mul_nonneg (lower_kernel_nonneg hD q x) (sq_nonneg _)
  rw [lowerNewtonValue,ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_mono
  intro x
  dsimp only
  rw [ENNReal.ofReal_mul (lower_kernel_nonneg hD q x)]
  apply mul_le_mul_right'
  change ENNReal.ofReal (1 / max D (dist q x)) ≤ (ENNReal.ofReal (dist q x))⁻¹
  rw [one_div,ENNReal.ofReal_inv_of_pos (hD.trans_le (le_max_left _ _))]
  exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- The true positive Newton form diverges, with no sampled-cutoff or
totalized-real-integral interpretation. The actual field and exact-state
identifications remain explicitly separate from this analytic return. -/
theorem actual_heat_newton_form_tendsto {mu delta R : ℝ}
    (hm : 0 < mu) (hd : 0 < delta) (hR : 0 < R) (q X : Space) :
    Tendsto (fun epsilon => newtonForm q (heatedPacket mu R X epsilon))
      (𝓝[>] (0:ℝ)) (𝓝 ⊤) := by
  have h := ENNReal.tendsto_ofReal_atTop.comp
    (actual_heat_lower_newton_tendsto hm hd hR q X)
  exact tendsto_nhds_top_mono' h (fun epsilon =>
    lower_newton_le_form (observation_budget_pos hR hd q X) q _)

end SixBirdsQGGR.Literature.ActualSharpSourceDomainReturn.HeatNewton

end



/-! P6449 SOURCE CANDIDATE. ROOT alone compiles/qualifies.
Actual singleton-profile physical fields on genuine tensor Fock; true physical
vacuum subtraction; original balanced particle preparations and four spin tags.
No field-expectation, normal-ordering or positive-density equality is data.
The test vectors remain arbitrary full one-particle L2 vectors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped TensorProduct InnerProductSpace BigOperators Topology
open UniformSpace

namespace SixBirdsQGGR.Literature.ActualSharpSourceDomainReturn.Stress
open ActualFiniteModeFockIdentification
open DimensionIndependentPhysicalSectors
open ActualSourceWordReturn.OneBody
open ActualConnectedSourceReturn
open ActualSourceSecondTaylorExpansion.Homogeneity

abbrev Mode := ActualPhysicalSourceKernel.OneParticle
abbrev End := JointFinite →ₗ[ℂ] JointFinite

local instance stressJointGroup : AddCommGroup JointFinite := Module.addCommMonoidToAddCommGroup ℂ
local instance stressOneOpComplex : NormedSpace ℂ (Mode →L[ℂ] Mode) := ActualSourceWordReturn.Pair.pairReturnOneOpComplex
local instance stressOneOpModule : Module ℂ (Mode →L[ℂ] Mode) := ActualSourceWordReturn.Pair.pairReturnOneOpModule
local instance stressSymFockNormed : NormedAddCommGroup SymmetricFock := symmetricFockNormed
local instance stressSymFockComplex : NormedSpace ℂ SymmetricFock := symmetricFockComplex
local instance stressFockReal : NormedSpace ℝ ChargedFock := physicalFockReal
local instance stressFockRealModule : Module ℝ ChargedFock := physicalFockRealModule
local instance stressFockNormed : NormedAddCommGroup ChargedFock := physicalFockNormed
local instance stressFockSeminormed : SeminormedAddCommGroup ChargedFock := physicalFockSeminormed
local instance stressFockAddGroup : AddCommGroup ChargedFock := physicalFockAddGroup
local instance stressFockAddMonoid : AddCommMonoid ChargedFock := physicalFockAddMonoid
local instance stressFockInner : InnerProductSpace ℂ ChargedFock := physicalFockInner
local instance stressFockComplex : NormedSpace ℂ ChargedFock := physicalFockComplex
local instance stressFockModule : Module ℂ ChargedFock := physicalFockModule
local instance stressSectorInner (n m : ℕ) : InnerProductSpace ℂ (Sector n m) := physicalSectorInner n m
local instance stressSectorComplex (n m : ℕ) : NormedSpace ℂ (Sector n m) := physicalSectorComplex n m
local instance stressSectorModule (n m : ℕ) : Module ℂ (Sector n m) := physicalSectorModule n m
local instance stressSymmetricNormed (n : ℕ) : NormedAddCommGroup (symmetricPower n) := symmetricDegreeNormed n
local instance stressSymmetricComplex (n : ℕ) : NormedSpace ℂ (symmetricPower n) := symmetricDegreeComplex n
local instance stressCompletedComplex (n : ℕ) : NormedSpace ℂ (CompletedPower n) := completedDegreeComplex n
local instance stressCompletedNormed (n : ℕ) : NormedAddCommGroup (CompletedPower n) := homCompletedNormed n

def grade (n : ℕ) (x : symmetricPower n) : FiniteFock := DFinsupp.single n x
def pureJoint (n m : ℕ) (x : symmetricPower n) (y : symmetricPower m) : JointFinite :=
  grade n x ⊗ₜ[ℂ] grade m y
def sourceJoint (e : Fin 4 → Mode) (N : ℕ) (b : Branch) : JointFinite :=
  pureJoint (N+N) 0 (sourceNN (branchModes e b) N) vacuum0

theorem create_grade (n : ℕ) (g : Mode) (x : symmetricPower n) :
    createFinite g (grade n x) = grade (n+1) (createDegree n g x) := by
  simp (config := {congrConsts := false}) only [grade,createFinite,DFinsupp.lsum_single,LinearMap.comp_apply,DFinsupp.lsingle_apply] <;> rfl

theorem annihilate_grade_succ (n : ℕ) (g : Mode) (x : symmetricPower (n+1)) :
    annihilateFinite g (grade (n+1) x) = grade n (annihilateDegree n g x) := by
  simp (config := {congrConsts := false}) only [grade,annihilateFinite,DFinsupp.lsum_single,lowerDegree,
    LinearMap.comp_apply,DFinsupp.lsingle_apply] <;> rfl

theorem annihilate_grade_zero (g : Mode) (x : symmetricPower 0) :
    annihilateFinite g (grade 0 x) = 0 := by
  simp (config := {congrConsts := false}) only [grade,annihilateFinite,DFinsupp.lsum_single,lowerDegree,LinearMap.zero_apply] <;> rfl

theorem pure_joint_embedding (n m : ℕ) (x : symmetricPower n) (y : symmetricPower m) :
    jointEmbedding (pureJoint n m x y) = sectorInclusion n m (HilbertTensor.tmul x y) := by
  simp (config := {congrConsts := false}) only [jointEmbedding,pureJoint,grade,LinearMap.comp_apply,TensorProduct.map_tmul,
    ActualFiniteModeFockIdentification.finiteEmbedding,DFinsupp.lsum_single,lp.lsingle_apply,
    sectorInclusion_tmul]
  rfl

theorem source_joint_embedding (e : Fin 4 → Mode) (N : ℕ) (b : Branch) :
    jointEmbedding (sourceJoint e N b) = sourceFock e N b := by
  rw [sourceJoint,pure_joint_embedding]
  simp (config := {congrConsts := false}) only [sourceFock,sourceCore,DimensionIndependentPhysicalSectors.finiteEmbedding_single,sourceSector]

/-- Eq14's N! is earned from the original balanced permutation word and the
actual ordered creator monomial, rather than hidden in a normalized-state premise. -/
theorem source_particle_factorial (q : Fin 2 → Mode) (N : ℕ) :
    grade (N+N) (sourceNN q N) = (1/(N.factorial:ℂ)) •
      creationWord q (N+N) (SourceModeFockIsometry.blockWord N N) := by
  have hnorm : normalization (SourceModeFockIsometry.blockWord N N) =
      Real.sqrt ((N+N).factorial:ℝ)/(N.factorial:ℝ) := by
    unfold normalization
    rw [stabilizer_card_colors,Fin.prod_univ_two,
      show colorCount (SourceModeFockIsometry.blockWord N N) 0 = N from
        SourceModeFockIsometry.block_count_zero N N,
      show colorCount (SourceModeFockIsometry.blockWord N N) 1 = N from
        SourceModeFockIsometry.block_count_one N N,
      Nat.cast_mul,← pow_two,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
  rw [creation_word_factorial,smul_smul]
  change (DFinsupp.single (N+N) (sourceNN q N) : FiniteFock) = _
  simp (config := {congrConsts := false}) only [rawFiniteWord,← DFinsupp.single_smul]
  congr 1
  apply Subtype.ext
  delta ActualSourceWordReturn.OneBody.sourceNN
  simp (config := {congrConsts := false}) only [wordVector,normalizedWord,Submodule.coe_smul,hnorm]
  congr 1
  push_cast
  ring

theorem source_joint_factorial (e : Fin 4 → Mode) (N : ℕ) (b : Branch) :
    sourceJoint e N b = (1/(N.factorial:ℂ)) •
      (creationWord (branchModes e b) (N+N) (SourceModeFockIsometry.blockWord N N)
        ⊗ₜ[ℂ] ActualPhysicalNormalOrdering.finiteVacuum) := by
  unfold sourceJoint pureJoint
  rw [source_particle_factorial,TensorProduct.smul_tmul']
  rfl

theorem vacuum_zero_self : inner ℂ vacuum0 vacuum0 = 1 := by
  have hp : ‖ActualFiniteModeFockIdentification.pure 0 (fun j => Fin.elim0 j)‖ = 1 := by
    change ‖(1:ℂ)‖ = 1
    exact norm_one
  simp (config := {congrConsts := false}) [vacuum0,symTensor,completePure,hp]

theorem pure_joint_inner (n m : ℕ) (x y : symmetricPower n) (z w : symmetricPower m) :
    inner ℂ (jointEmbedding (pureJoint n m x z)) (jointEmbedding (pureJoint n m y w)) =
      inner ℂ x y*inner ℂ z w := by
  have hx := pure_joint_embedding n m x z
  have hy := pure_joint_embedding n m y w
  calc
    _ = inner ℂ (sectorInclusion n m (HilbertTensor.tmul x z))
        (sectorInclusion n m (HilbertTensor.tmul y w)) :=
      congrArg₂ (fun a b : ChargedFock => inner ℂ a b) hx hy
    _ = inner ℂ (HilbertTensor.tmul x z) (HilbertTensor.tmul y w) :=
      (sectorInclusion n m).inner_map_map _ _
    _ = _ := by simp (config := {congrConsts := false}) only [HilbertTensor.tmul_apply,Completion.inner_coe,TensorProduct.inner_tmul]

theorem pair_grade_orthogonal (n : ℕ) (x : symmetricPower n)
    (y : symmetricPower (n+1)) (z : symmetricPower 1) :
    inner ℂ (jointEmbedding (pureJoint n 0 x vacuum0))
      (jointEmbedding (pureJoint (n+1) 1 y z)) = 0 := by
  have hx := pure_joint_embedding n 0 x vacuum0
  have hy := pure_joint_embedding (n+1) 1 y z
  calc
    _ = inner ℂ (sectorInclusion n 0 (HilbertTensor.tmul x vacuum0))
        (sectorInclusion (n+1) 1 (HilbertTensor.tmul y z)) :=
      congrArg₂ (fun a b : ChargedFock => inner ℂ a b) hx hy
    _ = 0 := sector_orthogonal (n,0) (n+1,1)
      (by intro h; have hv := congrArg Prod.snd h; omega) _ _

theorem one_body_zero_degree (A : Mode →L[ℂ] Mode) : oneBodyDegree 0 A = 0 := by
  have hb := oneBodyDegree_opNorm_bound 0 A
  have hz : ‖oneBodyDegree 0 A‖ ≤ 0 := by simpa (config := {congrConsts := false}) only [Nat.cast_zero,zero_mul] using hb
  exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))

/-- Only the true vacuum CCR is needed here; it is derived from the accepted
actual insertion/deletion identity, including the n=0 boundary. -/
theorem vacuum_annihilate_create (h : Mode) :
    annihilateFinite h (createFinite h ActualPhysicalNormalOrdering.finiteVacuum) =
      inner ℂ h h • ActualPhysicalNormalOrdering.finiteVacuum := by
  change annihilateFinite h (createFinite h (grade 0 vacuum0)) = _
  rw [create_grade,annihilate_grade_succ]
  have hc := congrArg (fun L : symmetricPower 0 →L[ℂ] symmetricPower 0 => L vacuum0)
    (ActualSourceWordReturn.Pair.annihilate_create_degree 0 h h)
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,one_body_zero_degree,
    ContinuousLinearMap.zero_apply,add_zero] at hc
  rw [hc]
  simp (config := {congrConsts := false}) only [grade,DFinsupp.single_smul]
  rfl

/-- Small bridge copied from the accepted private source-word calculation;
it exposes full-profile creation homogeneity needed for the rank-one return. -/
theorem create_mode_smul (k : ℕ) (a : ℂ) (g : Mode) (v : symmetricPower k) :
    createDegree k (a • g) v = a • createDegree k g v := by
  change (Real.sqrt (k+1:ℝ):ℂ) •
    (symmetricPower (k+1)).orthogonalProjection
      (completePrepend k (a • g) (v : CompletedPower k)) =
    a • ((Real.sqrt (k+1:ℝ):ℂ) • (symmetricPower (k+1)).orthogonalProjection
      (completePrepend k g (v : CompletedPower k)))
  rw [← powerStep_prepend,← powerStep_prepend]
  simp (config := {congrConsts := false}) only [map_smul,ContinuousLinearMap.smul_apply]
  exact smul_comm _ _ _

theorem rank_one_on_word (q : Fin 2 → Mode) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin (k+1) → Fin 2) (g : Mode) :
    oneBodyDegree (k+1) (InnerProductSpace.rankOne ℂ g g) (wordVector q a) =
      createDegree k g (annihilateDegree k g (wordVector q a)) := by
  calc
    _ = ∑ r : Fin 2, createDegree k (inner ℂ g (q r) • g)
        (annihilateDegree k (q r) (wordVector q a)) := by
      simpa (config := {congrConsts := false}) only [InnerProductSpace.rankOne_apply] using
        oneBody_word_action q hq k a (InnerProductSpace.rankOne ℂ g g)
    _ = createDegree k g (∑ r : Fin 2, inner ℂ g (q r) •
        annihilateDegree k (q r) (wordVector q a)) := by
      simp (config := {congrConsts := false}) only [create_mode_smul,map_sum,map_smul]
    _ = _ := congrArg (createDegree k g) (annihilate_word_expand q hq k a g).symm

theorem number_finite_word (q : Fin 2 → Mode) (hq : Orthonormal ℂ q)
    (n : ℕ) (a : Fin n → Fin 2) (g : Mode) :
    createFinite g (annihilateFinite g (grade n (wordVector q a))) =
      grade n (oneBodyDegree n (InnerProductSpace.rankOne ℂ g g) (wordVector q a)) := by
  cases n with
  | zero =>
      rw [annihilate_grade_zero,map_zero,one_body_zero_degree,ContinuousLinearMap.zero_apply]
      simp (config := {congrConsts := false}) only [grade,DFinsupp.single_zero]
  | succ k => rw [annihilate_grade_succ,create_grade,rank_one_on_word q hq k a g]

def rawSquare (s : ℂ) (g h : Mode) : End :=
  (createA g+s • annihilateB h)*(annihilateA g+s • createB h)

/-- Literal tensor-ladder expansion. The only vacuum term comes from b b†;
the pair-created vector remains present until its grade is tested. -/
theorem raw_square_action (s : ℂ) (g h : Mode) (f : FiniteFock) :
    rawSquare s g h (f ⊗ₜ[ℂ] ActualPhysicalNormalOrdering.finiteVacuum) =
      createFinite g (annihilateFinite g f) ⊗ₜ[ℂ] ActualPhysicalNormalOrdering.finiteVacuum +
      s • (createFinite g f ⊗ₜ[ℂ] createFinite h ActualPhysicalNormalOrdering.finiteVacuum) +
      (s^2*inner ℂ h h) • (f ⊗ₜ[ℂ] ActualPhysicalNormalOrdering.finiteVacuum) := by
  have hv : annihilateFinite h ActualPhysicalNormalOrdering.finiteVacuum = 0 :=
    annihilate_grade_zero h vacuum0
  simp (config := {congrConsts := false}) only [rawSquare,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,
    createA,annihilateA,createB,annihilateB,TensorProduct.map_tmul,LinearMap.id_apply,
    map_add,map_smul,vacuum_annihilate_create,hv,TensorProduct.tmul_zero,
    TensorProduct.zero_tmul,smul_zero,add_zero,zero_add,TensorProduct.tmul_smul,
    smul_smul,pow_two]
  module

def physicalSquare (time : Bool) (g h : Mode) : End :=
  if time then
    ActualPhysicalNormalOrdering.piPhysical (Fin 1) 1 (fun _ => g) (fun _ => h) (fun _ => 1) (fun _ => 1) *
      ActualPhysicalNormalOrdering.piConjugatePhysical (Fin 1) 1 (fun _ => g) (fun _ => h) (fun _ => 1) (fun _ => 1)
  else
    ActualPhysicalNormalOrdering.phiConjugatePhysical (Fin 1) 1 1 (fun _ => g) (fun _ => h) (fun _ => 1) (fun _ => 1) *
      ActualPhysicalNormalOrdering.phiPhysical (Fin 1) 1 1 (fun _ => g) (fun _ => h) (fun _ => 1) (fun _ => 1)

theorem sigma_one_square : (ActualPhysicalNormalOrdering.sigma 1:ℂ)^2 = 1/2 := by
  change (Real.sqrt (1/2):ℂ)^2 = 1/2
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

/-- These are the ACTUAL physical phi/pi polynomials, not a declared density.
The field's canonical 1/sqrt(2) factor produces exactly 1/2. -/
theorem physical_square_raw (time : Bool) (g h : Mode) :
    physicalSquare time g h = (1/2:ℂ) • rawSquare (if time then -1 else 1) g h := by
  cases time
  · simp (config := {congrConsts := false}) only [physicalSquare,Bool.false_eq_true,if_false,
      ActualPhysicalNormalOrdering.phiConjugatePhysical,ActualPhysicalNormalOrdering.phiPhysical,
      Fin.sum_univ_one,star_one,Complex.ofReal_one,one_mul,one_smul]
    rw [smul_mul_smul,← pow_two,sigma_one_square]
    simp (config := {congrConsts := false}) only [rawSquare,one_smul]
  · simp (config := {congrConsts := false}) only [physicalSquare,if_true,ActualPhysicalNormalOrdering.piPhysical,
      ActualPhysicalNormalOrdering.piConjugatePhysical,Fin.sum_univ_one,star_one,one_smul]
    rw [smul_mul_smul]
    have hs : (Complex.I*(ActualPhysicalNormalOrdering.sigma 1:ℂ))*
        (-Complex.I*(ActualPhysicalNormalOrdering.sigma 1:ℂ)) = 1/2 := by
      calc
        _ = -(Complex.I^2)*(ActualPhysicalNormalOrdering.sigma 1:ℂ)^2 := by ring
        _ = _ := by rw [Complex.I_sq,sigma_one_square]; ring
    rw [hs]
    have hminus (L : End) : (-1:ℂ) • L = -L := neg_one_smul ℂ L
    simp (config := {congrConsts := false}) only [rawSquare,hminus,sub_eq_add_neg]

def expectation (v : JointFinite) (L : End) : ℂ :=
  inner ℂ (jointEmbedding v) (jointEmbedding (L v))
def vacuumExpectation (L : End) : ℂ :=
  expectation ActualPhysicalNormalOrdering.jointVacuumFinite L
def normalOrdered (L : End) : End := L-vacuumExpectation L • LinearMap.id

theorem expectation_add (v : JointFinite) (L K : End) :
    expectation v (L+K) = expectation v L+expectation v K := by
  simp (config := {congrConsts := false}) only [expectation,LinearMap.add_apply,map_add,inner_add_right]
theorem expectation_smul (v : JointFinite) (c : ℂ) (L : End) :
    expectation v (c • L) = c*expectation v L := by
  simp (config := {congrConsts := false}) only [expectation,LinearMap.smul_apply,map_smul,inner_smul_right]

private def braFunctional (v : JointFinite) : JointFinite →ₗ[ℂ] ℂ :=
  ((innerSL ℂ (jointEmbedding v)).toLinearMap).comp jointEmbedding

private theorem bra_functional_apply (v w : JointFinite) :
    braFunctional v w = inner ℂ (jointEmbedding v) (jointEmbedding w) := by
  simp (config := {congrConsts := false}) only [braFunctional,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,innerSL_apply_apply]

theorem rank_one_diagonal (g q : Mode) :
    inner ℂ q (InnerProductSpace.rankOne ℂ g g q) = (‖inner ℂ g q‖^2:ℝ) := by
  rw [InnerProductSpace.rankOne_apply,inner_smul_right,
    ← inner_conj_symm q g,Complex.mul_conj,Complex.normSq_eq_norm_sq]

private theorem source_scalar_sum (s : ℂ) (e : Fin 4 → Mode) (he : Orthonormal ℂ e)
    (N : ℕ) (hN : 1 ≤ N) (b : Branch) (g h : Mode) :
    inner ℂ (jointEmbedding (sourceJoint e N b))
      (jointEmbedding (createFinite g (annihilateFinite g
        (grade (N+N) (sourceNN (branchModes e b) N))) ⊗ₜ[ℂ]
          ActualPhysicalNormalOrdering.finiteVacuum)) +
      s*inner ℂ (jointEmbedding (sourceJoint e N b))
        (jointEmbedding (createFinite g (grade (N+N) (sourceNN (branchModes e b) N)) ⊗ₜ[ℂ]
          createFinite h ActualPhysicalNormalOrdering.finiteVacuum)) +
      (s^2*inner ℂ h h)*inner ℂ (jointEmbedding (sourceJoint e N b))
        (jointEmbedding (sourceJoint e N b)) =
      (N:ℂ)*((‖inner ℂ g (e (firstIndex b.1))‖^2:ℝ)+
        (‖inner ℂ g (e (secondIndex b.2))‖^2:ℝ))+s^2*inner ℂ h h := by
  have hq := branchModes_orthonormal e he b
  have hn : createFinite g (annihilateFinite g (grade (N+N) (sourceNN (branchModes e b) N))) =
      grade (N+N) (oneBodyDegree (N+N) (InnerProductSpace.rankOne ℂ g g)
        (sourceNN (branchModes e b) N)) :=
    number_finite_word (branchModes e b) hq (N+N) (SourceModeFockIsometry.blockWord N N) g
  let v := sourceNN (branchModes e b) N
  let A := InnerProductSpace.rankOne ℂ g g
  have hnumA := congrArg (fun z : FiniteFock =>
    inner ℂ (jointEmbedding (sourceJoint e N b))
      (jointEmbedding (z ⊗ₜ[ℂ] ActualPhysicalNormalOrdering.finiteVacuum))) hn
  have hnumB : inner ℂ (jointEmbedding (sourceJoint e N b))
      (jointEmbedding (grade (N+N) (oneBodyDegree (N+N) A v) ⊗ₜ[ℂ]
        ActualPhysicalNormalOrdering.finiteVacuum)) =
      inner ℂ v (oneBodyDegree (N+N) A v)*inner ℂ vacuum0 vacuum0 :=
    pure_joint_inner (N+N) 0 v (oneBodyDegree (N+N) A v) vacuum0 vacuum0
  have hnumC : inner ℂ v (oneBodyDegree (N+N) A v)*inner ℂ vacuum0 vacuum0 =
      (N:ℂ)*((‖inner ℂ g (e (firstIndex b.1))‖^2:ℝ)+
        (‖inner ℂ g (e (secondIndex b.2))‖^2:ℝ)) := by
    rw [vacuum_zero_self,mul_one]
    have heval := sourceNN_oneBody_expectation (branchModes e b) hq N hN A
    simpa (config := {congrConsts := false}) only [v,A,branchModes,Function.comp_apply,
      branchIndex,if_pos rfl,show (1:Fin 2) ≠ 0 by decide,if_false,rank_one_diagonal] using heval
  have hnum := hnumA.trans (hnumB.trans hnumC)
  have hcg := create_grade (N+N) g v
  have hch : createFinite h ActualPhysicalNormalOrdering.finiteVacuum =
      grade 1 (createDegree 0 h vacuum0) := create_grade 0 h vacuum0
  have hpairA := congrArg₂ (fun z w : FiniteFock =>
    inner ℂ (jointEmbedding (sourceJoint e N b)) (jointEmbedding (z ⊗ₜ[ℂ] w))) hcg hch
  have hpairB : inner ℂ (jointEmbedding (sourceJoint e N b))
      (jointEmbedding (grade ((N+N)+1) (createDegree (N+N) g v) ⊗ₜ[ℂ]
        grade 1 (createDegree 0 h vacuum0))) = 0 :=
    pair_grade_orthogonal (N+N) v (createDegree (N+N) g v) (createDegree 0 h vacuum0)
  have hpair := hpairA.trans hpairB
  have hemb := source_joint_embedding e N b
  have hself := (congrArg₂ (fun z w : ChargedFock => inner ℂ z w) hemb hemb).trans
    (sourceFock_self e he N b)
  calc
    _ = (N:ℂ)*((‖inner ℂ g (e (firstIndex b.1))‖^2:ℝ)+
        (‖inner ℂ g (e (secondIndex b.2))‖^2:ℝ)) + s*0 + (s^2*inner ℂ h h)*1 := by
      exact congrArg₂ (fun z w : ℂ => z+w)
        (congrArg₂ (fun z w : ℂ => z+s*w) hnum hpair)
        (congrArg (fun z : ℂ => (s^2*inner ℂ h h)*z) hself)
    _ = _ := by ring

theorem raw_square_source_expectation (s : ℂ) (e : Fin 4 → Mode) (he : Orthonormal ℂ e)
    (N : ℕ) (hN : 1 ≤ N) (b : Branch) (g h : Mode) :
    expectation (sourceJoint e N b) (rawSquare s g h) =
      (N:ℂ)*((‖inner ℂ g (e (firstIndex b.1))‖^2:ℝ)+
        (‖inner ℂ g (e (secondIndex b.2))‖^2:ℝ)) + s^2*inner ℂ h h := by
  have ha := raw_square_action s g h (grade (N+N) (sourceNN (branchModes e b) N))
  rw [show grade (N+N) (sourceNN (branchModes e b) N) ⊗ₜ[ℂ]
      ActualPhysicalNormalOrdering.finiteVacuum = sourceJoint e N b from rfl] at ha
  let bra : JointFinite →ₗ[ℂ] ℂ := braFunctional (sourceJoint e N b)
  have hdef : expectation (sourceJoint e N b) (rawSquare s g h) =
      bra (rawSquare s g h (sourceJoint e N b)) := (bra_functional_apply _ _).symm
  have hlin := congrArg bra ha
  rw [hdef,hlin]
  simp (config := {congrConsts := false}) only [map_add,map_smul,smul_eq_mul,bra,bra_functional_apply]
  exact source_scalar_sum s e he N hN b g h

theorem raw_square_vacuum_expectation (s : ℂ) (g h : Mode) :
    vacuumExpectation (rawSquare s g h) = s^2*inner ℂ h h := by
  have hp := pair_grade_orthogonal 0 vacuum0 (createDegree 0 g vacuum0) (createDegree 0 h vacuum0)
  have hv := pure_joint_inner 0 0 vacuum0 vacuum0 vacuum0 vacuum0
  dsimp only [pureJoint] at hp hv
  unfold vacuumExpectation expectation
  change inner ℂ (jointEmbedding (ActualPhysicalNormalOrdering.finiteVacuum ⊗ₜ[ℂ]
    ActualPhysicalNormalOrdering.finiteVacuum)) (jointEmbedding (rawSquare s g h
      (ActualPhysicalNormalOrdering.finiteVacuum ⊗ₜ[ℂ] ActualPhysicalNormalOrdering.finiteVacuum))) = _
  rw [raw_square_action]
  simp (config := {congrConsts := false}) only [show ActualPhysicalNormalOrdering.finiteVacuum = grade 0 vacuum0 from rfl,
    annihilate_grade_zero,map_zero,TensorProduct.zero_tmul,zero_add,create_grade,
    map_add,map_smul,inner_add_right,inner_smul_right,pair_grade_orthogonal,
    pure_joint_inner,vacuum_zero_self,mul_one,mul_zero,zero_add]
  have hv' : inner ℂ (jointEmbedding (pureJoint 0 0 vacuum0 vacuum0))
      (jointEmbedding (pureJoint 0 0 vacuum0 vacuum0)) = 1 := by
    simpa (config := {congrConsts := false}) only [vacuum_zero_self,mul_one] using
      pure_joint_inner 0 0 vacuum0 vacuum0 vacuum0 vacuum0
  change s*inner ℂ (jointEmbedding (pureJoint 0 0 vacuum0 vacuum0))
      (jointEmbedding (pureJoint 1 1 (createDegree 0 g vacuum0) (createDegree 0 h vacuum0))) +
      s^2*inner ℂ h h*inner ℂ (jointEmbedding (pureJoint 0 0 vacuum0 vacuum0))
        (jointEmbedding (pureJoint 0 0 vacuum0 vacuum0)) = _
  have hp' : inner ℂ (jointEmbedding (pureJoint 0 0 vacuum0 vacuum0))
      (jointEmbedding (pureJoint 1 1 (createDegree 0 g vacuum0) (createDegree 0 h vacuum0))) = 0 :=
    pair_grade_orthogonal 0 vacuum0 (createDegree 0 g vacuum0) (createDegree 0 h vacuum0)
  exact (by
    calc
      _ = s*0+s^2*inner ℂ h h*1 := by
        exact congrArg₂ (fun a b : ℂ => s*a+s^2*inner ℂ h h*b) hp' hv'
      _ = _ := by ring)

theorem physical_square_vacuum (time : Bool) (g h : Mode) :
    vacuumExpectation (physicalSquare time g h) = (1/2:ℂ)*inner ℂ h h := by
  rw [physical_square_raw]
  unfold vacuumExpectation
  rw [expectation_smul]
  change (1/2:ℂ)*vacuumExpectation (rawSquare _ g h) = _
  rw [raw_square_vacuum_expectation]
  cases time <;> norm_num

/-- Vacuum subtraction is computed on the actual physical free vacuum and
then applied to the original normalized N/N branch. -/
theorem physical_square_source_normal (time : Bool) (e : Fin 4 → Mode)
    (he : Orthonormal ℂ e) (N : ℕ) (hN : 1 ≤ N) (b : Branch) (g h : Mode) :
    expectation (sourceJoint e N b) (normalOrdered (physicalSquare time g h)) =
      ((N:ℂ)/2)*((‖inner ℂ g (e (firstIndex b.1))‖^2:ℝ)+
        (‖inner ℂ g (e (secondIndex b.2))‖^2:ℝ)) := by
  have hs : expectation (sourceJoint e N b) LinearMap.id = 1 := by
    simpa (config := {congrConsts := false}) only [expectation,LinearMap.id_apply,source_joint_embedding] using sourceFock_self e he N b
  simp (config := {congrConsts := false}) only [normalOrdered,expectation,LinearMap.sub_apply,map_sub,inner_sub_right]
  change expectation (sourceJoint e N b) (physicalSquare time g h)-
    expectation (sourceJoint e N b) (vacuumExpectation (physicalSquare time g h) • LinearMap.id) = _
  rw [expectation_smul,hs,mul_one,physical_square_vacuum,physical_square_raw,expectation_smul,
    raw_square_source_expectation _ e he N hN b g h]
  cases time <;> norm_num <;> ring

abbrev Tagged := PiLp 2 (fun _ : Branch => ChargedFock)
def taggedPreparation (e : Fin 4 → Mode) (N : ℕ) : Tagged :=
  WithLp.toLp 2 (fun b => (1/2:ℂ) • jointEmbedding (sourceJoint e N b))
def taggedAction (e : Fin 4 → Mode) (N : ℕ) (L : End) : Tagged :=
  WithLp.toLp 2 (fun b => (1/2:ℂ) • jointEmbedding (L (sourceJoint e N b)))
def taggedExpectation (e : Fin 4 → Mode) (N : ℕ) (L : End) : ℂ :=
  inner ℂ (taggedPreparation e N) (taggedAction e N L)

theorem tagged_preparation_original (e : Fin 4 → Mode) (N : ℕ) :
    taggedPreparation e N = WithLp.toLp 2 (fun b => (1/2:ℂ) • sourceFock e N b) := by
  simp (config := {congrConsts := false}) only [taggedPreparation,source_joint_embedding]

theorem tagged_expectation_sum (e : Fin 4 → Mode) (N : ℕ) (L : End) :
    taggedExpectation e N L = (1/4:ℂ)*∑ b : Branch, expectation (sourceJoint e N b) L := by
  simp (config := {congrConsts := false}) only [taggedExpectation,taggedPreparation,taggedAction,PiLp.inner_apply,
    PiLp.toLp_apply,inner_smul_left,inner_smul_right,expectation,map_div₀,
    map_one,map_ofNat]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The four orthogonal spin tags remove cross-branch terms. Each original
mode occurs twice with squared spin amplitude1/4, hence mean occupationN/2. -/
theorem tagged_physical_square_normal (time : Bool) (e : Fin 4 → Mode)
    (he : Orthonormal ℂ e) (N : ℕ) (hN : 1 ≤ N) (g h : Mode) :
    taggedExpectation e N (normalOrdered (physicalSquare time g h)) =
      ((N:ℂ)/4)*∑ j : Fin 4, (‖inner ℂ g (e j)‖^2:ℝ) := by
  rw [tagged_expectation_sum]
  simp_rw [physical_square_source_normal time e he N hN]
  simp (config := {congrConsts := false}) only [Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_four]
  norm_num [firstIndex,secondIndex] <;> push_cast <;> ring

def stressWeight (mu : ℝ) (a : Fin 5) : ℝ := if a=4 then mu^2 else 1
def rawFullStress (mu : ℝ) (g h : Fin 5 → Mode) : End :=
  ∑ a : Fin 5, (stressWeight mu a:ℂ) • physicalSquare (decide (a=0)) (g a) (h a)

/-- Literal full natural-unit T00: time term0, three gradients1,2,3,
mass term4, all from actual conjugate-field products. Normal ordering is
the TRUE physical vacuum subtraction of this whole operator. -/
def fullStressExpectation (mu : ℝ) (e : Fin 4 → Mode) (N : ℕ) (g h : Fin 5 → Mode) : ℂ :=
  taggedExpectation e N (normalOrdered (rawFullStress mu g h))

theorem normal_ordered_sum (L : Fin 5 → End) (c : Fin 5 → ℂ) :
    normalOrdered (∑ a, c a • L a) = ∑ a, c a • normalOrdered (L a) := by
  apply LinearMap.ext
  intro v
  simp (config := {congrConsts := false}) only [normalOrdered,vacuumExpectation,expectation,LinearMap.sub_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sum,map_smul,
    inner_sum,inner_smul_right,Finset.sum_smul,smul_sub,smul_smul,Finset.sum_sub_distrib]

theorem tagged_expectation_linear_sum (e : Fin 4 → Mode) (N : ℕ)
    (L : Fin 5 → End) (c : Fin 5 → ℂ) :
    taggedExpectation e N (∑ a, c a • L a) = ∑ a, c a*taggedExpectation e N (L a) := by
  simp (config := {congrConsts := false}) only [tagged_expectation_sum,expectation,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,inner_sum,inner_smul_right]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Full-T00 occupation expectation, with every true vacuum contraction
subtracted and original N!, spin1/2 and field1/sqrt(2) normalizations retained. -/
theorem actual_full_stress_expectation (mu : ℝ) (e : Fin 4 → Mode)
    (he : Orthonormal ℂ e) (N : ℕ) (hN : 1 ≤ N) (g h : Fin 5 → Mode) :
    fullStressExpectation mu e N g h =
      Complex.ofReal ((N:ℝ)/4*∑ a : Fin 5, stressWeight mu a*∑ j : Fin 4, ‖inner ℂ (g a) (e j)‖^2) := by
  unfold fullStressExpectation rawFullStress
  rw [normal_ordered_sum,tagged_expectation_linear_sum]
  simp_rw [tagged_physical_square_normal _ e he N hN]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem stress_weight_nonneg (mu : ℝ) (a : Fin 5) : 0 ≤ stressWeight mu a := by
  unfold stressWeight
  split_ifs <;> positivity

/-- The retained full stress dominates its positive time component on this
specific no-antiparticle, fixed-particle, spin-tagged source carrier. -/
theorem actual_full_stress_time_lower (mu : ℝ) (e : Fin 4 → Mode)
    (he : Orthonormal ℂ e) (N : ℕ) (hN : 1 ≤ N) (g h : Fin 5 → Mode) :
    (N:ℝ)/4*∑ j : Fin 4, ‖inner ℂ (g 0) (e j)‖^2 ≤
      (fullStressExpectation mu e N g h).re := by
  rw [actual_full_stress_expectation mu e he N hN,Complex.ofReal_re]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs := Finset.single_le_sum
    (f := fun a : Fin 5 => stressWeight mu a*∑ j : Fin 4, ‖inner ℂ (g a) (e j)‖^2)
    (fun a (_ : a ∈ (Finset.univ : Finset (Fin 5))) =>
      mul_nonneg (stress_weight_nonneg mu a)
        (Finset.sum_nonneg (fun j _ => sq_nonneg ‖inner ℂ (g a) (e j)‖)))
    (Finset.mem_univ (0:Fin 5))
  simpa (config := {congrConsts := false}) only [stressWeight,show (0:Fin 5) ≠ 4 by decide,if_false,one_mul] using hs

/-- Applicability to the ACTUAL original momentum packets. ROOT may now set
the honest test vectors g/h to its heat-filtered physical derivative profiles. -/
theorem original_packet_full_stress_time_lower {R : ℝ} (hR : 0 < R)
    (centers : Fin 4 → ActualPhysicalSourceKernel.Space)
    (hsep : ∀ i j : Fin 4, i ≠ j → 2*R < dist (centers i) (centers j))
    (mu : ℝ) (N : ℕ) (hN : 1 ≤ N) (g h : Fin 5 → Mode) :
    (N:ℝ)/4*∑ j : Fin 4,
      ‖inner ℂ (g 0) (ActualPhysicalFourierState.physicalPacket R (centers j))‖^2 ≤
      (fullStressExpectation mu (ActualPhysicalFourierState.sourcePacketModes R centers) N g h).re := by
  exact actual_full_stress_time_lower mu _
    (ActualPhysicalFourierState.source_packet_modes_orthonormal centers hR hsep) N hN g h

end SixBirdsQGGR.Literature.ActualSharpSourceDomainReturn.Stress
end



/-! P6454 SOURCE CANDIDATE; ROOT alone compiles and qualifies.
An honest ACTUAL Haar-L2 time-field test vector and its inverse Fourier
pairing with the FIXED original preparation. No MemLp or desired profile
equality is an input. No Newton/local-source conclusion is claimed here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter FourierTransform SchwartzMap
open scoped Topology InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualSharpSourceDomainReturn.FieldProfile
open ActualHeatLocalization ActualHeatLocalization.Continuation
open FiniteTimeScalarAdapter

namespace Phys
export ActualPhysicalFourierState (physicalFourier physicalPacket toMomentum momentumCoordinates
  toMomentum_measurePreserving momentumConvention frequencyPullback frequency_pullback_ae
  twoPi toFrequency)
export ActualPhysicalSourceKernel (momentumMeasure phase omega norm_phase star_phase)
end Phys

/-- Actual massive heat derivative multiplier has L1 momentum norm. The
independent Gaussian calculation is reused through the EARNED 2pi Jacobian. -/
theorem derivative_weight_integrable {s : ℝ} (hs : 0 < s) (mu : ℝ) :
    Integrable (derivativeWeight mu s) Phys.momentumMeasure := by
  have hc : Integrable (fun xi : Space => (derivativeWeight mu s (Phys.toMomentum xi):ℂ)) volume := by
    apply (frequency_derivative_integrable hs mu).congr
    exact ae_of_all _ fun xi => by
      dsimp only
      unfold frequencyDerivative derivativeWeight
      rw [massive_square_toMomentum]
  have hr : Integrable (fun xi : Space => derivativeWeight mu s (Phys.toMomentum xi)) volume := by
    simpa (config := {congrConsts := false}) only [Complex.ofReal_re] using hc.re
  exact (Phys.toMomentum_measurePreserving.integrable_comp_emb
    Phys.momentumCoordinates.measurableEmbedding).mp hr

theorem frequency_le_square_div_mass {mu : ℝ} (hm : 0 < mu) (k : Space) :
    Phys.omega 1 mu k ≤ massiveSquare mu k/mu := by
  have hw := ActualPhysicalSourceKernel.mu_le_omega hm.le k (c:=1)
  have hn : 0 ≤ Phys.omega 1 mu k := Real.sqrt_nonneg _
  have hs := omega_sq mu k
  apply (le_div_iff₀ hm).mpr
  nlinarith

theorem time_multiplier_square_integrable {mu epsilon : ℝ} (hm : 0 < mu) (he : 0 < epsilon) :
    Integrable (fun k : Space => timeMultiplier mu epsilon k^2) Phys.momentumMeasure := by
  have hd := (derivative_weight_integrable (by positivity : 0 < 2*epsilon) mu).const_mul (1/mu)
  apply hd.mono'
  · exact ((time_multiplier_continuous mu epsilon).pow 2).aestronglyMeasurable
  · exact ae_of_all _ fun k => by
      rw [Real.norm_of_nonneg (sq_nonneg _),time_multiplier_sq]
      have hb := mul_le_mul_of_nonneg_right (frequency_le_square_div_mass hm k)
        (Real.exp_pos (-2*epsilon*massiveSquare mu k)).le
      calc
        _ ≤ massiveSquare mu k/mu*Real.exp (-2*epsilon*massiveSquare mu k) := hb
        _ = (1/mu)*derivativeWeight mu (2*epsilon) k := by
          unfold derivativeWeight
          have hx : -2*epsilon*massiveSquare mu k = -(2*epsilon)*massiveSquare mu k := by ring
          rw [hx]
          ring

def timeTestRaw (mu epsilon : ℝ) (x k : Space) : ℂ :=
  Phys.phase (-inner ℝ k x)*(timeMultiplier mu epsilon k:ℂ)

theorem time_test_raw_continuous (mu epsilon : ℝ) (x : Space) :
    Continuous (timeTestRaw mu epsilon x) := by
  unfold timeTestRaw
  exact (ActualPhysicalSourceKernel.phase_continuous.comp (by fun_prop)).mul
    (Complex.continuous_ofReal.comp (time_multiplier_continuous mu epsilon))

theorem time_test_raw_norm_sq (mu epsilon : ℝ) (x k : Space) :
    ‖timeTestRaw mu epsilon x k‖^2 = timeMultiplier mu epsilon k^2 := by
  simp (config := {congrConsts := false}) only [timeTestRaw,norm_mul,Phys.norm_phase,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (time_multiplier_nonneg mu epsilon k)]

/-- The field profile's L2 applicability is DERIVED from the Gaussian L1
law and its squared normalization, never supplied as a preparation premise. -/
def timeTestMemLp {mu epsilon : ℝ} (hm : 0 < mu) (he : 0 < epsilon) (x : Space) :
    MemLp (timeTestRaw mu epsilon x) 2 Phys.momentumMeasure := by
  apply (memLp_two_iff_integrable_sq_norm (time_test_raw_continuous mu epsilon x).aestronglyMeasurable).mpr
  simpa (config := {congrConsts := false}) only [time_test_raw_norm_sq] using time_multiplier_square_integrable hm he

def timeTestVector {mu epsilon : ℝ} (hm : 0 < mu) (he : 0 < epsilon) (x : Space) : Momentum :=
  (timeTestMemLp hm he x).toLp _

theorem time_test_vector_ae {mu epsilon : ℝ} (hm : 0 < mu) (he : 0 < epsilon) (x : Space) :
    (timeTestVector hm he x : Space → ℂ) =ᵐ[Phys.momentumMeasure] timeTestRaw mu epsilon x :=
  (timeTestMemLp hm he x).coeFn_toLp

theorem spectral_product_integrable {mu epsilon : ℝ} (hm : 0 < mu) (he : 0 < epsilon)
    (f : Momentum) : Integrable (spectralProduct he mu f : Space → ℂ) Phys.momentumMeasure := by
  have hp := L2.integrable_inner (𝕜:=ℂ) (timeTestVector hm he (0:Space)) f
  have hr : Integrable (fun k : Space => (timeMultiplier mu epsilon k:ℂ)*f k)
      Phys.momentumMeasure := by
    apply hp.congr
    filter_upwards [time_test_vector_ae hm he (0:Space)] with k hk
    rw [hk]
    simp (config := {congrConsts := false}) only [timeTestRaw,inner_zero_right,neg_zero,ActualPhysicalSourceKernel.phase,
      Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,RCLike.inner_apply',
      ← Complex.star_def,Complex.star_def,Complex.conj_ofReal]
  exact hr.congr (spectral_product_ae he mu f).symm

/-! One economical inverse L1/L2 representative theorem, following the
accepted forward proof. The only extra swap is x↦-x; no new Fourier library. -/

theorem inverse_integral_ae (f : Position) (hf : Integrable (f : Space → ℂ) volume) :
    ((𝓕⁻ f : Position) : Space → ℂ) =ᵐ[volume] 𝓕⁻ (f : Space → ℂ) := by
  have hcf : Continuous (𝓕 (f : Space → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf
  have hc : Continuous (𝓕⁻ (f : Space → ℂ)) := by
    have he : 𝓕⁻ (f : Space → ℂ) = fun x => 𝓕 (f : Space → ℂ) (-x) := by
      funext x
      exact Real.fourierInv_eq_fourier_neg _ x
    rw [he]
    exact hcf.comp continuous_neg
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕⁻ f : Position)).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let test : 𝓢(Space,ℂ) := hs'.toSchwartzMap hg'
  have hspec : (∫ x : Space, test x*(𝓕⁻ f : Position) x) =
      ∫ x : Space, (𝓕⁻ test) x*f x := by
    have ht := congrArg (fun T : 𝓢'(Space,ℂ) => T test)
      (Lp.fourierInv_toTemperedDistribution_eq f)
    simpa (config := {congrConsts := false}) only [TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply,
      smul_eq_mul] using ht.symm
  have hneg : Integrable (fun x : Space => test (-x)) volume :=
    ((LinearIsometryEquiv.neg ℝ (E:=Space)).measurePreserving.integrable_comp_emb
      (LinearIsometryEquiv.neg ℝ (E:=Space)).toMeasurableEquiv.measurableEmbedding).mpr test.integrable
  have hswap : (∫ x : Space, 𝓕⁻ (f : Space → ℂ) x*test x) =
      ∫ x : Space, f x*(𝓕⁻ test) x := by
    calc
      _ = ∫ x : Space, 𝓕 (f : Space → ℂ) x*test (-x) := by
        rw [← integral_neg_eq_self (fun x : Space => 𝓕⁻ (f : Space → ℂ) x*test x)]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          dsimp only
          rw [Real.fourierInv_eq_fourier_neg,neg_neg]
      _ = ∫ x : Space, f x*𝓕 (fun y : Space => test (-y)) x := by
        have hh := VectorFourier.integral_bilin_fourierIntegral_eq_flip
          (ContinuousLinearMap.mul ℂ ℂ) (L:=innerₗ Space)
          (μ:=(volume:Measure Space)) (ν:=(volume:Measure Space))
          Real.continuous_fourierChar continuous_inner hf hneg
        simpa [Real.fourier_eq,VectorFourier.fourierIntegral,real_inner_comm] using hh
      _ = _ := by rw [← Real.fourierInv_eq_fourier_comp_neg,SchwartzMap.fourierInv_coe]
  calc
    (∫ x : Space, g x • (𝓕⁻ f : Position) x) =
        ∫ x : Space, test x*(𝓕⁻ f : Position) x := by
      change (∫ x : Space, g x • (𝓕⁻ f : Position) x) =
        ∫ x : Space, (g x:ℂ)*(𝓕⁻ f : Position) x
      simp (config := {congrConsts := false}) only [Complex.real_smul]
    _ = ∫ x : Space, (𝓕⁻ test) x*f x := hspec
    _ = ∫ x : Space, 𝓕⁻ (f : Space → ℂ) x*test x := by
      simpa (config := {congrConsts := false}) only [mul_comm] using hswap.symm
    _ = ∫ x : Space, g x • 𝓕⁻ (f : Space → ℂ) x := by
      change (∫ x : Space, 𝓕⁻ (f : Space → ℂ) x*(g x:ℂ)) = _
      simp (config := {congrConsts := false}) only [Complex.real_smul,mul_comm]

def physicalInverseIntegral (f : Momentum) (x : Space) : ℂ :=
  ∫ k, Phys.phase (inner ℝ k x)*f k ∂Phys.momentumMeasure

/-- Earn the physical dk/(2pi)^3 inverse integral from the actual L2 inverse
and the accepted coordinate/Jacobian equivalence. -/
theorem physical_inverse_integral_ae (f : Momentum)
    (hf : Integrable (f : Space → ℂ) Phys.momentumMeasure) :
    (Phys.physicalFourier.symm f : Space → ℂ) =ᵐ[volume] physicalInverseIntegral f := by
  let freq : Position := Phys.momentumConvention.symm f
  have hfreq : (freq : Space → ℂ) =ᵐ[volume] fun xi => f (Phys.toMomentum xi) :=
    Phys.frequency_pullback_ae f
  have hfq : Integrable (freq : Space → ℂ) volume :=
    ((Phys.toMomentum_measurePreserving.integrable_comp_emb
      Phys.momentumCoordinates.measurableEmbedding).mpr hf).congr hfreq.symm
  have hi := inverse_integral_ae freq hfq
  change (Kernel.fourier.symm freq : Space → ℂ) =ᵐ[volume] physicalInverseIntegral f
  refine hi.trans (ae_of_all _ fun x => ?_)
  rw [Real.fourierInv_eq']
  calc
    _ = ∫ xi : Space, Phys.phase (inner ℝ (Phys.toMomentum xi) x)*f (Phys.toMomentum xi) := by
      apply integral_congr_ae
      filter_upwards [hfreq] with xi hxi
      rw [hxi,smul_eq_mul]
      congr 1
      unfold Phys.phase Phys.toMomentum Phys.twoPi
      rw [real_inner_smul_left] <;> push_cast <;> ring
    _ = physicalInverseIntegral f x :=
      Phys.toMomentum_measurePreserving.integral_comp Phys.momentumCoordinates.measurableEmbedding
        (fun k : Space => Phys.phase (inner ℝ k x)*f k)

theorem time_test_pairing_integral {mu epsilon : ℝ} (hm : 0 < mu) (he : 0 < epsilon)
    (u : Position) (x : Space) :
    inner ℂ (timeTestVector hm he x) (Phys.physicalFourier u) =
      physicalInverseIntegral (spectralProduct he mu (Phys.physicalFourier u)) x := by
  rw [L2.inner_def]
  unfold physicalInverseIntegral
  apply integral_congr_ae
  filter_upwards [time_test_vector_ae hm he x,
    spectral_product_ae he mu (Phys.physicalFourier u)] with k hk hp
  rw [hk,hp]
  have hphase : (starRingEnd ℂ) (Phys.phase (-inner ℝ k x)) = Phys.phase (inner ℝ k x) := by
    change star (Phys.phase (-inner ℝ k x)) = _
    rw [Phys.star_phase,neg_neg]
  have hreal : (starRingEnd ℂ) (timeMultiplier mu epsilon k:ℂ) =
      (timeMultiplier mu epsilon k:ℂ) := Complex.conj_ofReal _
  rw [RCLike.inner_apply']
  change (starRingEnd ℂ) (Phys.phase (-inner ℝ k x)*(timeMultiplier mu epsilon k:ℂ))*
      Phys.physicalFourier u k = _
  rw [map_mul,hphase,hreal]
  ring

/-- Main applicability return: the ACTUAL fixed state's timeProfile has the
actual field-test-vector pairing as a spatial a.e. representative. -/
theorem time_test_pairing_profile_ae {mu epsilon : ℝ} (hm : 0 < mu) (he : 0 < epsilon)
    (u : Position) :
    (fun x : Space => inner ℂ (timeTestVector hm he x) (Phys.physicalFourier u)) =ᵐ[volume]
      (timeProfile he mu u : Space → ℂ) := by
  have hi := physical_inverse_integral_ae (spectralProduct he mu (Phys.physicalFourier u))
    (spectral_product_integrable hm he (Phys.physicalFourier u))
  filter_upwards [hi] with x hx
  rw [time_test_pairing_integral hm he u x]
  exact hx.symm

/-- The original sharp preparation remains FIXED. No energy-domain, L1
Fourier or profile-equivalence premise is added to it. -/
theorem original_sharp_time_test_profile_ae {mu epsilon R : ℝ}
    (hm : 0 < mu) (he : 0 < epsilon) (hR : 0 < R) (X : Space) :
    (fun x : Space => inner ℂ (timeTestVector hm he x) (Phys.physicalPacket R X)) =ᵐ[volume]
      (timeProfile he mu (Source.packet R X) : Space → ℂ) :=
  time_test_pairing_profile_ae hm he (Source.packet R X)

/-! Optional honesty inputs for the other ACTUAL stress components. These
retain Eq11's inverse-sqrt-omega and coordinate-frequency factors. No gradient
Fourier identification is made a prerequisite of the main time return. -/

def lowTestRaw (mu epsilon : ℝ) (x k : Space) : ℂ :=
  Phys.phase (-inner ℝ k x)*
    ((1/Real.sqrt (Phys.omega 1 mu k)*Real.exp (-epsilon*massiveSquare mu k):ℝ):ℂ)

def gradientTestRaw (mu epsilon : ℝ) (x : Space) (i : Fin 3) (k : Space) : ℂ :=
  (-Complex.I)*(k i:ℂ)*lowTestRaw mu epsilon x k

theorem low_test_raw_ratio {mu : ℝ} (hm : 0 < mu) (epsilon : ℝ) (x k : Space) :
    lowTestRaw mu epsilon x k = ((1/Phys.omega 1 mu k:ℝ):ℂ)*timeTestRaw mu epsilon x k := by
  have hw : 0 < Phys.omega 1 mu k :=
    hm.trans_le (ActualPhysicalSourceKernel.mu_le_omega hm.le k (c:=1))
  have hs : 0 < Real.sqrt (Phys.omega 1 mu k) := Real.sqrt_pos.mpr hw
  have hsq := Real.sq_sqrt hw.le
  have heq : 1/Real.sqrt (Phys.omega 1 mu k) =
      1/Phys.omega 1 mu k*Real.sqrt (Phys.omega 1 mu k) := by
    field_simp [hw.ne',hs.ne']
    nlinarith
  unfold lowTestRaw timeTestRaw timeMultiplier
  rw [heq]
  push_cast
  ring

theorem low_test_raw_bound {mu : ℝ} (hm : 0 < mu) (epsilon : ℝ) (x k : Space) :
    ‖lowTestRaw mu epsilon x k‖ ≤ (1/mu)*‖timeTestRaw mu epsilon x k‖ := by
  have hw := ActualPhysicalSourceKernel.mu_le_omega hm.le k (c:=1)
  rw [low_test_raw_ratio hm,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (one_div_nonneg.mpr (show 0 ≤ Phys.omega 1 mu k from Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hm hw) (norm_nonneg _)

private theorem low_test_raw_continuous {mu : ℝ} (hm : 0 < mu) (epsilon : ℝ) (x : Space) :
    Continuous (lowTestRaw mu epsilon x) := by
  have ho : Continuous (Phys.omega 1 mu) := by unfold Phys.omega; fun_prop
  have hz (k : Space) : Phys.omega 1 mu k ≠ 0 :=
    (hm.trans_le (ActualPhysicalSourceKernel.mu_le_omega hm.le k (c := 1))).ne'
  have hc : Continuous (fun k : Space => ((1/Phys.omega 1 mu k:ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.div ho hz)
  have heq : lowTestRaw mu epsilon x = fun k =>
      ((1/Phys.omega 1 mu k:ℝ):ℂ)*timeTestRaw mu epsilon x k := by
    funext k
    exact low_test_raw_ratio hm epsilon x k
  rw [heq]
  exact hc.mul (time_test_raw_continuous mu epsilon x)

def lowTestMemLp {mu epsilon : ℝ} (hm : 0 < mu) (he : 0 < epsilon) (x : Space) :
    MemLp (lowTestRaw mu epsilon x) 2 Phys.momentumMeasure := by
  apply (timeTestMemLp hm he x).of_le_mul (c:=1/mu)
  · exact (low_test_raw_continuous hm epsilon x).aestronglyMeasurable
  · exact ae_of_all _ (low_test_raw_bound hm epsilon x)

def lowTestVector {mu epsilon : ℝ} (hm : 0 < mu) (he : 0 < epsilon) (x : Space) : Momentum :=
  (lowTestMemLp hm he x).toLp _

theorem low_test_vector_ae {mu epsilon : ℝ} (hm : 0 < mu) (he : 0 < epsilon) (x : Space) :
    (lowTestVector hm he x : Space → ℂ) =ᵐ[Phys.momentumMeasure] lowTestRaw mu epsilon x :=
  (lowTestMemLp hm he x).coeFn_toLp

theorem gradient_test_raw_bound {mu : ℝ} (hm : 0 < mu) (epsilon : ℝ)
    (x : Space) (i : Fin 3) (k : Space) :
    ‖gradientTestRaw mu epsilon x i k‖ ≤ ‖timeTestRaw mu epsilon x k‖ := by
  have hw : 0 < Phys.omega 1 mu k :=
    hm.trans_le (ActualPhysicalSourceKernel.mu_le_omega hm.le k (c:=1))
  have hk : |k i| ≤ Phys.omega 1 mu k :=
    (show |k i| ≤ ‖k‖ from by simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using PiLp.norm_apply_le k i).trans
      (by
        unfold Phys.omega
        apply (Real.le_sqrt (norm_nonneg k) (by positivity)).mpr
        nlinarith [sq_nonneg mu])
  have hratio : |k i| *(1/Phys.omega 1 mu k) ≤ 1 := by
    simpa (config := {congrConsts := false}) only [div_eq_mul_inv,one_mul] using (div_le_one hw).mpr hk
  unfold gradientTestRaw
  rw [low_test_raw_ratio hm]
  simp (config := {congrConsts := false}) only [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_div,abs_one,abs_of_pos hw]
  have hb := mul_le_mul_of_nonneg_right hratio (norm_nonneg (timeTestRaw mu epsilon x k))
  simpa (config := {congrConsts := false}) only [one_mul,mul_assoc] using hb

def gradientTestMemLp {mu epsilon : ℝ} (hm : 0 < mu) (he : 0 < epsilon)
    (x : Space) (i : Fin 3) : MemLp (gradientTestRaw mu epsilon x i) 2 Phys.momentumMeasure := by
  apply (timeTestMemLp hm he x).of_le_mul (c:=1)
  · have hcoord : Continuous (fun k : Space => (k i:ℂ)) := by fun_prop
    have hc : Continuous (gradientTestRaw mu epsilon x i) :=
      (continuous_const.mul hcoord).mul (low_test_raw_continuous hm epsilon x)
    exact hc.aestronglyMeasurable
  · exact ae_of_all _ fun k => by simpa (config := {congrConsts := false}) only [one_mul] using gradient_test_raw_bound hm epsilon x i k

def gradientTestVector {mu epsilon : ℝ} (hm : 0 < mu) (he : 0 < epsilon)
    (x : Space) (i : Fin 3) : Momentum := (gradientTestMemLp hm he x i).toLp _

theorem gradient_test_vector_ae {mu epsilon : ℝ} (hm : 0 < mu) (he : 0 < epsilon)
    (x : Space) (i : Fin 3) :
    (gradientTestVector hm he x i : Space → ℂ) =ᵐ[Phys.momentumMeasure]
      gradientTestRaw mu epsilon x i := (gradientTestMemLp hm he x i).coeFn_toLp

end SixBirdsQGGR.Literature.ActualSharpSourceDomainReturn.FieldProfile
end



/-! P6450: exact ORIGINAL sharp-state local form-domain return. ROOT compiles.
The sharp distribution is constructed by its ACTUAL Fourier multiplier;
distributional heat convergence, the L2 representation return, and Fourier
identification are proved, rather than supplied in a record. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000

open MeasureTheory Set Filter FourierTransform SchwartzMap
open scoped Topology InnerProductSpace RealInnerProductSpace

namespace SixBirdsQGGR.Literature.ActualSharpSourceDomainReturn.LocalForm

open FiniteTimeScalarAdapter ActualHeatLocalization

abbrev Space := ActualPhysicalSourceKernel.Space
abbrev Position := Source.Hilbert
abbrev Distribution := 𝓢'(Space,ℂ)

def frequencySquare (mu : ℝ) (xi : Space) : ℝ := kinetic xi+mu^2
def frequencyQuarter (mu : ℝ) (xi : Space) : ℝ := frequencySquare mu xi^(1/4:ℝ)
def quarterSymbol (mu : ℝ) (xi : Space) : ℂ := (frequencyQuarter mu xi:ℂ)

theorem frequency_square_nonneg (mu : ℝ) (xi : Space) : 0≤ frequencySquare mu xi := by
  unfold frequencySquare kinetic
  positivity

theorem frequency_quarter_nonneg (mu : ℝ) (xi : Space) : 0≤ frequencyQuarter mu xi :=
  Real.rpow_nonneg (frequency_square_nonneg mu xi) _

theorem quarter_symbol_continuous (mu : ℝ) : Continuous (quarterSymbol mu) := by
  unfold quarterSymbol frequencyQuarter frequencySquare kinetic
  fun_prop (disch := norm_num)

theorem frequency_quarter_bessel {mu : ℝ} (hm : 0< mu) (xi : Space) :
    frequencyQuarter mu xi = mu^(1/2:ℝ)*
      (1+‖((2*Real.pi)/mu) • xi‖^2)^(1/4:ℝ) := by
  have hL : frequencySquare mu xi = mu^2*(1+‖((2*Real.pi)/mu) • xi‖^2) := by
    unfold frequencySquare kinetic
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0<(2*Real.pi)/mu by positivity)]
    field_simp [hm.ne']
    ring
  have hp : (mu^2)^(1/4:ℝ)=mu^(1/2:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hm.le]
    norm_num
  unfold frequencyQuarter
  rw [hL,Real.mul_rpow (sq_nonneg mu) (by positivity),hp]

theorem quarter_symbol_temperate {mu : ℝ} (hm : 0< mu) :
    (quarterSymbol mu).HasTemperateGrowth := by
  have hB : (fun xi : Space => (1+‖xi‖^2)^(1/4:ℝ)).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow Space _
  have hS : (fun xi : Space => ((2*Real.pi)/mu) • xi).HasTemperateGrowth := by fun_prop
  have hR : (fun xi : Space => mu^(1/2:ℝ)*
      (1+‖((2*Real.pi)/mu) • xi‖^2)^(1/4:ℝ)).HasTemperateGrowth := by
    have hc := hB.comp hS
    fun_prop
  have hEq : quarterSymbol mu = fun xi : Space =>
      ((mu^(1/2:ℝ)*(1+‖((2*Real.pi)/mu) • xi‖^2)^(1/4:ℝ):ℝ):ℂ) := by
    funext xi
    rw [quarterSymbol,frequency_quarter_bessel hm]
  rw [hEq]
  have hc : (fun x : ℝ => (x:ℂ)).HasTemperateGrowth := by fun_prop
  exact hc.comp hR

/-- The exact sharp fractional field distribution, with the accepted ordinary
Fourier convention converted from the same physical source coefficient. -/
def sharpDistribution (mu : ℝ) (u : Position) : Distribution :=
  𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ (quarterSymbol mu)
    (Kernel.fourier u:Distribution))

theorem sharp_distribution_apply {mu : ℝ} (hm : 0< mu)
    (u : Position) (s : 𝓢(Space,ℂ)) :
    sharpDistribution mu u s =
      ∫ xi,(𝓕⁻ s) xi*quarterSymbol mu xi*Kernel.fourier u xi := by
  rw [sharpDistribution,TemperedDistribution.fourierInv_apply,
    TemperedDistribution.smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  exact ae_of_all _ fun xi => by
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply (quarter_symbol_temperate hm)]
    simp (config := {congrConsts := false}) only [smul_eq_mul]
    ring

private theorem quarter_test_integrable {mu : ℝ} (hm : 0< mu)
    (u : Position) (s : 𝓢(Space,ℂ)) :
    Integrable (fun xi => (𝓕⁻ s) xi*quarterSymbol mu xi*Kernel.fourier u xi) volume := by
  let q : 𝓢(Space,ℂ) := SchwartzMap.smulLeftCLM ℂ (quarterSymbol mu) (𝓕⁻ s)
  have hi := (q.memLp 2 volume).integrable_mul (Lp.memLp (Kernel.fourier u))
  apply hi.congr
  exact ae_of_all _ fun xi => by
    dsimp only [q,Pi.mul_apply]
    rw [SchwartzMap.smulLeftCLM_apply_apply (quarter_symbol_temperate hm)]
    simp (config := {congrConsts := false}) only [smul_eq_mul]
    ring

theorem time_profile_frequency_ae {epsilon : ℝ} (he : 0< epsilon)
    (mu : ℝ) (u : Position) :
    (Kernel.fourier (timeProfile he mu u):Space → ℂ) =ᵐ[volume]
      fun xi => quarterSymbol mu xi*(Real.exp (-epsilon*frequencySquare mu xi):ℂ)*
        Kernel.fourier u xi := by
  have h1 := ActualPhysicalFourierState.toMomentum_measurePreserving.quasiMeasurePreserving.ae
    (time_profile_fourier he mu u)
  have h2 := ActualPhysicalFourierState.toMomentum_measurePreserving.quasiMeasurePreserving.ae
    (ActualPhysicalFourierState.physical_fourier_pullback_ae (timeProfile he mu u))
  have h3 := ActualPhysicalFourierState.toMomentum_measurePreserving.quasiMeasurePreserving.ae
    (ActualPhysicalFourierState.physical_fourier_pullback_ae u)
  filter_upwards [h1,h2,h3] with xi hxi hpi hui
  simp (config := {congrConsts := false}) only [ActualPhysicalFourierState.frequency_momentum] at hpi hui
  have hcoeff : (timeMultiplier mu epsilon (ActualPhysicalFourierState.toMomentum xi):ℂ)*
      ActualPhysicalFourierState.physicalFourier u (ActualPhysicalFourierState.toMomentum xi) =
      quarterSymbol mu xi*(Real.exp (-epsilon*frequencySquare mu xi):ℂ)*Kernel.fourier u xi := by
    rw [hui,time_multiplier_eq_rpow,massive_square_toMomentum]
    unfold quarterSymbol frequencyQuarter frequencySquare
    push_cast
    ring
  exact hpi.symm.trans (hxi.trans hcoeff)

theorem time_profile_distribution_apply {epsilon : ℝ} (he : 0< epsilon)
    (mu : ℝ) (u : Position) (s : 𝓢(Space,ℂ)) :
    (timeProfile he mu u:Distribution) s =
      ∫ xi,(Real.exp (-epsilon*frequencySquare mu xi):ℂ)*
        ((𝓕⁻ s) xi*quarterSymbol mu xi*Kernel.fourier u xi) := by
  have heq : (timeProfile he mu u:Distribution) =
      𝓕⁻ (Kernel.fourier (timeProfile he mu u):Distribution) := by
    change (timeProfile he mu u:Distribution) = 𝓕⁻ ((𝓕 (timeProfile he mu u):Position):Distribution)
    rw [← Lp.fourier_toTemperedDistribution_eq]
    exact (fourierInv_fourier_eq _).symm
  rw [heq,TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [time_profile_frequency_ae he mu u] with xi hxi
  rw [hxi]
  simp (config := {congrConsts := false}) only [smul_eq_mul]
  ring

private theorem scalar_dominated_convergence (F : ℕ → Space → ℂ) (f : Space → ℂ)
    (bound : Space → ℝ) (hF : ∀ n, AEStronglyMeasurable (F n) volume)
    (hi : Integrable bound volume) (hbound : ∀ n, ∀ᵐ x ∂volume, ‖F n x‖ ≤ bound x)
    (hpoint : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (∫ x, f x)) :=
  tendsto_integral_of_dominated_convergence (μ := (volume : Measure Space)) bound hF hi hbound hpoint

private theorem scalar_heat_test_tendsto (mu : ℝ) (z : Space → ℂ) (hz : Integrable z volume) :
    Tendsto (fun n : ℕ => ∫ xi : Space,
      (Real.exp (-ActualSharpEnergyReturn.sampleHeatTime n*frequencySquare mu xi):ℂ)*z xi)
      atTop (𝓝 (∫ xi : Space, z xi)) := by
  let F : ℕ → Space → ℂ := fun n xi =>
    (Real.exp (-ActualSharpEnergyReturn.sampleHeatTime n*frequencySquare mu xi):ℂ)*z xi
  have hb (n : ℕ) : ∀ᵐ xi ∂volume, ‖F n xi‖ ≤ ‖z xi‖ := by
    exact ae_of_all _ fun xi => by
      have he : Real.exp (-ActualSharpEnergyReturn.sampleHeatTime n*frequencySquare mu xi) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (ActualSharpEnergyReturn.sample_heat_time_pos n).le)
          (frequency_square_nonneg mu xi)
      change ‖(Real.exp (-ActualSharpEnergyReturn.sampleHeatTime n*frequencySquare mu xi):ℂ)*z xi‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq (one_mul _)
  have hp : ∀ᵐ xi ∂volume, Tendsto (fun n => F n xi) atTop (𝓝 (z xi)) := by
    exact ae_of_all _ fun xi => by
      have h0 : Tendsto (fun n => -ActualSharpEnergyReturn.sampleHeatTime n*frequencySquare mu xi)
          atTop (𝓝 (0:ℝ)) := by
        simpa (config := {congrConsts := false}) only [neg_zero,zero_mul] using
          ActualSharpEnergyReturn.sample_heat_time_tendsto.neg.mul_const (frequencySquare mu xi)
      have h1 : Tendsto (fun n => Real.exp (-ActualSharpEnergyReturn.sampleHeatTime n*frequencySquare mu xi))
          atTop (𝓝 (1:ℝ)) := by
        simpa (config := {congrConsts := false}) only [Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
      have hh := ((Complex.continuous_ofReal.tendsto 1).comp h1).mul_const (z xi)
      simpa (config := {congrConsts := false}) only [F,Complex.ofReal_one,one_mul] using hh
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have hc : Continuous (fun xi : Space =>
        (Real.exp (-ActualSharpEnergyReturn.sampleHeatTime n*frequencySquare mu xi):ℂ)) := by
      unfold frequencySquare kinetic
      fun_prop
    exact hc.aestronglyMeasurable.mul hz.aestronglyMeasurable
  exact scalar_dominated_convergence F z (fun xi => ‖z xi‖) hm hz.norm hb hp

/-- Actual Fourier/distribution identification of the limiting sharp field.
This theorem uses scalar dominated convergence of Schwartz tests, not divergent
energies of approximating vectors. -/
theorem actual_heat_test_tendsto {mu : ℝ} (hm : 0< mu) (u : Position)
    (s : 𝓢(Space,ℂ)) :
    Tendsto (fun n : ℕ =>
      (timeProfile (ActualSharpEnergyReturn.sample_heat_time_pos n) mu u:Distribution) s)
      atTop (𝓝 (sharpDistribution mu u s)) := by
  let z : Space → ℂ := fun xi => (𝓕⁻ s) xi*quarterSymbol mu xi*Kernel.fourier u xi
  have h := scalar_heat_test_tendsto mu z (quarter_test_integrable hm u s)
  have hseq : (fun n : ℕ =>
      (timeProfile (ActualSharpEnergyReturn.sample_heat_time_pos n) mu u:Distribution) s) =
      (fun n : ℕ => ∫ xi : Space,
        (Real.exp (-ActualSharpEnergyReturn.sampleHeatTime n*frequencySquare mu xi):ℂ)*z xi) := by
    funext n
    exact time_profile_distribution_apply (ActualSharpEnergyReturn.sample_heat_time_pos n) mu u s
  have htarget : sharpDistribution mu u s = ∫ xi : Space, z xi := sharp_distribution_apply hm u s
  rw [hseq,htarget]
  exact h

private theorem frequency_quarter_square_physical (mu : ℝ) (k : Space) :
    frequencyQuarter mu (ActualPhysicalFourierState.toFrequency k)^2 =
      ActualPhysicalSourceKernel.omega 1 mu k := by
  have hL : frequencySquare mu (ActualPhysicalFourierState.toFrequency k)=massiveSquare mu k := by
    simpa (config := {congrConsts := false}) only [frequencySquare,ActualPhysicalFourierState.momentum_frequency] using
      (massive_square_toMomentum mu (ActualPhysicalFourierState.toFrequency k)).symm
  have h := time_multiplier_sq mu 0 k
  rw [time_multiplier_eq_rpow] at h
  simpa (config := {congrConsts := false}) only [zero_mul,mul_zero,neg_zero,Real.exp_zero,mul_one,frequencyQuarter,hL] using h

private theorem quarter_times_locally_integrable (mu : ℝ) (u : Position) :
    LocallyIntegrable (fun xi => quarterSymbol mu xi*Kernel.fourier u xi) volume := by
  apply locallyIntegrableOn_univ.mp
  exact (locallyIntegrableOn_univ.mpr
    ((Lp.memLp (Kernel.fourier u)).locallyIntegrable (by norm_num))).continuousOn_mul
      (quarter_symbol_continuous mu).continuousOn isOpen_univ.isLocallyClosed

theorem actual_sharp_distribution_not_global_L2 {mu R : ℝ}
    (hm : 0< mu) (hR : 0< R) (X : Space) :
    ¬ ∃ w : Position,sharpDistribution mu (Source.packet R X)=(w:Distribution) := by
  rintro ⟨w,hw⟩
  let u : Position := Source.packet R X
  have hF : (Kernel.fourier w:Distribution) =
      TemperedDistribution.smulLeftCLM ℂ (quarterSymbol mu) (Kernel.fourier u:Distribution) := by
    change ((𝓕 w:Position):Distribution) = _
    rw [← Lp.fourier_toTemperedDistribution_eq,← hw]
    exact fourier_fourierInv_eq _
  have hae : (Kernel.fourier w:Space → ℂ) =ᵐ[volume]
      fun xi => quarterSymbol mu xi*Kernel.fourier u xi := by
    apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp (Kernel.fourier w)).locallyIntegrable (by norm_num))
      (quarter_times_locally_integrable mu u)
    intro g hg hc
    let s : 𝓢(Space,ℂ) := (hc.comp_left rfl).toSchwartzMap
      (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
    have he := congrArg (fun D : Distribution => D s) hF
    simp (config := {congrConsts := false}) only [Lp.toTemperedDistribution_apply,
      TemperedDistribution.smulLeftCLM_apply_apply,
      SchwartzMap.smulLeftCLM_apply_apply (quarter_symbol_temperate hm),smul_eq_mul] at he
    have hsval (x : Space) : s x=(g x:ℂ) := rfl
    simpa (config := {congrConsts := false}) only [hsval,Complex.real_smul,
      mul_assoc,mul_comm,mul_left_comm] using he
  have haep := ActualPhysicalFourierState.toFrequency_measurePreserving.quasiMeasurePreserving.ae hae
  have henergy : (fun k => ActualPhysicalSourceKernel.omega 1 mu k*
      ‖ActualPhysicalFourierState.physicalPacket R X k‖^2) =ᵐ[ActualPhysicalSourceKernel.momentumMeasure]
      fun k => ‖ActualPhysicalFourierState.physicalFourier w k‖^2 := by
    filter_upwards [haep,ActualPhysicalFourierState.physical_fourier_pullback_ae w,
      ActualPhysicalFourierState.physical_fourier_pullback_ae u] with k hk hkw hku
    change ActualPhysicalSourceKernel.omega 1 mu k*
      ‖ActualPhysicalFourierState.physicalFourier u k‖^2 = _
    rw [hkw,hku,hk,norm_mul,mul_pow,quarterSymbol,Complex.norm_real,
      Real.norm_of_nonneg (frequency_quarter_nonneg mu _),frequency_quarter_square_physical]
  apply ActualSharpEnergyReturn.actual_sharp_energy_not_integrable hR mu X
  exact ((memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (ActualPhysicalFourierState.physicalFourier w))).mp
      (Lp.memLp _)).congr henergy.symm

private def conjugatePosition (v : Position) : Position :=
  (Lp.memLp v).star.toLp (fun x => star (v x))

private theorem conjugate_position_ae (v : Position) :
    conjugatePosition v =ᵐ[volume] fun x => star (v x) := (Lp.memLp v).star.coeFn_toLp

private theorem conjugate_position_norm (v : Position) : ‖conjugatePosition v‖=‖v‖ := by
  rw [conjugatePosition,Lp.norm_toLp,Lp.norm_def]
  congr 1
  exact eLpNorm_congr_norm_ae (ae_of_all _ fun x => norm_star (v x))

private theorem distribution_pair_inner (v : Position) (s : 𝓢(Space,ℂ)) :
    (v:Distribution) s = inner ℂ (conjugatePosition (s.toLp 2 volume)) v := by
  rw [Lp.toTemperedDistribution_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [conjugate_position_ae (s.toLp 2 volume),s.coeFn_toLp 2 volume] with x hc hs
  simp (config := {congrConsts := false}) only [hc,hs,RCLike.inner_apply',starRingEnd_apply,star_star,smul_eq_mul]

private theorem distribution_pair_norm (v : Position) (s : 𝓢(Space,ℂ)) :
    ‖(v:Distribution) s‖ ≤ ‖s.toLp 2 volume‖*‖v‖ := by
  rw [distribution_pair_inner]
  simpa (config := {congrConsts := false}) only [conjugate_position_norm] using norm_inner_le_norm (conjugatePosition (s.toLp 2 volume)) v

/-- The bounded-distribution representation law used immediately below.
The bound is with the ACTUAL L2 test norm. It is not a local/Fourier bridge. -/
private theorem bounded_distribution_has_L2_representative (D : Distribution) (C : ℝ)
    (hD : ∀ s : 𝓢(Space,ℂ),‖D s‖≤ C*‖s.toLp 2 volume‖) :
    ∃ v : Position,D=(v:Distribution) := by
  let e : 𝓢(Space,ℂ) →ₗ[ℂ] Position :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap
  let d : 𝓢(Space,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := D
      map_add' := fun s t => map_add D s t
      map_smul' := fun c s => map_smul D c s }
  let l : Position →L[ℂ] ℂ := d.extendOfNorm e
  have hd : DenseRange e := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hle : ∃ C,∀ s : 𝓢(Space,ℂ),‖d s‖≤ C*‖e s‖ := ⟨C,hD⟩
  let z : Position := (InnerProductSpace.toDual ℂ Position).symm l
  refine ⟨conjugatePosition z,?_⟩
  ext s
  calc
    D s = l (s.toLp 2 volume) := (LinearMap.extendOfNorm_eq hd hle s).symm
    _ = inner ℂ z (s.toLp 2 volume) := (InnerProductSpace.toDual_symm_apply).symm
    _ = (conjugatePosition z:Distribution) s := by
      rw [L2.inner_def,Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [s.coeFn_toLp 2 volume,conjugate_position_ae z] with x hs hz
      simp (config := {congrConsts := false}) only [hs,hz,RCLike.inner_apply',starRingEnd_apply,smul_eq_mul]
      ring

def localizationBump {R delta : ℝ} (hR : 0< R) (hd : 0< delta) (X : Space) : ContDiffBump X where
  rIn := R+delta/2
  rOut := R+3*delta/4
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

def innerCut {R delta : ℝ} (hR : 0< R) (hd : 0< delta) (X x : Space) : ℂ :=
  (localizationBump hR hd X x:ℂ)

def outerCut {R delta : ℝ} (hR : 0< R) (hd : 0< delta) (X x : Space) : ℂ :=
  1-innerCut hR hd X x

private theorem inner_cut_temperate {R delta : ℝ} (hR : 0< R) (hd : 0< delta) (X : Space) :
    (innerCut hR hd X).HasTemperateGrowth := by
  have hb := (localizationBump hR hd X).hasCompactSupport.hasTemperateGrowth
    (localizationBump hR hd X).contDiff
  have hc : (fun x : ℝ => (x:ℂ)).HasTemperateGrowth := by fun_prop
  exact hc.comp hb

private theorem outer_cut_temperate {R delta : ℝ} (hR : 0< R) (hd : 0< delta) (X : Space) :
    (outerCut hR hd X).HasTemperateGrowth := by
  have hi := inner_cut_temperate hR hd X
  unfold outerCut
  fun_prop

private theorem inner_cut_norm_le {R delta : ℝ} (hR : 0< R) (hd : 0< delta) (X x : Space) :
    ‖innerCut hR hd X x‖≤1 := by
  rw [innerCut,Complex.norm_real,Real.norm_of_nonneg (localizationBump hR hd X).nonneg]
  exact (localizationBump hR hd X).le_one

private theorem outer_cut_norm_le {R delta : ℝ} (hR : 0< R) (hd : 0< delta) (X x : Space) :
    ‖outerCut hR hd X x‖≤1 := by
  have heq : outerCut hR hd X x = ((1-localizationBump hR hd X x:ℝ):ℂ) := by
    unfold outerCut innerCut
    push_cast
    rfl
  rw [heq,Complex.norm_real,Real.norm_of_nonneg (by
    exact sub_nonneg.mpr (localizationBump hR hd X).le_one)]
  have h := (localizationBump hR hd X).nonneg (x:=x)
  linarith

private theorem outer_cut_zero_inside {R delta : ℝ} (hR : 0< R) (hd : 0< delta)
    (X x : Space) (hx : ¬ R+delta/2< dist x X) : outerCut hR hd X x=0 := by
  have hb : localizationBump hR hd X x=1 :=
    (localizationBump hR hd X).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall]
      exact le_of_not_gt hx)
  simp (config := {congrConsts := false}) only [outerCut,innerCut,hb,Complex.ofReal_one,sub_self]

private theorem inner_cut_tsupport {R delta : ℝ} (hR : 0< R) (hd : 0< delta) (X : Space) :
    tsupport (innerCut hR hd X) ⊆ Metric.closedBall X (R+3*delta/4) := by
  have hs : Function.support (innerCut hR hd X) ⊆ Function.support (localizationBump hR hd X) := by
    intro x hx
    simpa (config := {congrConsts := false}) only [innerCut,Function.mem_support,ne_eq,Complex.ofReal_eq_zero] using hx
  calc
    _ ⊆ tsupport (localizationBump hR hd X) := closure_mono hs
    _ = _ := (localizationBump hR hd X).tsupport_eq

private theorem cutoff_test_norm {R delta : ℝ} (hR : 0< R) (hd : 0< delta)
    (X : Space) (s : 𝓢(Space,ℂ)) :
    ‖(SchwartzMap.smulLeftCLM ℂ (outerCut hR hd X) s).toLp 2 volume‖ ≤
      ‖s.toLp 2 volume‖ := by
  let q : 𝓢(Space,ℂ) := SchwartzMap.smulLeftCLM ℂ (outerCut hR hd X) s
  have h : ‖q.toLp 2 volume‖≤1*‖s.toLp 2 volume‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [q.coeFn_toLp 2 volume,s.coeFn_toLp 2 volume] with x hq hs
    rw [hq,hs]
    simp (config := {congrConsts := false}) only [q,SchwartzMap.smulLeftCLM_apply_apply (outer_cut_temperate hR hd X),smul_eq_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (outer_cut_norm_le hR hd X x) (norm_nonneg _)
  simpa (config := {congrConsts := false}) only [one_mul] using h

private theorem cutoff_profile_pair {mu epsilon R delta : ℝ}
    (he : 0< epsilon) (hR : 0< R) (hd : 0< delta) (X : Space) (s : 𝓢(Space,ℂ)) :
    (timeProfile he mu (Source.packet R X):Distribution)
      (SchwartzMap.smulLeftCLM ℂ (outerCut hR hd X) s) =
    (Continuation.mask (Continuation.exteriorSet R (delta/2) X)
      (Continuation.exterior_set_measurable R (delta/2) X)
      (timeProfile he mu (Source.packet R X)):Distribution)
      (SchwartzMap.smulLeftCLM ℂ (outerCut hR hd X) s) := by
  rw [Lp.toTemperedDistribution_apply,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [Continuation.mask_ae (Continuation.exteriorSet R (delta/2) X)
    (Continuation.exterior_set_measurable R (delta/2) X)
      (timeProfile he mu (Source.packet R X))] with x hx
  rw [hx,SchwartzMap.smulLeftCLM_apply_apply (outer_cut_temperate hR hd X)]
  by_cases ho : R+delta/2< dist x X
  · rw [Set.indicator_of_mem (show x ∈ Continuation.exteriorSet R (delta/2) X from ho)]
  · rw [Set.indicator_of_notMem (show x ∉ Continuation.exteriorSet R (delta/2) X from ho),outer_cut_zero_inside hR hd X x ho]
    have hleft :
        ((0:ℂ) • s x) • (timeProfile he mu (Source.packet R X) x) = (0:ℂ) :=
      (congrArg (fun a : ℂ => a • (timeProfile he mu (Source.packet R X) x))
        (zero_smul ℂ (s x))).trans (zero_smul ℂ _)
    exact hleft.trans (smul_zero ((0:ℂ) • s x)).symm

theorem exact_exterior_cutoff_L2_bound {mu R delta : ℝ}
    (hm : 0< mu) (hR : 0< R) (hd : 0< delta) (X : Space) (s : 𝓢(Space,ℂ)) :
    ‖TemperedDistribution.smulLeftCLM ℂ (outerCut hR hd X)
        (sharpDistribution mu (Source.packet R X)) s‖ ≤
      Continuation.exteriorConstant mu (delta/2)*‖s.toLp 2 volume‖ := by
  let q : 𝓢(Space,ℂ) := SchwartzMap.smulLeftCLM ℂ (outerCut hR hd X) s
  have hlim := (actual_heat_test_tendsto hm (Source.packet R X) q).norm
  have hN (n : ℕ) :
      ‖(timeProfile (ActualSharpEnergyReturn.sample_heat_time_pos n) mu
        (Source.packet R X):Distribution) q‖ ≤
        Continuation.exteriorConstant mu (delta/2)*‖s.toLp 2 volume‖ := by
    rw [cutoff_profile_pair (ActualSharpEnergyReturn.sample_heat_time_pos n) hR hd X s]
    have hp := distribution_pair_norm
      (Continuation.mask (Continuation.exteriorSet R (delta/2) X)
        (Continuation.exterior_set_measurable R (delta/2) X)
        (timeProfile (ActualSharpEnergyReturn.sample_heat_time_pos n) mu (Source.packet R X))) q
    have hn := Continuation.actual_sharp_exterior_norm hm
      (ActualSharpEnergyReturn.sample_heat_time_pos n) (show 0< delta/2 by positivity) hR X
    calc
      _ ≤ ‖q.toLp 2 volume‖*‖Continuation.mask _ _ _‖ := hp
      _ ≤ ‖s.toLp 2 volume‖*Continuation.exteriorConstant mu (delta/2) :=
        mul_le_mul (cutoff_test_norm hR hd X s) hn (norm_nonneg _)
          (norm_nonneg _)
      _ = _ := mul_comm _ _
  change ‖sharpDistribution mu (Source.packet R X) q‖≤_
  exact le_of_tendsto hlim (Eventually.of_forall hN)

theorem exact_exterior_cutoff_has_L2_representative {mu R delta : ℝ}
    (hm : 0< mu) (hR : 0< R) (hd : 0< delta) (X : Space) :
    ∃ v : Position,TemperedDistribution.smulLeftCLM ℂ (outerCut hR hd X)
      (sharpDistribution mu (Source.packet R X))=(v:Distribution) :=
  bounded_distribution_has_L2_representative _ (Continuation.exteriorConstant mu (delta/2))
    (exact_exterior_cutoff_L2_bound hm hR hd X)

/-- Ordinary local L2 representation of the restriction of a distribution.
The representative is an actual function in L2 on U, tested against smooth
compactly supported Schwartz functions whose support lies in U. This is not
a record assuming any Fourier or localization bridge. -/
def HasLocalL2Representative (D : Distribution) (U : Set Space) : Prop :=
  ∃ f : Space → ℂ,MemLp f 2 ((volume:Measure Space).restrict U) ∧
    ∀ s : 𝓢(Space,ℂ),HasCompactSupport (s:Space → ℂ) → tsupport s⊆U →
      D s=∫ x in U,s x*f x

private def innerProductMemLp {R delta : ℝ} (hR : 0< R) (hd : 0< delta)
    (X : Space) (v : Position) :
    MemLp (fun x => innerCut hR hd X x*v x) 2 (volume:Measure Space) := by
  refine (Lp.memLp v).of_le_mul (c:=1)
    (((inner_cut_temperate hR hd X).1.continuous.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable v)) ?_
  exact ae_of_all _ fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (inner_cut_norm_le hR hd X x) (norm_nonneg _)

private def innerProductVector {R delta : ℝ} (hR : 0< R) (hd : 0< delta)
    (X : Space) (v : Position) : Position := (innerProductMemLp hR hd X v).toLp _

private theorem inner_product_distribution {R delta : ℝ} (hR : 0< R) (hd : 0< delta)
    (X : Space) (v : Position) :
    TemperedDistribution.smulLeftCLM ℂ (innerCut hR hd X) (v:Distribution) =
      (innerProductVector hR hd X v:Distribution) := by
  ext s
  rw [TemperedDistribution.smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(innerProductMemLp hR hd X v).coeFn_toLp] with x hx
  delta innerProductVector
  rw [hx,SchwartzMap.smulLeftCLM_apply_apply (inner_cut_temperate hR hd X)]
  simp (config := {congrConsts := false}) only [smul_eq_mul]
  ring

private theorem inner_test_support {R delta : ℝ} (hR : 0< R) (hd : 0< delta)
    (X : Space) (s : 𝓢(Space,ℂ)) :
    HasCompactSupport (SchwartzMap.smulLeftCLM ℂ (innerCut hR hd X) s:Space → ℂ) ∧
      tsupport (SchwartzMap.smulLeftCLM ℂ (innerCut hR hd X) s) ⊆ Metric.ball X (R+delta) := by
  have ht : tsupport (SchwartzMap.smulLeftCLM ℂ (innerCut hR hd X) s) ⊆
      Metric.closedBall X (R+3*delta/4) :=
    (SchwartzMap.tsupport_smulLeftCLM_subset _ _).trans
      (inter_subset_right.trans (inner_cut_tsupport hR hd X))
  refine ⟨(isCompact_closedBall X (R+3*delta/4)).of_isClosed_subset (isClosed_tsupport _) ht,?_⟩
  intro x hx
  have hdist := ht hx
  rw [Metric.mem_closedBall] at hdist
  rw [Metric.mem_ball]
  linarith

private theorem local_representative_inner_cutoff {R delta : ℝ}
    (hR : 0< R) (hd : 0< delta) (X : Space) (D : Distribution)
    (hlocal : HasLocalL2Representative D (Metric.ball X (R+delta))) :
    ∃ v : Position,TemperedDistribution.smulLeftCLM ℂ (innerCut hR hd X) D=(v:Distribution) := by
  obtain ⟨f,hf,hrep⟩ := hlocal
  let U : Set Space := Metric.ball X (R+delta)
  have hU : MeasurableSet U := measurableSet_ball
  have hfi : MemLp (U.indicator f) 2 (volume:Measure Space) :=
    (memLp_indicator_iff_restrict hU).mpr hf
  let v : Position := hfi.toLp (U.indicator f)
  have hve : v =ᵐ[volume] U.indicator f := hfi.coeFn_toLp
  refine ⟨innerProductVector hR hd X v,?_⟩
  rw [← inner_product_distribution hR hd X v]
  ext s
  let q : 𝓢(Space,ℂ) := SchwartzMap.smulLeftCLM ℂ (innerCut hR hd X) s
  have hq := inner_test_support hR hd X s
  change D q=(v:Distribution) q
  rw [hrep q hq.1 hq.2,Lp.toTemperedDistribution_apply]
  calc
    _ = ∫ x,U.indicator (fun x => q x*f x) x := (integral_indicator hU).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hve] with x hx
      rw [hx]
      by_cases h : x∈U
      · simp (config := {congrConsts := false}) only [Set.indicator_of_mem h,smul_eq_mul]
      · simp (config := {congrConsts := false}) only [Set.indicator_of_notMem h,smul_zero]

private theorem cutoff_distribution_sum {R delta : ℝ} (hR : 0< R) (hd : 0< delta)
    (X : Space) (D : Distribution) :
    TemperedDistribution.smulLeftCLM ℂ (innerCut hR hd X) D+
      TemperedDistribution.smulLeftCLM ℂ (outerCut hR hd X) D = D := by
  have hsum : innerCut hR hd X+outerCut hR hd X=(fun _ : Space => (1:ℂ)) := by
    funext x
    simp (config := {congrConsts := false}) only [Pi.add_apply,outerCut]
    ring
  rw [← ContinuousLinearMap.add_apply,
    ← TemperedDistribution.smulLeftCLM_add (inner_cut_temperate hR hd X)
      (outer_cut_temperate hR hd X),hsum,TemperedDistribution.smulLeftCLM_const,one_smul]

/-- ORIGINAL-STATE ENDPOINT. The exact sharp A^(1/4) field distribution has no
L2 representative on ANY fixed strictly larger ball. The conclusion is not
inferred solely from divergence along an L2 approximating state sequence. -/
theorem actual_sharp_no_local_L2 {mu R delta : ℝ}
    (hm : 0< mu) (hR : 0< R) (hd : 0< delta) (X : Space) :
    ¬ HasLocalL2Representative (sharpDistribution mu (Source.packet R X))
      (Metric.ball X (R+delta)) := by
  intro hlocal
  let D : Distribution := sharpDistribution mu (Source.packet R X)
  obtain ⟨vI,hI⟩ := local_representative_inner_cutoff hR hd X D hlocal
  obtain ⟨vO,hO⟩ := exact_exterior_cutoff_has_L2_representative hm hR hd X
  apply actual_sharp_distribution_not_global_L2 hm hR X
  refine ⟨vI+vO,?_⟩
  calc
    D = TemperedDistribution.smulLeftCLM ℂ (innerCut hR hd X) D+
        TemperedDistribution.smulLeftCLM ℂ (outerCut hR hd X) D :=
      (cutoff_distribution_sum hR hd X D).symm
    _ = (vI:Distribution)+(vO:Distribution) := by rw [hI,hO]
    _ = ((vI+vO:Position):Distribution) :=
      ((Lp.toTemperedDistributionCLM ℂ volume 2).map_add vI vO).symm

theorem actual_sharp_no_local_function {mu R delta : ℝ}
    (hm : 0< mu) (hR : 0< R) (hd : 0< delta) (X : Space)
    (f : Space → ℂ) (hf : MemLp f 2 ((volume:Measure Space).restrict
      (Metric.ball X (R+delta)))) :
    ¬ (∀ s : 𝓢(Space,ℂ),HasCompactSupport (s:Space → ℂ) →
      tsupport s⊆Metric.ball X (R+delta) →
      sharpDistribution mu (Source.packet R X) s=
        ∫ x in Metric.ball X (R+delta),s x*f x) := by
  intro hrep
  exact actual_sharp_no_local_L2 hm hR hd X ⟨f,hf,hrep⟩

end SixBirdsQGGR.Literature.ActualSharpSourceDomainReturn.LocalForm

end


/-! Final consumer fragment for the SAME joined source owner. This fragment
is appended after HeatNewton, Stress, FieldProfile and LocalForm. No separate
helper object is required. ROOT alone compiles and integrates it. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal SchwartzMap

namespace SixBirdsQGGR.Literature.ActualSharpSourceDomainReturn

open ActualHeatLocalization
open FiniteTimeScalarAdapter

/-- The five actual field profiles retain the time, three gradient and mass
factors. None of the positive terms is replaced by an invented zero field. -/
def stressProfiles {mu epsilon : ℝ} (hm : 0 < mu) (he : 0 < epsilon)
    (x : Space) (a : Fin 5) : Momentum :=
  if ha : a=0 then FieldProfile.timeTestVector hm he x else
  if hb : a=4 then FieldProfile.lowTestVector hm he x else
    FieldProfile.gradientTestVector hm he x ⟨a.val-1,by
      have hv := a.isLt
      have h0 : a.val ≠ 0 := by intro h; exact ha (Fin.ext h)
      have h4 : a.val ≠ 4 := by intro h; exact hb (Fin.ext h)
      omega⟩

def actualHeatDensity {mu epsilon : ℝ} (hm : 0 < mu) (he : 0 < epsilon)
    (R : ℝ) (centers : Fin 4 → Space) (N : ℕ) (x : Space) : ℝ :=
  (Stress.fullStressExpectation mu
    (ActualPhysicalFourierState.sourcePacketModes R centers) N
    (stressProfiles hm he x) (stressProfiles hm he x)).re

def actualHeatNewton {mu : ℝ} (hm : 0 < mu) (R : ℝ)
    (centers : Fin 4 → Space) (N : ℕ) (q : Space) (epsilon : ℝ) : ℝ≥0∞ :=
  if he : 0 < epsilon then
    ∫⁻ x, (ENNReal.ofReal (dist q x))⁻¹ *
      ENNReal.ofReal (actualHeatDensity hm he R centers N x)
  else 0

private theorem occupation_coefficient_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < (N:ℝ)/4 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  positivity

/-- This lower bound is derived from the actual field operators and their
true vacuum subtraction, then identified with the actual spatial profile. -/
theorem actual_heat_density_time_floor {mu epsilon R : ℝ}
    (hm : 0 < mu) (he : 0 < epsilon) (hR : 0 < R)
    (centers : Fin 4 → Space)
    (hsep : ∀ i j : Fin 4, i ≠ j → 2*R < dist (centers i) (centers j))
    (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ x ∂volume,
      (N:ℝ)/4 * ‖timeProfile he mu (Source.packet R (centers 0)) x‖^2 ≤
        actualHeatDensity hm he R centers N x := by
  have hp := FieldProfile.original_sharp_time_test_profile_ae hm he hR (centers 0)
  filter_upwards [hp] with x hx
  have h := Stress.original_packet_full_stress_time_lower hR centers hsep mu N hN
    (stressProfiles hm he x) (stressProfiles hm he x)
  have hs : ‖inner ℂ (FieldProfile.timeTestVector hm he x)
      (ActualPhysicalFourierState.physicalPacket R (centers 0))‖^2 ≤
      ∑ j : Fin 4, ‖inner ℂ (FieldProfile.timeTestVector hm he x)
        (ActualPhysicalFourierState.physicalPacket R (centers j))‖^2 :=
    Finset.single_le_sum
      (f := fun j : Fin 4 => ‖inner ℂ (FieldProfile.timeTestVector hm he x)
        (ActualPhysicalFourierState.physicalPacket R (centers j))‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ (0:Fin 4))
  have htime : stressProfiles hm he x 0=FieldProfile.timeTestVector hm he x := by
    simp (config := {congrConsts := false}) [stressProfiles]
  rw [htime] at h
  have hc := mul_le_mul_of_nonneg_left hs (occupation_coefficient_pos hN).le
  rw [hx] at hc
  exact hc.trans h

/-- The actual regulated full-T00 Newton source on the fixed ORIGINAL state
diverges over the full positive heat-time filter at every observation point.
This still does not infer exact-state failure merely from path divergence. -/
theorem actual_full_stress_heat_newton_tendsto {mu R : ℝ}
    (hm : 0 < mu) (hR : 0 < R) (centers : Fin 4 → Space)
    (hsep : ∀ i j : Fin 4, i ≠ j → 2*R < dist (centers i) (centers j))
    (N : ℕ) (hN : 1 ≤ N) (q : Space) :
    Tendsto (actualHeatNewton hm R centers N q) (𝓝[>] (0:ℝ)) (𝓝 ⊤) := by
  let c : ℝ := (N:ℝ)/4
  have hc : 0 < c := occupation_coefficient_pos hN
  have hlim := HeatNewton.actual_heat_newton_form_tendsto hm (by norm_num : (0:ℝ)<1)
    hR q (centers 0)
  have hscaled := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) hlim
    (Or.inr ENNReal.ofReal_ne_top)
  rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hscaled
  apply tendsto_nhds_top_mono hscaled
  filter_upwards [self_mem_nhdsWithin] with epsilon he0
  have he : 0 < epsilon := he0
  rw [actualHeatNewton,dif_pos he]
  have hv : HeatNewton.heatedPacket mu R (centers 0) epsilon =
      timeProfile he mu (Source.packet R (centers 0)) := dif_pos he
  have hAE := actual_heat_density_time_floor hm he hR centers hsep N hN
  change ENNReal.ofReal c * (∫⁻ x, (ENNReal.ofReal (dist q x))⁻¹ *
    ENNReal.ofReal (‖HeatNewton.heatedPacket mu R (centers 0) epsilon x‖^2)) ≤ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hAE] with x hx
  rw [hv]
  calc
    _ = (ENNReal.ofReal (dist q x))⁻¹ *
        ENNReal.ofReal (c*‖timeProfile he mu (Source.packet R (centers 0)) x‖^2) := by
      rw [ENNReal.ofReal_mul hc.le]
      ring
    _ ≤ _ := mul_le_mul_left' (ENNReal.ofReal_le_ofReal hx) _

/-- A necessary condition for a finite positive canonical full-stress Newton
source: measurable time components represent the ACTUAL sharp distributions,
and the source dominates their independently derived N/4 positive sum.
The Newton integral is genuinely nonnegative and extended-valued. -/
def HasFiniteSharpNewtonSource (mu R : ℝ) (centers : Fin 4 → Space)
    (N : ℕ) (q : Space) : Prop :=
  ∃ (f : Fin 4 → Space → ℂ) (rho : Space → ℝ),
    (∀ j, AEStronglyMeasurable (f j) volume) ∧
    (∀ j (s : 𝓢(Space,ℂ)), HasCompactSupport (s:Space → ℂ) →
      LocalForm.sharpDistribution mu (Source.packet R (centers j)) s =
        ∫ x, s x*f j x) ∧
    (∀ᵐ x ∂volume, (N:ℝ)/4*∑ j : Fin 4, ‖f j x‖^2 ≤ rho x) ∧
    (∫⁻ x, (ENNReal.ofReal (dist q x))⁻¹ * ENNReal.ofReal (rho x)) < ⊤

/-- Exact original-state return. Finite Newton form forces local L2 on a fixed
enclosing ball; the independently proved sharp-distribution theorem forbids
that representation. No limiting expectation or local-domain premise is
supplied as a substitute for this return. -/
theorem original_sharp_no_finite_positive_newton_source {mu R : ℝ}
    (hm : 0 < mu) (hR : 0 < R) (centers : Fin 4 → Space)
    (N : ℕ) (hN : 1 ≤ N) (q : Space) :
    ¬ HasFiniteSharpNewtonSource mu R centers N q := by
  rintro ⟨f,rho,hf,hrep,hrho,hfinite⟩
  let X := centers 0
  let B : Set Space := Metric.ball X (R+1)
  let D : ℝ := dist q X+R+2
  let c : ℝ := (N:ℝ)/4
  have hc : 0 < c := occupation_coefficient_pos hN
  have hD : 0 < D := by dsimp [D]; linarith [show 0 ≤ dist q X from dist_nonneg]
  have hA : ENNReal.ofReal (c/D) ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hc hD)).ne'
  have hpoint : ∀ᵐ x ∂(volume.restrict B),
      ENNReal.ofReal (c/D)*ENNReal.ofReal (‖f 0 x‖^2) ≤
        (ENNReal.ofReal (dist q x))⁻¹*ENNReal.ofReal (rho x) := by
    filter_upwards [ae_restrict_of_ae hrho,ae_restrict_mem measurableSet_ball] with x hx hB
    have hs : ‖f 0 x‖^2 ≤ ∑ j : Fin 4, ‖f j x‖^2 :=
      Finset.single_le_sum (f := fun j : Fin 4 => ‖f j x‖^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ (0:Fin 4))
    have hcr : c*‖f 0 x‖^2 ≤ rho x :=
      (mul_le_mul_of_nonneg_left hs hc.le).trans hx
    have hdB : dist x X < R+1 := hB
    have hdist : dist q x ≤ D := by
      have ht := dist_triangle q X x
      rw [dist_comm X x] at ht
      dsimp [D]
      linarith
    have hk : ENNReal.ofReal (1/D) ≤ (ENNReal.ofReal (dist q x))⁻¹ := by
      rw [one_div,ENNReal.ofReal_inv_of_pos hD]
      exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hdist)
    calc
      _ = ENNReal.ofReal (1/D)*ENNReal.ofReal (c*‖f 0 x‖^2) := by
        rw [← ENNReal.ofReal_mul (div_pos hc hD).le,
          ← ENNReal.ofReal_mul (one_div_pos.mpr hD).le]
        congr 1
        ring
      _ ≤ _ := mul_le_mul' hk (ENNReal.ofReal_le_ofReal hcr)
  have hbound : ENNReal.ofReal (c/D)*(∫⁻ x in B, ENNReal.ofReal (‖f 0 x‖^2)) < ⊤ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (lintegral_mono_ae hpoint).trans_lt
      ((lintegral_mono' Measure.restrict_le_self (fun x => le_rfl)).trans_lt hfinite)
  have hlocalfinite : (∫⁻ x in B, ENNReal.ofReal (‖f 0 x‖^2)) ≠ ⊤ := by
    intro htop
    rw [htop,ENNReal.mul_top hA] at hbound
    exact (lt_irrefl _ hbound)
  have hfm : AEStronglyMeasurable (f 0) (volume.restrict B) :=
    (hf 0).mono_measure Measure.restrict_le_self
  have hsq : Integrable (fun x => ‖f 0 x‖^2) (volume.restrict B) :=
    (lintegral_ofReal_ne_top_iff_integrable (hfm.norm.pow 2)
      (ae_of_all _ fun x => sq_nonneg _)).mp hlocalfinite
  have hLp : MemLp (f 0) 2 (volume.restrict B) :=
    (memLp_two_iff_integrable_sq_norm hfm).mpr hsq
  apply LocalForm.actual_sharp_no_local_function hm hR (by norm_num : (0:ℝ)<1) X (f 0) hLp
  intro s hs hsupport
  rw [hrep 0 s hs,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
    · have hz : s x=0 := by
        by_contra hn
        exact hx (hsupport (subset_closure (show x ∈ Function.support (s:Space → ℂ) from hn)))
      rw [Set.indicator_of_notMem hx]
      dsimp only
      rw [hz,zero_mul]

end SixBirdsQGGR.Literature.ActualSharpSourceDomainReturn

end


/-! Positive physical unit factors in the SAME source-domain return.
This fragment follows ActualSharpSourceFinalReturn in the joined owner. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal SchwartzMap

namespace SixBirdsQGGR.Literature.ActualSharpSourceDomainReturn
open ActualHeatLocalization FiniteTimeScalarAdapter

/-- A finite strictly positive conversion of the physical density cannot
repair the exact original-state obstruction. This includes the hbar*c factor
between the natural-unit and physical full-T00 densities. -/
theorem original_sharp_scaled_newton_form_top {mu R a : ℝ}
    (hm : 0 < mu) (hR : 0 < R) (ha : 0 < a) (centers : Fin 4 → Space)
    (N : ℕ) (hN : 1 ≤ N) (q : Space) (f : Fin 4 → Space → ℂ) (rho : Space → ℝ)
    (hf : ∀ j, AEStronglyMeasurable (f j) volume)
    (hrep : ∀ j (s : 𝓢(Space,ℂ)), HasCompactSupport (s:Space → ℂ) →
      LocalForm.sharpDistribution mu (Source.packet R (centers j)) s = ∫ x, s x*f j x)
    (hdom : ∀ᵐ x ∂volume, a*((N:ℝ)/4)*∑ j : Fin 4, ‖f j x‖^2 ≤ rho x) :
    (∫⁻ x, (ENNReal.ofReal (dist q x))⁻¹*ENNReal.ofReal (rho x)) = ⊤ := by
  by_contra hnot
  have hfinite := lt_top_iff_ne_top.mpr hnot
  apply original_sharp_no_finite_positive_newton_source hm hR centers N hN q
  refine ⟨f,(fun x => rho x/a),hf,hrep,?_,?_⟩
  · filter_upwards [hdom] with x hx
    apply (le_div_iff₀ ha).mpr
    nlinarith
  · have heq : (∫⁻ x, (ENNReal.ofReal (dist q x))⁻¹*ENNReal.ofReal (rho x/a)) =
        ENNReal.ofReal (1/a)*(∫⁻ x, (ENNReal.ofReal (dist q x))⁻¹*ENNReal.ofReal (rho x)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      exact ae_of_all _ fun x => by
        dsimp only
        rw [show rho x/a=(1/a)*rho x by ring,
          ENNReal.ofReal_mul (one_div_pos.mpr ha).le]
        ring
    rw [heq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite

/-- Physical positive-mass, hbar and c specialization. The actual quarter
symbol has mu=m*c/hbar; the physical energy density carries hbar*c. -/
theorem physical_sharp_newton_source_top {mass c hbar R : ℝ}
    (hmass : 0 < mass) (hc : 0 < c) (hhbar : 0 < hbar) (hR : 0 < R)
    (centers : Fin 4 → Space) (N : ℕ) (hN : 1 ≤ N) (q : Space)
    (f : Fin 4 → Space → ℂ) (rho : Space → ℝ)
    (hf : ∀ j, AEStronglyMeasurable (f j) volume)
    (hrep : ∀ j (s : 𝓢(Space,ℂ)), HasCompactSupport (s:Space → ℂ) →
      LocalForm.sharpDistribution (mass*c/hbar) (Source.packet R (centers j)) s =
        ∫ x, s x*f j x)
    (hdom : ∀ᵐ x ∂volume, (hbar*c)*((N:ℝ)/4)*∑ j : Fin 4, ‖f j x‖^2 ≤ rho x) :
    (∫⁻ x, (ENNReal.ofReal (dist q x))⁻¹*ENNReal.ofReal (rho x)) = ⊤ :=
  original_sharp_scaled_newton_form_top (div_pos (mul_pos hmass hc) hhbar)
    hR (mul_pos hhbar hc) centers N hN q f rho hf hrep hdom

end SixBirdsQGGR.Literature.ActualSharpSourceDomainReturn
end


/-! Literal positive magnitude of the source's printed Eq88 potential.
The sign in Eq88 is negative. Infinite positive magnitude excludes a finite
real potential under the stipulated canonical source convention. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal SchwartzMap

namespace SixBirdsQGGR.Literature.ActualSharpSourceDomainReturn
open ActualHeatLocalization FiniteTimeScalarAdapter

theorem original_eq88_source_magnitude_top {mass c hbar R : ℝ}
    (hmass : 0 < mass) (hc : 0 < c) (hhbar : 0 < hbar) (hR : 0 < R)
    (centers : Fin 4 → Space) (N : ℕ) (hN : 1 ≤ N) (q : Space)
    (f : Fin 4 → Space → ℂ) (rho : Space → ℝ)
    (hf : ∀ j, AEStronglyMeasurable (f j) volume)
    (hrep : ∀ j (s : 𝓢(Space,ℂ)), HasCompactSupport (s:Space → ℂ) →
      LocalForm.sharpDistribution (mass*c/hbar) (Source.packet R (centers j)) s =
        ∫ x, s x*f j x)
    (hdom : ∀ᵐ x ∂volume, (hbar*c)*((N:ℝ)/4)*∑ j : Fin 4, ‖f j x‖^2 ≤ rho x) :
    ENNReal.ofReal (R/((N:ℝ)*mass*c^2)) *
      (∫⁻ x, (ENNReal.ofReal (dist q x))⁻¹*ENNReal.ofReal (rho x)) = ⊤ := by
  have hnp : (0:ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hfactor : 0 < R/((N:ℝ)*mass*c^2) := by positivity
  rw [physical_sharp_newton_source_top hmass hc hhbar hR centers N hN q f rho hf hrep hdom]
  exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr hfactor).ne'

end SixBirdsQGGR.Literature.ActualSharpSourceDomainReturn
end
