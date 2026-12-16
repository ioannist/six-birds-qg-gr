import SixBirdsQGGR.Literature.ActualSourceOperatorHS
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
P6493 SOURCE ONLY / UNCOMPILED / UNCREDITED. ROOT alone qualifies this file.
The actual FIRST lower-left tensor diverges, uniformly over EVERY original
measurable exterior cutoff. The independent estimate uses a shrinking ball
of TOTAL momentum, not a position commutator. No higher Dyson term, Fock
event, infinite-exterior dynamics, pair-kernel onto assertion or cutoff
derivative is an input. The actual lower-left sign is -2*i*g.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped Topology BigOperators InnerProductSpace TensorProduct ENNReal

namespace SixBirdsQGGR.Literature.ActualFirstPairInfrared
open ActualPhysicalSourceKernel ActualPhysicalModeCompression
open ActualSourcePairKernel ActualSourceCovariance ActualCutoffEvolutionMoments
open DimensionIndependentPhysicalSectors
open ActualSourceOperatorHS
open FiniteTimeScalarAdapter

local instance firstPairComplex : NormedSpace ℂ PairTensor := physicalPairComplex
local instance firstPairModule : Module ℂ PairTensor := physicalPairModule
local instance momentumSFinite : SFinite momentumMeasure := by
  delta momentumMeasure
  infer_instance
local instance pairSFinite : SFinite pairMeasure := by
  delta pairMeasure
  infer_instance
local instance firstMomentumHaar : Measure.IsAddHaarMeasure momentumMeasure := by
  delta momentumMeasure
  apply Measure.IsAddHaarMeasure.smul (volume : Measure Space)
  · exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  · apply ENNReal.inv_ne_top.mpr
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < (2*Real.pi)^3)).ne'

local instance firstPairFiniteOnCompacts : IsFiniteMeasureOnCompacts pairMeasure := by
  delta pairMeasure
  infer_instance

private theorem first_momentumMeasure_formula : momentumMeasure=
    (ENNReal.ofReal ((2*Real.pi)^3))⁻¹ • (volume : Measure Space) := rfl
private theorem first_omega_formula (c mu : ℝ) (k : Space) :
    omega c mu k=Real.sqrt (c^2*‖k‖^2+mu^2) := rfl
private theorem first_prefactor_formula (c hbar : ℝ) : prefactor c hbar=2*hbar/c^2 := rfl
private theorem first_fourier_formula (Phi : Space → ℝ) (q : Space) :
    potentialFourier Phi q=∫ x, (Phi x:ℂ)*phase (-inner ℝ q x) := rfl
private theorem first_ballVolume_formula (R : ℝ) : Source.ballVolume R=4*Real.pi*R^3/3 := rfl
private theorem first_potential_formula (G M R : ℝ) (centers : Fin 4 → Space) (x : Space) :
    Source.potential G M R centers x=-(G*M/2)*∑ j:Fin 4,Source.sphereProfile R (dist x (centers j)) := rfl

abbrev Axis (r : ℝ) : Space := EuclideanSpace.single (0 : Fin 3) r

/-- Primitive positive radial UV band, written with both actual pair legs.
Smooth radial positivity on an open band supplies precisely these data.
No nonzero time response or pair-growth conclusion is included. -/
def PositiveBand (Lambda : ℝ) (chi : Space → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a<b ∧ b<2*Lambda ∧
    ∀ r ∈ Ioo a b, 0 < chi (Axis r) ∧ 0 < chi (-Axis r)

/-- The original positive OPEN ANNULUS hypothesis supplies the two legs.
This adapter does not ask for a nonzero time response. -/
theorem positiveBand_of_open_annulus {Lambda a b : ℝ} (ha : 0 < a) (hab : a<b)
    (hb : b<2*Lambda) (chi : Space → ℝ)
    (hpos : ∀ k : Space,a<‖k‖ → ‖k‖<b → 0 < chi k) : PositiveBand Lambda chi := by
  refine ⟨a,b,ha,hab,hb,?_⟩
  intro r hr
  have hr0 : 0 < r := ha.trans hr.1
  have hn : ‖Axis r‖=r := by
    simp (config := {congrConsts := false}) only [Axis,EuclideanSpace.norm_single,Real.norm_eq_abs,abs_of_pos hr0]
  constructor
  · exact hpos _ (by rw [hn]; exact hr.1) (by rw [hn]; exact hr.2)
  · exact hpos _ (by rw [norm_neg,hn]; exact hr.1) (by rw [norm_neg,hn]; exact hr.2)

/-- Literal time integral with the original positive source pair phase. -/
def timeIntegral (T s : ℝ) : ℂ := ∫ t in (0:ℝ)..T, phase (s*t)

/-- Literal tensor consumed by the LOWER-LEFT block of profileGenerator.
Phi is per-unit-g. g occurs once, inside this Bochner integral. -/
def firstPairTensor {c mu Lambda : ℝ} (hmu : 0 < mu)
    (chi : Space → ℝ) (hchi : Continuous chi) (hbar : ℝ)
    (Phi : Space → ℝ) (T g : ℝ) : PairTensor :=
  ∫ t in (0:ℝ)..T, (-phaseRate hbar) •
    ((g:ℂ) • ActualSourceTensorIntegral.pairTensor
      (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)

/-- The generator's actual lower-left entry is the tensor in this file.
Pointwise conjugation J is retained inside pairBlock; no momentum
reflection or adjoint is silently applied to the lower-left entry. -/
theorem profileGenerator_lower_left {T : ℝ} (hbar : ℝ)
    (P : ActualOccupationEvolutionLimit.Coefficients T) (t : BoundedVolterraEvolution.Window T)
    (f : OneParticle) :
    (profileGenerator hbar P t (f,0)).2=pairBlock ((-phaseRate hbar) • P.C t) f := by
  change (-phaseRate hbar) • (pairBlock (P.C t) f-P.B t 0)=
    pairBlock ((-phaseRate hbar) • P.C t) f
  rw [map_zero,sub_zero]
  have he := congrArg (fun A : OneParticle →L[ℂ] OneParticle => A f)
    (pairBlockFamily.map_smul (-phaseRate hbar) (P.C t))
  exact he.symm

def firstKernel (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ) (T g : ℝ) :
    Space × Space → ℂ :=
  (pairCut Lambda).indicator (fun p =>
    (-phaseRate hbar)*(g:ℂ)*timeIntegral T (omega c mu p.1+omega c mu p.2)*
      pairKernel c hbar mu chi Phi p.1 p.2)

/-- After earned c²/hbar cancellation this is the exact lower-left symbol.
It is deliberately distinct from P6355's upper beta convention. -/
def lowerSymbol (c mu : ℝ) (chi : Space → ℝ) (T g : ℝ) (p : Space × Space) : ℂ :=
  (-2*Complex.I*(g:ℂ))*(chi p.1:ℂ)*(chi p.2:ℂ)*
    (pairFactor c mu p.1 p.2:ℂ)*timeIntegral T (omega c mu p.1+omega c mu p.2)

private theorem timeIntegral_continuous (T : ℝ) : Continuous (timeIntegral T) := by
  have h : Continuous (fun p : ℝ × ℝ => phase (p.1*p.2)) := by
    exact phase_continuous.comp (continuous_fst.mul continuous_snd)
  simpa (config := {congrConsts := false}) only [timeIntegral] using
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 T

private theorem pairFactor_continuous {c mu : ℝ} (hmu : 0 < mu) :
    Continuous (fun p : Space × Space => pairFactor c mu p.1 p.2) := by
  have h1 : Continuous (fun p : Space × Space => omega c mu p.1) := by delta omega; fun_prop
  have h2 : Continuous (fun p : Space × Space => omega c mu p.2) := by delta omega; fun_prop
  have hn (p : Space × Space) : Real.sqrt (omega c mu p.1*omega c mu p.2)≠0 :=
    (Real.sqrt_pos.mpr (mul_pos (hmu.trans_le (mu_le_omega hmu.le p.1))
      (hmu.trans_le (mu_le_omega hmu.le p.2)))).ne'
  exact ((h1.mul h2).add continuous_const).div ((h1.mul h2).sqrt) hn

private theorem lowerSymbol_continuous {c mu : ℝ} (hmu : 0 < mu)
    (chi : Space → ℝ) (hchi : Continuous chi) (T g : ℝ) :
    Continuous (lowerSymbol c mu chi T g) := by
  have hw : Continuous (fun p : Space × Space => omega c mu p.1+omega c mu p.2) := by
    delta omega
    fun_prop
  exact (((continuous_const.mul (Complex.continuous_ofReal.comp (hchi.comp continuous_fst))).mul
    (Complex.continuous_ofReal.comp (hchi.comp continuous_snd))).mul
    (Complex.continuous_ofReal.comp (pairFactor_continuous hmu))).mul
    ((timeIntegral_continuous T).comp hw)

private theorem pairCut_finite (Lambda : ℝ) : pairMeasure (pairCut Lambda)<⊤ := by
  change (momentumMeasure.prod momentumMeasure) (cutBall Lambda ×ˢ cutBall Lambda)<⊤
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top (cutBall_finite Lambda) (cutBall_finite Lambda)

private theorem masked_continuous_memLp (Lambda : ℝ) (W : Space × Space → ℂ)
    (hW : Continuous W) : MemLp ((pairCut Lambda).indicator W) 2 pairMeasure := by
  letI : IsFiniteMeasure (pairMeasure.restrict
      (Metric.closedBall (0:Space) (2*Lambda) ×ˢ Metric.closedBall (0:Space) (2*Lambda))) :=
    ⟨by simpa (config := {congrConsts := false}) using pairCut_finite Lambda⟩
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:Space) (2*Lambda)).prod
    (isCompact_closedBall (0:Space) (2*Lambda))).exists_bound_of_continuousOn hW.continuousOn
  apply (memLp_indicator_iff_restrict (measurableSet_closedBall.prod measurableSet_closedBall)).mpr
  apply MemLp.of_bound hW.aestronglyMeasurable.restrict M
  filter_upwards [ae_restrict_mem (measurableSet_closedBall.prod measurableSet_closedBall)] with p hp
  exact hM p hp

private theorem firstKernel_memLp {c mu Lambda : ℝ} (hmu : 0 < mu)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hbar T g : ℝ) : MemLp (firstKernel c hbar mu Lambda chi Phi T g) 2 pairMeasure := by
  have hk := (kernelsAt_continuous c hbar mu hmu chi Phi hchi hPhi 0).2
  have hpk : Continuous (fun p : Space × Space => pairKernel c hbar mu chi Phi p.1 p.2) := by
    simpa (config := {congrConsts := false}) only [pairKernelAt,mul_zero,phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] using hk
  apply masked_continuous_memLp Lambda
  exact (continuous_const.mul ((timeIntegral_continuous T).comp
    (by delta omega; fun_prop))).mul hpk

def firstKernelL2 {c mu Lambda : ℝ} (hmu : 0 < mu)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hbar T g : ℝ) : KernelL2 :=
  (firstKernel_memLp (c := c) (Lambda := Lambda) hmu chi Phi hchi hPhi hbar T g).toLp (firstKernel c hbar mu Lambda chi Phi T g)

private theorem masked_pair_time (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (t : ℝ) (p : Space × Space) :
    maskedPairKernel c hbar mu Lambda chi Phi t p=
      phase ((omega c mu p.1+omega c mu p.2)*t)*
        maskedPairKernel c hbar mu Lambda chi Phi 0 p := by
  by_cases hp : p∈pairCut Lambda
  · simp (config := {congrConsts := false}) only [maskedPairKernel,Set.indicator_of_mem hp,pairKernelAt,mul_zero,
      phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
  · simp (config := {congrConsts := false}) only [maskedPairKernel,Set.indicator_of_notMem hp,mul_zero]

/-- Exact first-tensor kernel, proved through actual isometric embedding,
full L2 tests and absolute scalar Fubini. This does not invert the embedding. -/
theorem firstPairTensor_embedding {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0 ≤ Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k,0 ≤ chi k ∧ chi k≤1) (hPhi : Integrable Phi)
    (hbar T g : ℝ) (hT : 0 ≤ T) :
    pairKernelEmbedding (firstPairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi T g)=
      firstKernelL2 (c := c) (Lambda := Lambda) hmu chi Phi hchi hPhi hbar T g := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  let a : ℂ := -phaseRate hbar*(g:ℂ)
  let H : ℝ → PairTensor := fun t => (-phaseRate hbar) • ((g:ℂ) •
    ActualSourceTensorIntegral.pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)
  have hH : Integrable H ν := by
    apply Continuous.integrableOn_Ioc
    exact continuous_const.smul (continuous_const.smul
      (ActualSourceTensorIntegral.coefficients_norm_continuous
        (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi hPhi).2)
  let Q := firstKernelL2 (c := c) (Lambda := Lambda) hmu chi Phi hchi hPhi hbar T g
  have hQ : (Q : Space × Space → ℂ)=ᵐ[pairMeasure] firstKernel c hbar mu Lambda chi Phi T g :=
    MemLp.coeFn_toLp (firstKernel_memLp (c := c) (Lambda := Lambda) hmu chi Phi hchi hPhi hbar T g)
  apply ext_inner_left ℂ
  intro z
  let C0 := ActualSourceTensorIntegral.pairTensor
    (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi 0
  let w : Space × Space → ℂ := fun p =>
    a*star (z p)*maskedPairKernel c hbar mu Lambda chi Phi 0 p
  have hw : Integrable w pairMeasure := by
    apply ((L2.integrable_inner z (pairKernelEmbedding C0)).const_mul a).congr
    filter_upwards [pairTensor_embedding_ae (c := c) hmu hLambda chi hchi hchi01 hbar Phi hPhi 0] with p hp
    rw [hp,RCLike.inner_apply']
    simp (config := {congrConsts := false}) only [w,starRingEnd_apply]
    ring
  let F : ℝ → Space × Space → ℂ := fun t p =>
    w p*phase ((omega c mu p.1+omega c mu p.2)*t)
  have hF : Integrable (Function.uncurry F) (ν.prod pairMeasure) := by
    have hbase := (integrable_const (1:ℂ) : Integrable (fun _ : ℝ => (1:ℂ)) ν).mul_prod hw
    apply (hbase.mul_bdd (by
      have : Continuous (fun q : ℝ × (Space × Space) =>
        phase ((omega c mu q.2.1+omega c mu q.2.2)*q.1)) := phase_continuous.comp (by delta omega; fun_prop)
      exact this.aestronglyMeasurable)
      (Eventually.of_forall fun _ => le_of_eq (norm_phase _))).congr
    exact Eventually.of_forall fun q => by
      change (1:ℂ)*w q.2*phase ((omega c mu q.2.1+omega c mu q.2.2)*q.1)=_
      rw [one_mul]
      rfl
  calc
    inner ℂ z (pairKernelEmbedding (firstPairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi T g))
      = ∫ t, inner ℂ z (pairKernelEmbedding (H t)) ∂ν := by
        rw [firstPairTensor,intervalIntegral.integral_of_le hT,
          ← pairKernelEmbedding.integral_comp_comm H]
        exact (integral_inner (pairKernelEmbedding.toContinuousLinearMap.integrable_comp hH) z).symm
    _ = ∫ t, ∫ p, F t p ∂pairMeasure ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change inner ℂ z (pairKernelEmbedding (H t))=∫ p,F t p ∂pairMeasure
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [pairTensor_embedding_ae (c := c) hmu hLambda chi hchi hchi01 hbar Phi hPhi t,
          Lp.coeFn_smul a (pairKernelEmbedding (ActualSourceTensorIntegral.pairTensor
            (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t))] with p hp hs
        change _=a*(pairKernelEmbedding (ActualSourceTensorIntegral.pairTensor
          (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)) p at hs
        have he : pairKernelEmbedding (H t)=a • pairKernelEmbedding
            (ActualSourceTensorIntegral.pairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t) := by
          simp (config := {congrConsts := false}) only [H,a,map_smul,smul_smul]
        rw [he,hs,hp,masked_pair_time,RCLike.inner_apply']
        simp (config := {congrConsts := false}) only [F,w,starRingEnd_apply]
        ring
    _ = ∫ p, (∫ t, F t p ∂ν) ∂pairMeasure := integral_integral_swap hF
    _ = inner ℂ z Q := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hQ] with p hp
      rw [hp,RCLike.inner_apply']
      unfold F w
      rw [integral_const_mul]
      change _=star (z p)*firstKernel c hbar mu Lambda chi Phi T g p
      rw [← intervalIntegral.integral_of_le hT]
      by_cases hpc : p∈pairCut Lambda
      · simp (config := {congrConsts := false}) only [firstKernel,Set.indicator_of_mem hpc,maskedPairKernel,pairKernelAt,
          mul_zero,phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,timeIntegral,a]
        ring
      · simp (config := {congrConsts := false}) only [firstKernel,Set.indicator_of_notMem hpc,maskedPairKernel,zero_mul,mul_zero]

/-- Literal physical-source cancellation, with the ORIGINAL source Fourier
phase and both radius2Lambda masks still present. -/
theorem actual_first_kernel {c mu Lambda R B : ℝ} (hc : 0 < c) (hbar : ℝ) (hhbar : 0 < hbar)
    (chi : Space → ℝ) (centers : Fin 4 → Space) (eta : Exterior.Cutoff B)
    (T g : ℝ) (p : Space × Space) :
    firstKernel c hbar mu Lambda chi (Exterior.physicalSource c R centers eta) T g p=
      (pairCut Lambda).indicator (fun p => lowerSymbol c mu chi T g p*
        potentialFourier (Exterior.regulated R centers eta) (p.1+p.2)) p := by
  have hPhi (q : Space) : potentialFourier (Exterior.physicalSource c R centers eta) q=
      (c^2:ℂ)*potentialFourier (Exterior.regulated R centers eta) q := by
    rw [first_fourier_formula,first_fourier_formula]
    delta Exterior.physicalSource
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by push_cast; ring
  by_cases hp : p∈pairCut Lambda
  · simp (config := {congrConsts := false}) only [firstKernel,Set.indicator_of_mem hp,pairKernel,hPhi,
      lowerSymbol,phaseRate,first_prefactor_formula]
    push_cast
    field_simp [hc.ne',hhbar.ne'] <;> ring
  · simp (config := {congrConsts := false}) only [firstKernel,Set.indicator_of_notMem hp]

/-- UV support removes the masks by a proved equality, rather than by
discarding them in the actual source constructor. -/
theorem lower_masks_redundant (c mu Lambda : ℝ) (chi : Space → ℝ)
    (hsupp : ∀ k,2*Lambda<‖k‖ → chi k=0) (T g : ℝ) (p : Space × Space) :
    (pairCut Lambda).indicator (lowerSymbol c mu chi T g) p=lowerSymbol c mu chi T g p := by
  by_cases hp : p∈pairCut Lambda
  · exact Set.indicator_of_mem hp _
  · have hn : 2*Lambda<‖p.1‖ ∨ 2*Lambda<‖p.2‖ := by
      simpa (config := {congrConsts := false}) only [pairCut,cutBall,mem_prod,Metric.mem_closedBall,dist_zero_right,not_and_or,not_le] using hp
    rcases hn with h1 | h2
    · simp (config := {congrConsts := false}) only [Set.indicator_of_notMem hp,lowerSymbol,hsupp _ h1,Complex.ofReal_zero,mul_zero,zero_mul]
    · simp (config := {congrConsts := false}) only [Set.indicator_of_notMem hp,lowerSymbol,hsupp _ h2,Complex.ofReal_zero,mul_zero,zero_mul]

/-! The independent positive-source Fourier law. -/

def sourceMass (Phi : Space → ℝ) : ℝ := ∫ x, -Phi x

private theorem bare_nonpos {R : ℝ} (hR : 0 < R) (centers : Fin 4 → Space) (x : Space) :
    Exterior.bare R centers x≤0 :=
  Source.potential_nonpositive centers hR (by norm_num) hR x

private theorem regulated_nonpos {R B : ℝ} (hR : 0 < R) (centers : Fin 4 → Space)
    (eta : Exterior.Cutoff B) (x : Space) : Exterior.regulated R centers eta x≤0 :=
  mul_nonpos_of_nonneg_of_nonpos (eta.range x).1 (bare_nonpos hR centers x)

private theorem sphere_lower {R B r : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hRB : R≤B) (hr : 0 ≤ r) (hrB : r≤B) : 1/B≤Source.sphereProfile R r := by
  by_cases hrR : r≤R
  · exact (one_div_le_one_div_of_le hR hRB).trans (Source.sphereProfile_inside_lower hR hr hrR)
  · rw [Source.sphereProfile,if_neg hrR]
    exact one_div_le_one_div_of_le (hR.trans (lt_of_not_ge hrR)) hrB

private theorem regulated_density_lower {R B : ℝ} (hR : 0 < R) (hB : 0 < B)
    (hRB : R≤B) (centers : Fin 4 → Space) (hcenters : ∀ j,‖centers j‖≤B/2)
    (eta : Exterior.Cutoff B) (x : Space) (hx : x∈Metric.ball (0:Space) (B/2)) :
    2*R/B≤-Exterior.regulated R centers eta x := by
  have hnorm : ‖x‖<B/2 := by simpa (config := {congrConsts := false}) only [Metric.mem_ball,dist_zero_right] using hx
  have he : eta.eta x=1 := eta.one x (by linarith)
  have hl (j : Fin 4) : 1/B≤Source.sphereProfile R (dist x (centers j)) := by
    apply sphere_lower hR hB hRB dist_nonneg
    exact (dist_le_norm_add_norm x (centers j)).trans (by linarith [hcenters j])
  have hs := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ:Finset (Fin 4))) => hl j)
  norm_num only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul] at hs
  rw [Exterior.regulated,he,one_mul,Exterior.bare,first_potential_formula]
  calc
    2*R/B=(R/2)*(4*(1/B)) := by ring
    _ ≤ (R/2)*∑ j:Fin 4,Source.sphereProfile R (dist x (centers j)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- Uniform original-cutoff source mass, already of order B². The cutoff
may be nonradial and merely measurable. -/
theorem regulated_mass_lower {R B : ℝ} (hR : 0 < R) (hB : 0 < B) (hRB : R≤B)
    (centers : Fin 4 → Space) (hcenters : ∀ j,‖centers j‖≤B/2) (eta : Exterior.Cutoff B) :
    Real.pi*R*B^2/3≤sourceMass (Exterior.regulated R centers eta) := by
  let Phi := Exterior.regulated R centers eta
  have hi : Integrable (fun x => -Phi x) := (Exterior.regulated_integrable hR hB centers eta).neg
  have hm : (∫ x in Metric.ball (0:Space) (B/2), (2*R/B)) ≤
      ∫ x in Metric.ball (0:Space) (B/2), -Phi x := by
    apply setIntegral_mono_on (integrableOn_const
      (measure_lt_top_mono Metric.ball_subset_closedBall
        (isCompact_closedBall (0:Space) (B/2)).measure_lt_top).ne)
      hi.integrableOn measurableSet_ball
    exact fun x hx => regulated_density_lower hR hB hRB centers hcenters eta x hx
  have hv := Source.actual_ball_volume (by positivity : 0 < B/2) (0:Space)
  have he : (∫ x in Metric.ball (0:Space) (B/2), (2*R/B))=Real.pi*R*B^2/3 := by
    rw [setIntegral_const,smul_eq_mul,hv,first_ballVolume_formula]
    field_simp
    ring
  rw [he] at hm
  exact hm.trans (setIntegral_le_integral hi (Eventually.of_forall fun x => neg_nonneg.mpr
    (regulated_nonpos hR centers eta x)))

/-- An ordinary finite-source Fourier estimate. Its only phase scale is
|q|<=1/(4B), because the original source support is the ball of radius2B. -/
theorem negative_source_fourier_lower (Phi : Space → ℝ) (hPhi : Integrable Phi)
    (hneg : ∀ x,Phi x≤0) {B : ℝ} (hB : 0 < B)
    (hsupp : ∀ x,2*B≤‖x‖ → Phi x=0) (q : Space) (hq : ‖q‖≤1/(4*B)) :
    sourceMass Phi/2≤‖potentialFourier Phi q‖ := by
  have hre : -(potentialFourier Phi q).re=∫ x, -Phi x*Real.cos (inner ℝ q x) := by
    rw [first_fourier_formula]
    change -((RCLike.re : ℂ → ℝ) (∫ x, (Phi x:ℂ)*phase (-inner ℝ q x)))=_
    rw [← integral_re (𝕜 := ℂ) (potentialFourier_integrable Phi hPhi q),← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change -Complex.re ((Phi x:ℂ)*phase (-inner ℝ q x))=_
      simp (config := {congrConsts := false}) only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        phase,Complex.exp_ofReal_mul_I_re,Real.cos_neg,neg_mul]
  have hcos (x : Space) : -Phi x/2≤-Phi x*Real.cos (inner ℝ q x) := by
    by_cases hx : 2*B≤‖x‖
    · simp (config := {congrConsts := false}) only [hsupp x hx,neg_zero,zero_div,zero_mul,le_refl]
    · have hd : |inner ℝ q x|≤(1:ℝ)/2 := by
        calc
          _ ≤ ‖q‖*‖x‖ := abs_real_inner_le_norm q x
          _ ≤ (1/(4*B))*(2*B) := mul_le_mul hq (lt_of_not_ge hx).le (norm_nonneg x) (by positivity)
          _ = 1/2 := by field_simp; ring
      have hc := Real.abs_cos_sub_cos_le (inner ℝ q x) 0
      simp (config := {congrConsts := false}) only [Real.cos_zero,sub_zero] at hc
      have hc' : (1:ℝ)/2≤Real.cos (inner ℝ q x) := by
        have := (abs_le.mp (hc.trans hd)).1
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hc' (neg_nonneg.mpr (hneg x))]
  have hi : Integrable (fun x => -Phi x*Real.cos (inner ℝ q x)) := by
    apply hPhi.neg.mul_bdd (by fun_prop)
    exact Eventually.of_forall fun x => by simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using Real.abs_cos_le_one (inner ℝ q x)
  have hm := integral_mono (hPhi.neg.div_const 2) hi hcos
  rw [integral_div,← hre] at hm
  exact hm.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))

theorem actual_source_fourier_lower {R B : ℝ} (hR : 0 < R) (hB : 0 < B) (hRB : R≤B)
    (centers : Fin 4 → Space) (hcenters : ∀ j,‖centers j‖≤B/2) (eta : Exterior.Cutoff B)
    (q : Space) (hq : ‖q‖≤1/(4*B)) :
    Real.pi*R*B^2/6≤‖potentialFourier (Exterior.regulated R centers eta) q‖ := by
  have hm := regulated_mass_lower hR hB hRB centers hcenters eta
  have hf := negative_source_fourier_lower (Exterior.regulated R centers eta)
    (Exterior.regulated_integrable hR hB centers eta) (regulated_nonpos hR centers eta) hB
    (fun x hx => by simp (config := {congrConsts := false}) only [Exterior.regulated,eta.zero x hx,zero_mul]) q hq
  linarith

/-! EVERY positive time has a nonzero actual antidiagonal symbol. -/

private theorem radial_sine_nonzero {c mu T a b : ℝ} (hc : 0 < c) (hmu : 0 < mu)
    (hT : 0 < T) (ha : 0 < a) (hab : a<b) :
    ∃ r∈Ioo a b, Real.sin (T*Real.sqrt (c^2*r^2+mu^2))≠0 := by
  by_contra h
  push_neg at h
  let r := (a+b)/2
  have hr : r∈Ioo a b := by dsimp only [r]; constructor <;> linarith
  let w := Real.sqrt (c^2*r^2+mu^2)
  have hr0 : 0 < r := ha.trans hr.1
  have hw : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hd : HasDerivAt (fun s : ℝ => T*Real.sqrt (c^2*s^2+mu^2))
      (T*((c^2*(2*r))/(2*w))) r := by
    convert ((((hasDerivAt_id r).pow 2).const_mul (c^2)).add_const (mu^2)).sqrt
      (by positivity : c^2*r^2+mu^2≠0) |>.const_mul T using 1 <;> simp (config := {congrConsts := false}) only [w,Pi.pow_apply,id_eq] <;> ring
  have hs := (Real.hasDerivAt_sin (T*w)).comp r hd
  have he : (fun s : ℝ => Real.sin (T*Real.sqrt (c^2*s^2+mu^2)))=ᶠ[𝓝 r] fun _ => (0:ℝ) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact h s hs
  have hz := (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq he
  have hder := hs.unique hz
  have hs0 : Real.sin (T*w)=0 := h r hr
  have hcos : Real.cos (T*w)≠0 := by
    intro hh
    have := Real.sin_sq_add_cos_sq (T*w)
    rw [hs0,hh] at this
    norm_num at this
  have hfac : T*((c^2*(2*r))/(2*w))≠0 := by positivity
  exact (mul_ne_zero hcos hfac) hder

private theorem timeIntegral_nonzero {T w : ℝ} (hT : 0 < T) (hw : 0 < w)
    (hsin : Real.sin (T*w)≠0) : timeIntegral T (2*w)≠0 := by
  have hc : ((2*w:ℝ):ℂ)*Complex.I≠0 := mul_ne_zero (by exact_mod_cast (by positivity : (2*w:ℝ)≠0)) Complex.I_ne_zero
  have he : timeIntegral T (2*w)=
      (phase (2*w*T)-1)/(((2*w:ℝ):ℂ)*Complex.I) := by
    unfold timeIntegral phase
    have hp : (fun t : ℝ => Complex.exp (((2*w*t:ℝ):ℂ)*Complex.I))=
        fun t : ℝ => Complex.exp ((((2*w:ℝ):ℂ)*Complex.I)*(t:ℂ)) := by
      funext t
      congr 1
      push_cast
      ring
    rw [hp,integral_exp_mul_complex hc]
    try simp (config := {congrConsts := false}) only [mul_zero,Complex.exp_zero]
    all_goals congr 1 <;> push_cast <;> ring_nf <;> (try simp (config := {congrConsts := false}) only [Complex.exp_zero]) <;> ring
  intro hz
  rw [he] at hz
  have hp : phase (2*w*T)=1 := sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hc)
  have hre := congrArg Complex.re hp
  simp (config := {congrConsts := false}) only [phase,Complex.exp_ofReal_mul_I_re,Complex.one_re] at hre
  have hangle : 2*w*T=2*(T*w) := by ring
  rw [hangle,Real.cos_two_mul] at hre
  have hs := Real.sin_sq_add_cos_sq (T*w)
  have : Real.sin (T*w)=0 := by nlinarith [sq_nonneg (Real.sin (T*w))]
  exact hsin this

/-- Fixed open patch, at every fixed T>0 and g!=0. The patch is in (k,q)
coordinates, l=q-k, so the actual pair reflection is earned explicitly. -/
theorem actual_lower_symbol_patch {c mu Lambda T g : ℝ} (hc : 0 < c) (hmu : 0 < mu)
    (hT : 0 < T) (hg : g≠0) (chi : Space → ℝ) (hchi : Continuous chi)
    (hband : PositiveBand Lambda chi) :
    ∃ k0 : Space, ∃ delta a : ℝ, 0 < delta ∧ 0 < a ∧
      ∀ k q : Space, k∈Metric.ball k0 delta → q∈Metric.ball (0:Space) delta →
        a≤‖lowerSymbol c mu chi T g (k,q-k)‖ ∧ (k,q-k)∈pairCut Lambda := by
  rcases hband with ⟨ra,rb,hra,hrab,hrb,hband⟩
  obtain ⟨r,hr,hsin⟩ := radial_sine_nonzero hc hmu hT hra hrab
  let k0 : Space := Axis r
  have hr0 : 0 < r := hra.trans hr.1
  have hk0 : ‖k0‖=r := by simp (config := {congrConsts := false}) only [k0,Axis,EuclideanSpace.norm_single,Real.norm_eq_abs,abs_of_pos hr0]
  have hchi0 := hband r hr
  have hw : 0 < omega c mu k0 := hmu.trans_le (mu_le_omega hmu.le k0)
  have hom : omega c mu (-k0)=omega c mu k0 := by simp (config := {congrConsts := false}) only [first_omega_formula,norm_neg]
  have ht : timeIntegral T (omega c mu k0+omega c mu (-k0))≠0 := by
    rw [hom,← two_mul]
    apply timeIntegral_nonzero hT hw
    simpa (config := {congrConsts := false}) only [first_omega_formula,hk0] using hsin
  have hpf : 0 < pairFactor c mu k0 (-k0) := by
    have hw' : 0 < omega c mu (-k0) := by rw [hom]; exact hw
    change 0 < (omega c mu k0*omega c mu (-k0)+mu^2/2)/Real.sqrt (omega c mu k0*omega c mu (-k0))
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos hw hw') (by positivity))
      (Real.sqrt_pos.mpr (mul_pos hw hw'))
  have hn : lowerSymbol c mu chi T g (k0,-k0)≠0 := by
    unfold lowerSymbol
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (by exact_mod_cast hg))
      (by exact_mod_cast hchi0.1.ne')) (by exact_mod_cast hchi0.2.ne'))
      (by exact_mod_cast hpf.ne')) ht
  let a : ℝ := ‖lowerSymbol c mu chi T g (k0,-k0)‖/2
  have ha : 0 < a := half_pos (norm_pos_iff.mpr hn)
  have hcont : Continuous (fun p : Space × Space => ‖lowerSymbol c mu chi T g (p.1,p.2-p.1)‖) :=
    ((lowerSymbol_continuous hmu chi hchi T g).comp (continuous_fst.prodMk (continuous_snd.sub continuous_fst))).norm
  let U : Set (Space × Space) := {p | a<‖lowerSymbol c mu chi T g (p.1,p.2-p.1)‖} ∩
    {p | ‖p.1‖<2*Lambda ∧ ‖p.2-p.1‖<2*Lambda}
  have hU : IsOpen U := (isOpen_lt continuous_const hcont).inter
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt ((continuous_snd.sub continuous_fst).norm) continuous_const))
  have hpU : (k0,(0:Space))∈U := by
    simp (config := {congrConsts := false}) only [U,mem_inter_iff,mem_setOf_eq,zero_sub,norm_neg]
    exact ⟨half_lt_self (norm_pos_iff.mpr hn),by constructor <;> rw [hk0] <;> exact hr.2.trans hrb⟩
  obtain ⟨eps,heps,hball⟩ := Metric.isOpen_iff.mp hU (k0,0) hpU
  refine ⟨k0,eps,a,heps,ha,?_⟩
  intro k q hk hq
  have hp : (k,q)∈Metric.ball (k0,(0:Space)) eps := by
    simpa (config := {congrConsts := false}) only [Metric.mem_ball,Prod.dist_eq,max_lt_iff] using ⟨hk,hq⟩
  have hh := hball hp
  exact ⟨hh.1.le,by
    change k∈Metric.closedBall 0 (2*Lambda) ∧ q-k∈Metric.closedBall 0 (2*Lambda)
    simpa (config := {congrConsts := false}) only [Metric.mem_closedBall,dist_zero_right] using ⟨hh.2.1.le,hh.2.2.le⟩⟩

/-! Norm return with the physical product measure and exact shear Jacobian1. -/

private theorem l2_norm_sq (f : KernelL2) : ‖f‖^2=∫ p,‖f p‖^2 ∂pairMeasure := by
  have h := congrArg (RCLike.re : ℂ → ℝ) (L2.inner_def f f)
  rw [← integral_re (𝕜 := ℂ) (L2.integrable_inner f f)] at h
  simpa (config := {congrConsts := false}) only [inner_self_eq_norm_sq_to_K,RCLike.re_ofReal_pow] using h

private theorem momentum_ball_volume {r : ℝ} (hr : 0 < r) (x : Space) :
    momentumMeasure.real (Metric.ball x r)=((2*Real.pi)^3)⁻¹*(4*Real.pi*r^3/3) := by
  rw [measureReal_def,first_momentumMeasure_formula,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),
    ← measureReal_def,Source.actual_ball_volume hr x,first_ballVolume_formula]

private theorem source_norm_lower {c mu Lambda R B : ℝ} (hc : 0 < c) (hmu : 0 < mu)
    (hLambda : 0 ≤ Lambda) (hR : 0 < R) (hB : 0 < B) (hRB : R≤B)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k,0 ≤ chi k ∧ chi k≤1)
    (hbar : ℝ) (hhbar : 0 < hbar) (T g : ℝ) (hT : 0 ≤ T)
    (centers : Fin 4 → Space) (hcenters : ∀ j,‖centers j‖≤B/2) (eta : Exterior.Cutoff B)
    (k0 : Space) (delta a : ℝ) (hdelta : 0 < delta) (ha : 0 < a)
    (hqdelta : 1/(4*B)≤delta)
    (hpatch : ∀ k q : Space, k∈Metric.ball k0 delta → q∈Metric.ball (0:Space) delta →
      a≤‖lowerSymbol c mu chi T g (k,q-k)‖ ∧ (k,q-k)∈pairCut Lambda) :
    momentumMeasure.real (Metric.ball k0 delta)*
      (((2*Real.pi)^3)⁻¹*(4*Real.pi/3)/64)*(a*Real.pi*R/6)^2*B ≤
      ‖firstPairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar
        (Exterior.physicalSource c R centers eta) T g‖^2 := by
  let Phi := Exterior.physicalSource c R centers eta
  have hPhi : Integrable Phi := Exterior.physicalSource_integrable hR hB centers eta
  let K := firstKernelL2 (c := c) (Lambda := Lambda) hmu chi Phi hchi hPhi hbar T g
  have hKae : (K : Space × Space → ℂ)=ᵐ[pairMeasure] firstKernel c hbar mu Lambda chi Phi T g :=
    MemLp.coeFn_toLp (firstKernel_memLp (c := c) (Lambda := Lambda) hmu chi Phi hchi hPhi hbar T g)
  have hnorm : ‖firstPairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi T g‖^2=‖K‖^2 := by
    rw [← pairKernelEmbedding.norm_map,firstPairTensor_embedding hmu hLambda chi Phi hchi hchi01 hPhi hbar T g hT]
  let S : Set (Space × Space) := Metric.ball k0 delta ×ˢ Metric.ball (0:Space) (1/(4*B))
  let shear : Space × Space → Space × Space := fun p => (p.1,p.2-p.1)
  have hshear : MeasurePreserving shear pairMeasure pairMeasure := by
    exact measurePreserving_prod_sub momentumMeasure momentumMeasure
  have hme : MeasurableEmbedding shear := (MeasurableEquiv.shearSubRight Space).measurableEmbedding
  have hi0 : Integrable (fun p : Space × Space => ‖K p‖^2) pairMeasure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable K)).mp (Lp.memLp K)
  have hi : Integrable (fun p : Space × Space => ‖K (shear p)‖^2) pairMeasure :=
    hshear.integrable_comp_of_integrable hi0
  have hraw := hshear.quasiMeasurePreserving.ae hKae
  have hpoint : ∀ᵐ p ∂pairMeasure, p∈S → (a*Real.pi*R*B^2/6)^2≤‖K (shear p)‖^2 := by
    filter_upwards [hraw] with p hp hpS
    have hk : p.1∈Metric.ball k0 delta := hpS.1
    have hq : ‖p.2‖<1/(4*B) := by simpa (config := {congrConsts := false}) only [Metric.mem_ball,dist_zero_right] using hpS.2
    have hqd : p.2∈Metric.ball (0:Space) delta := by
      simpa (config := {congrConsts := false}) only [Metric.mem_ball,dist_zero_right] using hq.trans_le hqdelta
    have hpatch' := hpatch p.1 p.2 hk hqd
    have hf := actual_source_fourier_lower hR hB hRB centers hcenters eta p.2 hq.le
    rw [hp,actual_first_kernel hc hbar hhbar chi centers eta T g,
      Set.indicator_of_mem hpatch'.2,norm_mul]
    have he : p.1+(p.2-p.1)=p.2 := by abel
    rw [he]
    have hprod := mul_le_mul hpatch'.1 hf (by positivity : 0 ≤ Real.pi*R*B^2/6) (norm_nonneg _)
    apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
    convert hprod using 1 <;> ring
  have hfin : pairMeasure S≠⊤ := by
    exact (measure_lt_top_mono
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
      ((isCompact_closedBall k0 delta).prod
        (isCompact_closedBall (0:Space) (1/(4*B)))).measure_lt_top).ne
  have hlow := setIntegral_mono_on_ae (integrableOn_const hfin) hi.integrableOn
    (measurableSet_ball.prod measurableSet_ball) hpoint
  have hu := setIntegral_le_integral (s := S) hi (Eventually.of_forall fun _ => sq_nonneg _)
  have heq : (∫ p in S, (a*Real.pi*R*B^2/6)^2 ∂pairMeasure)=
      momentumMeasure.real (Metric.ball k0 delta)*
        (((2*Real.pi)^3)⁻¹*(4*Real.pi/3)/64)*(a*Real.pi*R/6)^2*B := by
    rw [setIntegral_const,smul_eq_mul]
    change (momentumMeasure.prod momentumMeasure).real
      (Metric.ball k0 delta ×ˢ Metric.ball (0:Space) (1/(4*B)))*(a*Real.pi*R*B^2/6)^2=_
    rw [measureReal_prod_prod,momentum_ball_volume (by positivity : 0 < 1/(4*B)) (0:Space)]
    field_simp [hB.ne',Real.pi_ne_zero]
    ring
  rw [heq] at hlow
  calc
    _ ≤ ∫ p, ‖K (shear p)‖^2 ∂pairMeasure := hlow.trans hu
    _ = ‖K‖^2 := (hshear.integral_comp hme (fun p : Space × Space => ‖K p‖^2)).trans (l2_norm_sq K).symm
    _ = _ := hnorm.symm

/-- SAME actual physical first lower-left pair tensor: uniform linear
growth of its squared norm over the whole original exterior-cutoff family.
Only B tends to infinity; every physical parameter and UV profile is fixed. -/
theorem actual_first_pair_growth {c mu Lambda R T g : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hLambda : 0 ≤ Lambda) (hR : 0 < R)
    (hT : 0 < T) (hg : g≠0) (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k,0 ≤ chi k ∧ chi k≤1) (hband : PositiveBand Lambda chi)
    (hbar : ℝ) (hhbar : 0 < hbar) (centers : Fin 4 → Space) :
    ∃ C B0 : ℝ, 0 < C ∧ 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ eta : Exterior.Cutoff B,
      C*B≤‖firstPairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar
        (Exterior.physicalSource c R centers eta) T g‖^2 := by
  obtain ⟨k0,delta,a,hdelta,ha,hpatch⟩ := actual_lower_symbol_patch hc hmu hT hg chi hchi hband
  let C : ℝ := momentumMeasure.real (Metric.ball k0 delta)*
    (((2*Real.pi)^3)⁻¹*(4*Real.pi/3)/64)*(a*Real.pi*R/6)^2
  have hC : 0 < C := by
    dsimp only [C]
    rw [momentum_ball_volume hdelta k0]
    positivity
  let Q : ℝ := ∑ j : Fin 4,‖centers j‖
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hj (j : Fin 4) : ‖centers j‖≤Q :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  let B0 : ℝ := 1+R+2*Q+1/(4*delta)
  have hB0 : 0 < B0 := by dsimp only [B0]; positivity
  refine ⟨C,B0,hC,hB0,?_⟩
  intro B hB eta
  have hBpos : 0 < B := hB0.trans_le hB
  have hRB : R≤B := by
    dsimp only [B0] at hB
    have : 0 ≤ 1/(4*delta) := by positivity
    linarith
  have hcenters : ∀ j,‖centers j‖≤B/2 := by
    intro j
    have := hj j
    dsimp only [B0] at hB
    have : 0 ≤ 1/(4*delta) := by positivity
    linarith
  have hbd : 1/(4*B)≤delta := by
    apply (div_le_iff₀ (by positivity : 0 < 4*B)).mpr
    have hbase : 1/(4*delta)≤B := by
      dsimp only [B0] at hB
      linarith
    have hm := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 4*delta)
    have he : (4*delta)*(1/(4*delta))=1 := by field_simp
    rw [he] at hm
    nlinarith
  exact source_norm_lower hc hmu hLambda hR hBpos hRB chi hchi hchi01 hbar hhbar T g hT.le
    centers hcenters eta k0 delta a hdelta ha hbd hpatch

/-- Quantifier-level divergence, uniform in all original eta_B, including
nonradial measurable choices. No B-monotonicity is required. -/
theorem actual_first_pair_diverges {c mu Lambda R T g : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hLambda : 0 ≤ Lambda) (hR : 0 < R)
    (hT : 0 < T) (hg : g≠0) (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k,0 ≤ chi k ∧ chi k≤1) (hband : PositiveBand Lambda chi)
    (hbar : ℝ) (hhbar : 0 < hbar) (centers : Fin 4 → Space) :
    ∀ A : ℝ, ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ eta : Exterior.Cutoff B,
      A≤‖firstPairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar
        (Exterior.physicalSource c R centers eta) T g‖ := by
  obtain ⟨C,Bbase,hC,hBbase,hgrowth⟩ := actual_first_pair_growth hc hmu hLambda hR hT hg
    chi hchi hchi01 hband hbar hhbar centers
  intro A
  let B0 : ℝ := max Bbase ((max A 0)^2/C)
  refine ⟨B0,hBbase.trans_le (le_max_left _ _),?_⟩
  intro B hB eta
  have hb : Bbase≤B := (le_max_left _ _).trans hB
  have ha : (max A 0)^2≤C*B := by
    have hd : (max A 0)^2/C≤B := (le_max_right _ _).trans hB
    exact (div_le_iff₀ hC).mp hd |>.trans_eq (mul_comm B C)
  have hn := ha.trans (hgrowth B hb eta)
  have he : max A 0 ≤ ‖firstPairTensor (c := c) (Lambda := Lambda) hmu chi hchi hbar
      (Exterior.physicalSource c R centers eta) T g‖ :=
    (sq_le_sq₀ (le_max_right _ _) (norm_nonneg _)).mp hn
  exact (le_max_left _ _).trans he

/-- Exact physical mass/frequency adapter: mu=m*c²/hbar, with no rational
surrogate or independent frequency premise. -/
theorem actual_physical_first_pair_diverges {m c hbar Lambda R T g : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hhbar : 0 < hbar) (hLambda : 0 ≤ Lambda)
    (hR : 0 < R) (hT : 0 < T) (hg : g≠0)
    (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k,0 ≤ chi k ∧ chi k≤1) (hband : PositiveBand Lambda chi)
    (centers : Fin 4 → Space) :
    ∀ A : ℝ, ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0≤B → ∀ eta : Exterior.Cutoff B,
      A≤‖firstPairTensor (c := c) (Lambda := Lambda) (restFrequency_pos hm hc hhbar)
        chi hchi hbar (Exterior.physicalSource c R centers eta) T g‖ :=
  actual_first_pair_diverges hc (restFrequency_pos hm hc hhbar) hLambda hR hT hg
    chi hchi hchi01 hband hbar hhbar centers

end SixBirdsQGGR.Literature.ActualFirstPairInfrared
end
