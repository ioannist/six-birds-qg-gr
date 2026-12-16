import SixBirdsQGGR.Completion.SamplerMixedMeasurement

/-!
V2.C2.JOINT. Transfer of the quantum clauses of Continuum/KerrNativeJointCompactReadout
to a sampler and arbitrary cofinal schedules for the spatial stage and the mixed cutoff.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Classical Topology BigOperators InnerProductSpace Matrix ComplexOrder ENNReal Matrix.Norms.Elementwise

namespace SixBirdsQGGR.Continuum.C2SamplerReadout
open C2Sampler
open C2SamplerCellQuantum C2SamplerMixedContinuum
open C2SamplerMeasurementLimit C2SamplerMixedMeasurement

variable (P : Parameters)
/-! The independent ensemble cutoff below is indexed by k, NOT by S(k).
The accepted raw return has coupled native/ensemble indices; the following
bounded analytic extension earns their separate cofinal reindexing. -/
section Dominated
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem rankOne_error (x y : F) :
    ‖InnerProductSpace.rankOne ℂ x x - InnerProductSpace.rankOne ℂ y y‖ ≤
      (‖x‖+‖y‖)*‖x-y‖ := by
  have he : InnerProductSpace.rankOne ℂ x x - InnerProductSpace.rankOne ℂ y y =
      InnerProductSpace.rankOne ℂ (x-y) x + InnerProductSpace.rankOne ℂ y (x-y) := by
    simp (config := {congrConsts := false}) only [map_sub,ContinuousLinearMap.sub_apply]
    abel
  rw [he]
  exact (norm_add_le _ _).trans_eq (by
    simp (config := {congrConsts := false}) only [InnerProductSpace.norm_rankOne]
    ring)

omit [CompleteSpace F] in
private theorem born_bound (A : F →L[ℂ] F) (x : F) :
    ‖inner ℂ x (A x)‖ ≤ ‖A‖*‖x‖^2 := by
  calc
    _ ≤ ‖x‖*‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖*(‖A‖*‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

/-- Domination is by INITIAL energy, never by a possibly zero target outcome.
A genuine series/three-topology law, not an assumed quantum limit record. -/
theorem initial_energy_three_limits (v z : ℕ → F) (hv : Summable (energy v))
    (f : ℕ → ℕ → F) (hf : ∀ i, Tendsto (fun k => f k i) atTop (𝓝 (z i)))
    (hdom : ∀ k i, ‖f k i‖ ≤ ‖v i‖) :
    Tendsto (fun k => density (f k)) atTop (𝓝 (density z)) ∧
    (∀ A : F →L[ℂ] F, Tendsto (fun k => born (f k) A) atTop (𝓝 (born z A))) ∧
    Tendsto (fun k => mass (f k)) atTop (𝓝 (mass z)) := by
  refine ⟨?_,?_,?_⟩
  · apply tendsto_tsum_of_dominated_convergence hv
    · intro i
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have ht := ((hf i).norm.add (tendsto_const_nhds (x := ‖z i‖))).mul
        (((hf i).sub (tendsto_const_nhds (x := z i))).norm)
      apply squeeze_zero (fun _ => norm_nonneg _) (fun k => rankOne_error _ _)
      simpa (config := {congrConsts := false}) only [sub_self,norm_zero,mul_zero] using ht
    · exact Eventually.of_forall (fun k i => by
        simp (config := {congrConsts := false}) only [InnerProductSpace.norm_rankOne,energy]
        nlinarith [hdom k i,norm_nonneg (f k i),norm_nonneg (v i)])
  · intro A
    apply tendsto_tsum_of_dominated_convergence (hv.mul_left ‖A‖)
    · intro i
      exact (hf i).inner (A.continuous.tendsto _ |>.comp (hf i))
    · exact Eventually.of_forall (fun k i => (born_bound A _).trans
        (mul_le_mul_of_nonneg_left (by
          change ‖f k i‖^2 ≤ ‖v i‖^2
          nlinarith [hdom k i,norm_nonneg (f k i),norm_nonneg (v i)]) (norm_nonneg A)))
  · apply tendsto_tsum_of_dominated_convergence hv
    · intro i
      exact (hf i).norm.pow 2
    · exact Eventually.of_forall (fun k i => by
        change ‖‖f k i‖^2‖ ≤ ‖v i‖^2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [hdom k i,norm_nonneg (f k i),norm_nonneg (v i)])

end Dominated

variable (MaterialType : Type) [Fintype MaterialType] [DecidableEq MaterialType]

/-- Two-INDEPENDENT-cofinal-index unnormalized native quantum returns.
Native stage S is shared with metric packets; ensemble cutoff N is arbitrary. -/
theorem same_stage_raw_quantum
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P))
    (S : ℕ → ℕ) (hS : Tendsto S atTop atTop)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    let e := bulkFieldEnsemble P MaterialType v
    (Tendsto (fun k => FiniteOperator.lift (fieldIsometry P MaterialType (S k))
      (sourceMatrix P MaterialType e.amplitude (S k) (N k))) atTop (𝓝 (density e.amplitude))) ∧
    (∀ A : K P MaterialType →L[ℂ] K P MaterialType, Tendsto (fun k =>
      FiniteOperator.readout (fieldIsometry P MaterialType (S k)) A
        (sourceMatrix P MaterialType e.amplitude (S k) (N k))) atTop (𝓝 (born e.amplitude A))) ∧
    Tendsto (fun k => sourceMass P MaterialType e.amplitude (S k) (N k)) atTop (𝓝 1) ∧
    Tendsto (fun k => FiniteOperator.lift (fieldIsometry P MaterialType (S k))
      (postMatrix P MaterialType e.amplitude w (S k) (N k))) atTop
        (𝓝 (density (targetAmplitude P MaterialType e.amplitude w))) ∧
    (∀ A : K P MaterialType →L[ℂ] K P MaterialType, Tendsto (fun k =>
      FiniteOperator.readout (fieldIsometry P MaterialType (S k)) A
        (postMatrix P MaterialType e.amplitude w (S k) (N k))) atTop
          (𝓝 (born (targetAmplitude P MaterialType e.amplitude w) A))) ∧
    Tendsto (fun k => postMass P MaterialType e.amplitude w (S k) (N k)) atTop
      (𝓝 (mass (targetAmplitude P MaterialType e.amplitude w))) := by
  dsimp only
  let e := bulkFieldEnsemble P MaterialType v
  have he : ∀ i, fieldBulk P MaterialType (e.amplitude i) = e.amplitude i :=
    fun i => bulkFieldEnsemble_supported P MaterialType v i
  let f := fun k => cutoff (fun i => fieldStage P MaterialType (S k) (e.amplitude i)) (N k)
  have hf (i : ℕ) : Tendsto (fun k => f k i) atTop (𝓝 (e.amplitude i)) := by
    apply cutoff_tendsto _ _ _ N hN i
    intro j
    simpa (config := {congrConsts := false}) only [Function.comp_def,he j] using (fieldStage_tendsto P MaterialType (e.amplitude j)).comp hS
  have hfd (k i : ℕ) : ‖f k i‖ ≤ ‖e.amplitude i‖ := by
    dsimp only [f,cutoff]
    split_ifs
    · exact fieldStage_contractive P MaterialType (S k) _
    · simpa (config := {congrConsts := false}) only [norm_zero] using norm_nonneg (e.amplitude i)
  have hinput := initial_energy_three_limits e.amplitude e.amplitude e.summable_energy f hf hfd
  let z := fun k => cutoff (postInput P MaterialType e.amplitude w (S k)) (N k)
  have hz (i : ℕ) : Tendsto (fun k => z k i) atTop
      (𝓝 (targetAmplitude P MaterialType e.amplitude w i)) :=
    cutoff_tendsto _ _ (fun j => (postInput_tendsto P MaterialType e.amplitude w he j).comp hS)
      N hN i
  have hzd (k i : ℕ) : ‖z k i‖ ≤ ‖e.amplitude i‖ := by
    dsimp only [z,cutoff]
    split_ifs
    · exact postInput_contractive P MaterialType e.amplitude w (S k) i
    · simpa (config := {congrConsts := false}) only [norm_zero] using norm_nonneg (e.amplitude i)
  have hpost := initial_energy_three_limits e.amplitude
    (targetAmplitude P MaterialType e.amplitude w) e.summable_energy z hz hzd
  simpa (config := {congrConsts := false}) only [sourceMatrix_lift,sourceMatrix_readout,sourceMass_actual,
    postMatrix_lift,postMatrix_readout,postMass_actual,e.mass_one,f,z] using
      And.intro hinput.1 (And.intro hinput.2.1 (And.intro hinput.2.2 hpost))

private theorem lift_scale (n : ℕ) (c : ℂ) (X : CMatrix (Source P MaterialType n) (Source P MaterialType n)) :
    FiniteOperator.lift (fieldIsometry P MaterialType n) (c • X) =
      c • FiniteOperator.lift (fieldIsometry P MaterialType n) X := by
  ext x
  simp (config := {congrConsts := false}) only [FiniteOperator.lift,FiniteOperator.matrixOperator,map_smul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply]

private theorem readout_scale (n : ℕ) (c : ℂ)
    (X : CMatrix (Source P MaterialType n) (Source P MaterialType n))
    (A : K P MaterialType →L[ℂ] K P MaterialType) :
    FiniteOperator.readout (fieldIsometry P MaterialType n) A (c • X) =
      c * FiniteOperator.readout (fieldIsometry P MaterialType n) A X := by
  simp (config := {congrConsts := false}) only [FiniteOperator.readout,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

/-- Full-K normalized input, normalized-ORIGINAL-input outcome, its probability,
and actual field return at the SUPPLIED SAME S and every independent N(k).
Bulk support is EARNED from the actual completed bulk embedding. -/
theorem same_stage_fullK_quantum
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P))
    (S : ℕ → ℕ) (hS : Tendsto S atTop atTop)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    let e := bulkFieldEnsemble P MaterialType v
    (∀ x : K P MaterialType, Tendsto (fun k => fieldStage P MaterialType (S k) x) atTop
      (𝓝 (fieldBulk P MaterialType x))) ∧
    (∀ᶠ k in atTop, 0 < sourceMass P MaterialType e.amplitude (S k) (N k) ∧
      probability P MaterialType e.amplitude w (S k) (N k) ∈ Icc (0 : ℝ) 1) ∧
    Tendsto (fun k => FiniteOperator.lift (fieldIsometry P MaterialType (S k))
      (normalizedSourceMatrix P MaterialType e.amplitude (S k) (N k))) atTop (𝓝 (density e.amplitude)) ∧
    (∀ A : K P MaterialType →L[ℂ] K P MaterialType, Tendsto (fun k =>
      FiniteOperator.readout (fieldIsometry P MaterialType (S k)) A
        (normalizedSourceMatrix P MaterialType e.amplitude (S k) (N k))) atTop (𝓝 (born e.amplitude A))) ∧
    Tendsto (fun k => FiniteOperator.lift (fieldIsometry P MaterialType (S k))
      (outcomeMatrix P MaterialType e.amplitude w (S k) (N k))) atTop
        (𝓝 (density (targetAmplitude P MaterialType e.amplitude w))) ∧
    (∀ A : K P MaterialType →L[ℂ] K P MaterialType, Tendsto (fun k =>
      FiniteOperator.readout (fieldIsometry P MaterialType (S k)) A
        (outcomeMatrix P MaterialType e.amplitude w (S k) (N k))) atTop
          (𝓝 (born (targetAmplitude P MaterialType e.amplitude w) A))) ∧
    Tendsto (fun k => probability P MaterialType e.amplitude w (S k) (N k)) atTop
      (𝓝 (mass (targetAmplitude P MaterialType e.amplitude w))) := by
  dsimp only
  let e := bulkFieldEnsemble P MaterialType v
  obtain ⟨hi,hib,hm,hp,hpb,hpm⟩ := same_stage_raw_quantum P MaterialType v w S hS N hN
  have hpositive : ∀ᶠ k in atTop, 0 < sourceMass P MaterialType e.amplitude (S k) (N k) :=
    hm.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hc : Tendsto (fun k => ((sourceMass P MaterialType e.amplitude (S k) (N k))⁻¹ : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
    simpa (config := {congrConsts := false}) only [Function.comp_def,Complex.ofReal_inv,inv_one,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto _).comp (hm.inv₀ (by norm_num : (1 : ℝ) ≠ 0))
  refine ⟨(fun x => (fieldStage_tendsto P MaterialType x).comp hS),?_,?_,?_,?_,?_,?_⟩
  · filter_upwards [hpositive] with k hk
    exact ⟨hk,probability_mem_Icc P MaterialType e.amplitude w (S k) (N k) hk⟩
  · simpa (config := {congrConsts := false}) only [normalizedSourceMatrix,lift_scale,one_smul] using hc.smul hi
  · intro A
    simpa (config := {congrConsts := false}) only [normalizedSourceMatrix,readout_scale,one_mul] using hc.mul (hib A)
  · simpa (config := {congrConsts := false}) only [outcomeMatrix,lift_scale,one_smul] using hc.smul hp
  · intro A
    simpa (config := {congrConsts := false}) only [outcomeMatrix,readout_scale,one_mul] using hc.mul (hpb A)
  · simpa (config := {congrConsts := false}) only [probability,div_one] using hpm.div hm (by norm_num : (1 : ℝ) ≠ 0)

/-- Positive-outcome companion on EXACTLY the supplied S(k),N(k).
Finite trace-one posterior meaning and Bayes identity are earned only on the
positive tail. This does not normalize a zero-probability outcome. -/
theorem same_stage_positive_posterior
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P))
    (S : ℕ → ℕ) (hS : Tendsto S atTop atTop)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hp : 0 < mass (targetAmplitude P MaterialType (bulkFieldEnsemble P MaterialType v).amplitude w)) :
    let e := bulkFieldEnsemble P MaterialType v
    (∀ᶠ k in atTop, 0 < sourceMass P MaterialType e.amplitude (S k) (N k) ∧
      0 < postMass P MaterialType e.amplitude w (S k) (N k)) ∧
    Tendsto (fun k => FiniteOperator.lift (fieldIsometry P MaterialType (S k))
      (normalizedSourceMatrix P MaterialType (postInput P MaterialType e.amplitude w (S k))
        (S k) (N k))) atTop
      (𝓝 (((mass (targetAmplitude P MaterialType e.amplitude w))⁻¹ : ℂ) •
        density (targetAmplitude P MaterialType e.amplitude w))) ∧
    (∀ A : K P MaterialType →L[ℂ] K P MaterialType, Tendsto (fun k =>
      FiniteOperator.readout (fieldIsometry P MaterialType (S k)) A
        (normalizedSourceMatrix P MaterialType (postInput P MaterialType e.amplitude w (S k))
          (S k) (N k))) atTop
      (𝓝 (((mass (targetAmplitude P MaterialType e.amplitude w))⁻¹ : ℂ) *
        born (targetAmplitude P MaterialType e.amplitude w) A))) ∧
    (∀ k (_hm : 0 < sourceMass P MaterialType e.amplitude (S k) (N k))
      (hpk : 0 < postMass P MaterialType e.amplitude w (S k) (N k)),
      (posterior P MaterialType e.amplitude w (S k) (N k) hpk).matrix =
        ((probability P MaterialType e.amplitude w (S k) (N k))⁻¹ : ℂ) •
          outcomeMatrix P MaterialType e.amplitude w (S k) (N k)) := by
  dsimp only
  let e := bulkFieldEnsemble P MaterialType v
  obtain ⟨hi,hib,hm,hpost,hpostb,hpm⟩ := same_stage_raw_quantum P MaterialType v w S hS N hN
  have hmpos := hm.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hppos := hpm.eventually (Ioi_mem_nhds hp)
  have hc : Tendsto (fun k => ((postMass P MaterialType e.amplitude w (S k) (N k))⁻¹ : ℂ))
      atTop (𝓝 (((mass (targetAmplitude P MaterialType e.amplitude w))⁻¹ : ℂ))) := by
    simpa (config := {congrConsts := false}) only [Function.comp_def,Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto _).comp (hpm.inv₀ hp.ne')
  refine ⟨hmpos.and hppos,?_,?_,?_⟩
  · simpa (config := {congrConsts := false}) only [normalizedSourceMatrix,postMass,postMatrix,lift_scale] using hc.smul hpost
  · intro A
    simpa (config := {congrConsts := false}) only [normalizedSourceMatrix,postMass,postMatrix,readout_scale] using hc.mul (hpostb A)
  · intro k hmk hpk
    exact posterior_bayes P MaterialType e.amplitude w (S k) (N k) hmk hpk

/-- Zero-outcome companion: unnormalized ORIGINAL-input outcome and readouts
vanish. No normalized posterior convergence is asserted at probability zero. -/
theorem same_stage_zero_outcome
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P))
    (S : ℕ → ℕ) (hS : Tendsto S atTop atTop)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hp : mass (targetAmplitude P MaterialType (bulkFieldEnsemble P MaterialType v).amplitude w) = 0) :
    let e := bulkFieldEnsemble P MaterialType v
    Tendsto (fun k => FiniteOperator.lift (fieldIsometry P MaterialType (S k))
      (outcomeMatrix P MaterialType e.amplitude w (S k) (N k))) atTop (𝓝 0) ∧
    (∀ A : K P MaterialType →L[ℂ] K P MaterialType, Tendsto (fun k =>
      FiniteOperator.readout (fieldIsometry P MaterialType (S k)) A
        (outcomeMatrix P MaterialType e.amplitude w (S k) (N k))) atTop (𝓝 0)) ∧
    Tendsto (fun k => probability P MaterialType e.amplitude w (S k) (N k)) atTop (𝓝 0) := by
  dsimp only
  let e := bulkFieldEnsemble P MaterialType v
  have hp0 : mass (targetAmplitude P MaterialType e.amplitude w) = 0 := hp
  have hs := target_summable P MaterialType e w
  have hd : density (targetAmplitude P MaterialType e.amplitude w) = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa (config := {congrConsts := false}) only [hp0] using density_norm_le_mass _ hs
  have hb (A : K P MaterialType →L[ℂ] K P MaterialType) :
      born (targetAmplitude P MaterialType e.amplitude w) A = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa (config := {congrConsts := false}) only [hp0,mul_zero] using born_norm_le _ hs A
  obtain ⟨hfield,hpos,hinput,hinputb,hout,houtb,hprob⟩ :=
    same_stage_fullK_quantum P MaterialType v w S hS N hN
  dsimp only [e] at hd hb
  simpa (config := {congrConsts := false}) only [hd,hb,hp] using And.intro hout (And.intro houtb hprob)

/-- Explicit OUTPUT predicate for the earned full-K field/source/outcome
limits. No theorem below takes this predicate or any of its limits as INPUT. -/
def FullKReadoutReturn (v : Ensemble (BulkField P MaterialType))
    (w : List (Letter P)) (S N : ℕ → ℕ) : Prop :=
  let e := bulkFieldEnsemble P MaterialType v
  (∀ x : K P MaterialType, Tendsto (fun k => fieldStage P MaterialType (S k) x) atTop
    (𝓝 (fieldBulk P MaterialType x))) ∧
  (∀ᶠ k in atTop, 0 < sourceMass P MaterialType e.amplitude (S k) (N k) ∧
    probability P MaterialType e.amplitude w (S k) (N k) ∈ Icc (0 : ℝ) 1) ∧
  Tendsto (fun k => FiniteOperator.lift (fieldIsometry P MaterialType (S k))
    (normalizedSourceMatrix P MaterialType e.amplitude (S k) (N k))) atTop (𝓝 (density e.amplitude)) ∧
  (∀ A : K P MaterialType →L[ℂ] K P MaterialType, Tendsto (fun k =>
    FiniteOperator.readout (fieldIsometry P MaterialType (S k)) A
      (normalizedSourceMatrix P MaterialType e.amplitude (S k) (N k))) atTop (𝓝 (born e.amplitude A))) ∧
  Tendsto (fun k => FiniteOperator.lift (fieldIsometry P MaterialType (S k))
    (outcomeMatrix P MaterialType e.amplitude w (S k) (N k))) atTop
      (𝓝 (density (targetAmplitude P MaterialType e.amplitude w))) ∧
  (∀ A : K P MaterialType →L[ℂ] K P MaterialType, Tendsto (fun k =>
    FiniteOperator.readout (fieldIsometry P MaterialType (S k)) A
      (outcomeMatrix P MaterialType e.amplitude w (S k) (N k))) atTop
        (𝓝 (born (targetAmplitude P MaterialType e.amplitude w) A))) ∧
  Tendsto (fun k => probability P MaterialType e.amplitude w (S k) (N k)) atTop
    (𝓝 (mass (targetAmplitude P MaterialType e.amplitude w)))

/-- Positive posterior OUTPUT predicate; its finite matrices are actual
trace-one Density values only under the earned positive-tail hypotheses. -/
def PositivePosteriorReturn (v : Ensemble (BulkField P MaterialType))
    (w : List (Letter P)) (S N : ℕ → ℕ) : Prop :=
  let e := bulkFieldEnsemble P MaterialType v
  (∀ᶠ k in atTop, 0 < sourceMass P MaterialType e.amplitude (S k) (N k) ∧
    0 < postMass P MaterialType e.amplitude w (S k) (N k)) ∧
  Tendsto (fun k => FiniteOperator.lift (fieldIsometry P MaterialType (S k))
    (normalizedSourceMatrix P MaterialType (postInput P MaterialType e.amplitude w (S k))
      (S k) (N k))) atTop
    (𝓝 (((mass (targetAmplitude P MaterialType e.amplitude w))⁻¹ : ℂ) •
      density (targetAmplitude P MaterialType e.amplitude w))) ∧
  (∀ A : K P MaterialType →L[ℂ] K P MaterialType, Tendsto (fun k =>
    FiniteOperator.readout (fieldIsometry P MaterialType (S k)) A
      (normalizedSourceMatrix P MaterialType (postInput P MaterialType e.amplitude w (S k))
        (S k) (N k))) atTop
    (𝓝 (((mass (targetAmplitude P MaterialType e.amplitude w))⁻¹ : ℂ) *
      born (targetAmplitude P MaterialType e.amplitude w) A))) ∧
  (∀ k (_hm : 0 < sourceMass P MaterialType e.amplitude (S k) (N k))
    (hp : 0 < postMass P MaterialType e.amplitude w (S k) (N k)),
    (posterior P MaterialType e.amplitude w (S k) (N k) hp).matrix =
      ((probability P MaterialType e.amplitude w (S k) (N k))⁻¹ : ℂ) •
        outcomeMatrix P MaterialType e.amplitude w (S k) (N k))

def ZeroOutcomeReturn (v : Ensemble (BulkField P MaterialType))
    (w : List (Letter P)) (S N : ℕ → ℕ) : Prop :=
  let e := bulkFieldEnsemble P MaterialType v
  Tendsto (fun k => FiniteOperator.lift (fieldIsometry P MaterialType (S k))
    (outcomeMatrix P MaterialType e.amplitude w (S k) (N k))) atTop (𝓝 0) ∧
  (∀ A : K P MaterialType →L[ℂ] K P MaterialType, Tendsto (fun k =>
    FiniteOperator.readout (fieldIsometry P MaterialType (S k)) A
      (outcomeMatrix P MaterialType e.amplitude w (S k) (N k))) atTop (𝓝 0)) ∧
  Tendsto (fun k => probability P MaterialType e.amplitude w (S k) (N k)) atTop (𝓝 0)

/-- Exact ORIGINAL finite-word update survives the SAME joint stage, keeping
all labels and both ordered material registers. No regional reduction is inferred. -/
theorem same_stage_original_outcome_update
    (v : Ensemble (BulkField P MaterialType)) (w : List (Letter P)) (S N : ℕ → ℕ) (k : ℕ) :
    let e := bulkFieldEnsemble P MaterialType v
    outcomeMatrix P MaterialType e.amplitude w (S k) (N k) =
      sourceWordMatrix P MaterialType (S k) w *
        normalizedSourceMatrix P MaterialType e.amplitude (S k) (N k) *
          (sourceWordMatrix P MaterialType (S k) w).conjTranspose :=
  outcomeMatrix_actual_update P MaterialType (bulkFieldEnsemble P MaterialType v).amplitude
    w (S k) (N k)

end SixBirdsQGGR.Continuum.C2SamplerReadout
