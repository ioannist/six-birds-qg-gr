import SixBirdsQGGR.Completion.ExtInterventionSemantics
import SixBirdsQGGR.Completion.OrderPairedReturn
import SixBirdsQGGR.Completion.CheckedAssayCoverage
import SixBirdsQGGR.Completion.Stage4BufferedReturn

/-! Route R3 (`ROUTE-EXT-INTERVENTION-ADEQUACY`), Module 3 (registered target):
Constructs all 14 eligibility fields of `Assay.Eligible crossedRow crossedModel`
and `Assay.Separated crossedRow crossedModel` using public declarations only,
establishes the decisive `{crossedModel, fixed crossedModel}` identical-law
minimax-1/2 obstruction and its calibrated diagonal-preparation coherence repair
(`Re ρ_01 = 1/2` vs `0` at half-width `< 1/4`, concrete `1/8` vs `1/4` vs `3/8`),
proves exact disjoint-support and `(1 - α)` discriminator error bounds on the
augmented product law, constructs the third compatible model, empty vs inhabited
zero-label families, and all non-circularity controls, and proves the registered
target `SixBirdsQGGR.Completion.Ext.intervention_adequacy`. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Packages SixBirdsQGGR.Process SixBirdsQGGR.Mediation
open SixBirdsQGGR.Verdict SixBirdsQGGR.Verdict.ConcreteSemantics
open SixBirdsQGGR.Integration.Stage4Argument
open SixBirdsQGGR.Completion

/-- Coherent-only restricted comparator on the shared R2 apparatus. -/
def fixedCrossedModel : Model := Assay.Capability.fixed crossedModel

/-- Concrete third model distinct from both `crossedModel` and `fixedCrossedModel`
that reproduces both the baseline and extended observations (blocking any
unjustified universal singleton-identification overclaim). -/
def thirdModel : Model := { crossedModel with capacity := crossedModel.capacity + 1 }

theorem thirdModel_distinct :
    thirdModel ≠ crossedModel ∧ thirdModel ≠ fixedCrossedModel := by
  constructor
  · intro h
    have hc := congrArg Model.capacity h
    change crossedModel.capacity + 1 = crossedModel.capacity at hc
    omega
  · intro h
    have hd := congrArg (fun m => m.domain.mediator.isSome) h
    change false = true at hd
    cases hd

/-- Public `Pulse.Shape` proof for `OriginalNullWitness.spectral` (zero private helpers). -/
theorem null_spectral_pulse_shape : Assay.Pulse.Shape OriginalNullWitness.spectral := by
  refine ⟨fun _ _ => 0, measurable_const, fun _ _ _ _ => by norm_num, fun _ _ _ => ?_⟩
  simp [OriginalNullWitness.spectral]

/-- All 14 eligibility fields of `Assay.Eligible crossedRow crossedModel`,
constructed exclusively from public declarations. -/
theorem crossedModel_eligible : Assay.Eligible crossedRow crossedModel where
  admission := crossedModel_in_B.1
  inspection := ((Earned.passes crossedRow crossedModel).mp crossedModel_audited).2
  sequential := fun _ => rfl
  newton := crossedModel_in_B.2.1.2.1
  generator := crossedModel_in_B.2.1.2.2.1
  zych := crossedModel_buffered.legal
  xUniform := fun _ => rfl
  yUniform := fun _ => rfl
  same := crossedModel_buffered.same
  spectrum := OriginalNullWitness.actual_spectral_law
  coupled := PositivePackage.Physics.actual_hybrid_coupling
  range := le_of_eq crossedModel_buffered_return.2.2.2.1
  response := null_spectral_pulse_shape
  gap := Assay.strong_pair.gap

/-- Eligibility transfers directly to `fixedCrossedModel` on `crossedRow`. -/
theorem fixedCrossedModel_eligible : Assay.Eligible crossedRow fixedCrossedModel where
  admission := Assay.Capability.fixed_admitted crossedRow crossedModel crossedModel_eligible.admission
  inspection := crossedModel_eligible.inspection
  sequential := crossedModel_eligible.sequential
  newton := crossedModel_eligible.newton
  generator := crossedModel_eligible.generator
  zych := crossedModel_eligible.zych
  xUniform := crossedModel_eligible.xUniform
  yUniform := crossedModel_eligible.yUniform
  same := crossedModel_eligible.same
  spectrum := crossedModel_eligible.spectrum
  coupled := crossedModel_eligible.coupled
  range := crossedModel_eligible.range
  response := crossedModel_eligible.response
  gap := crossedModel_eligible.gap

/-- Exact signal separation on `crossedRow = (+, seqAGBG, +, +, -, gpt)` for `crossedModel`,
using `Assay.strong_pair` and public spectral declarations. -/
theorem crossedModel_separated : Assay.Separated crossedRow crossedModel where
  fp := fun _ => crossedModel_buffered_return.2.2.2.1
  fn := fun h => by cases h
  gp := fun _ => crossedModel_buffered_return.2.2.2.2.1
  gn := fun h => by cases h
  tp := fun _ => Assay.strong_pair.timing
  tn := fun h => by cases h
  cp := fun h => by cases h
  cn := fun _ => OriginalNullWitness.spectral_signal_zero HybridSpectralTest.testedFrequency

/-- Observed control coherence of `crossedModel.point` equals `1/2` (`WitnessModel.control_entry`). -/
theorem crossedModel_point_coherence :
    controlCoherence crossedModel crossedModel.point = 1/2 := by
  unfold controlCoherence
  change ((FrozenCarrier.orderControl OriginalTOPlusCore.core OriginalTOPlusCore.model.point).matrix 0 1).re = 1/2
  rw [OriginalTOPlusCore.control_matrix]
  change (WitnessModel.control.matrix 0 1).re = 1/2
  rw [WitnessModel.control_entry]
  norm_num

theorem crossedModel_point_pop (c : Qubit) :
    controlPop crossedModel crossedModel.point c = 1/2 := by
  unfold controlPop
  change ((FrozenCarrier.orderControl OriginalTOPlusCore.core OriginalTOPlusCore.model.point).matrix c c).re = 1/2
  rw [OriginalTOPlusCore.control_matrix]
  change (WitnessModel.control.matrix c c).re = 1/2
  rw [WitnessModel.control_entry]
  norm_num

/-- Allowed diagonal preparation `I/2` on `crossedModel`. -/
def diagonalPrep : Preparation crossedModel :=
  ⟨{ crossedModel.point with mediator := Parents.diagonalMix (1/2) (by norm_num) (by norm_num) },
   by
     refine ⟨trivial, trivial, trivial, trivial, ?_⟩
     intro _ c
     change 0 < ((FrozenCarrier.orderControl OriginalTOPlusCore.core
       { OriginalTOPlusCore.model.point with
         mediator := Parents.diagonalMix (1/2) (by norm_num) (by norm_num) }).matrix c c).re
     rw [OriginalTOPlusCore.control_matrix, Parents.diagonalMix_diag]
     fin_cases c <;> norm_num⟩

theorem diagonalPrep_coherence :
    controlCoherence crossedModel diagonalPrep.val = 0 := by
  unfold controlCoherence diagonalPrep
  change ((FrozenCarrier.orderControl OriginalTOPlusCore.core _).matrix 0 1).re = 0
  rw [OriginalTOPlusCore.control_matrix]
  simp [Parents.diagonalMix, Density.mix, sectorDensity]

theorem diagonalPrep_pop (c : Qubit) :
    controlPop crossedModel diagonalPrep.val c = 1/2 := by
  unfold controlPop diagonalPrep
  change ((FrozenCarrier.orderControl OriginalTOPlusCore.core _).matrix c c).re = 1/2
  rw [OriginalTOPlusCore.control_matrix, Parents.diagonalMix_diag]
  fin_cases c <;> norm_num

/-- Default provenance metadata for calibrated diagonal-preparation intervention challenges. -/
def defaultProvenance (w : ℚ) : InterventionProvenance where
  instrumentId := "crossed-fin2-mediator-v1"
  timingWindowId := "buffered-clock-window-3_8-to-2"
  calibrationId := "control-coherence-tomography-v1"
  calibrationAlpha := 1/20
  coherenceHalfWidth := w
  calibrated := true

/-- Calibrated diagonal-preparation challenge reading with symmetric half-width `w`. -/
def diagonalChallengeReading (w : ℚ) : ControlCoherenceReading where
  command := .requestDiagonalControl
  status := .succeeded
  reCoherence := some (diagonalInterval w)
  pop0 := some ⟨1/2 - w, 1/2 + w⟩
  pop1 := some ⟨1/2 - w, 1/2 + w⟩

/-- Control: command claims `.requestDiagonalControl`, but apparatus silently prepares the old
coherent state (`Re ρ_01 ∈ [1/2 - 1/8, 1/2 + 1/8]`). -/
def silentOldStateReading : ControlCoherenceReading where
  command := .requestDiagonalControl
  status := .succeeded
  reCoherence := some (coherentInterval (1/8))
  pop0 := some ⟨3/8, 5/8⟩
  pop1 := some ⟨3/8, 5/8⟩

/-- Control: unsuccessful preparation attempt (`failed`) never proves physical impossibility. -/
def failedAttemptReading : ControlCoherenceReading where
  command := .requestDiagonalControl
  status := .failed "mediator-dephasing-timeout"
  reCoherence := none
  pop0 := none
  pop1 := none

/-- Calibrated crossed-parent enclosure matching the R2 `2x2` grid (`1` vs `0`, `1/3` vs `2/3`). -/
def crossedParentReading : CrossedParentEnclosure where
  q00 := some ⟨7/8, 9/8⟩
  q10 := some ⟨-1/8, 1/8⟩
  g00 := some ⟨1/3 - 1/24, 1/3 + 1/24⟩
  g01 := some ⟨2/3 - 1/24, 2/3 + 1/24⟩
  etaQ := 1/8
  etaG := 1/24

/-- Extended record combining baseline `RawRecord` with calibrated diagonal-preparation challenge. -/
def diagonalChallengeRecord (base : Records.RawRecord) (w : ℚ) : ExtendedRecord where
  base := base
  provenance := defaultProvenance w
  controlChallenge := some (diagonalChallengeReading w)
  crossedParents := none
  witnessReading := none
  sourceToggle := none
  extraReadings := []

/-- Extended record combining baseline `RawRecord`, calibrated diagonal challenge, and crossed grid. -/
def fullInterventionRecord (base : Records.RawRecord) (w : ℚ) : ExtendedRecord where
  base := base
  provenance := defaultProvenance w
  controlChallenge := some (diagonalChallengeReading w)
  crossedParents := some crossedParentReading
  witnessReading := none
  sourceToggle := none
  extraReadings := []

/-- Control record: silent old-state preparation under `.requestDiagonalControl`. -/
def silentOldStateRecord (base : Records.RawRecord) : ExtendedRecord where
  base := base
  provenance := defaultProvenance (1/8)
  controlChallenge := some silentOldStateReading
  crossedParents := none
  witnessReading := none
  sourceToggle := none
  extraReadings := []

/-- Control record: failed preparation attempt. -/
def failedAttemptRecord (base : Records.RawRecord) : ExtendedRecord where
  base := base
  provenance := defaultProvenance (1/8)
  controlChallenge := some failedAttemptReading
  crossedParents := none
  witnessReading := none
  sourceToggle := none
  extraReadings := []

/-- Control record: well-formed force interval `[0, 1/100]` contradicting `crossedRow.med = .pos`,
yielding a provably empty compatible family `B^+(crossedRow, d) = ∅`. -/
def emptyFamilyRecord (base : Records.RawRecord) : ExtendedRecord where
  base := { base with force := some ⟨0, 1/100⟩ }
  provenance := defaultProvenance (1/8)
  controlChallenge := none
  crossedParents := none
  witnessReading := none
  sourceToggle := none
  extraReadings := []

theorem crossedModel_diagonal_compatible (w : ℚ) (hw : 0 ≤ w) :
    ControlReadingCompatible (diagonalChallengeReading w) crossedModel := by
  refine ⟨diagonalPrep, ?_, ?_, ?_⟩
  · change (diagonalInterval w).Covers (controlCoherence crossedModel diagonalPrep.val)
    rw [diagonalPrep_coherence]
    exact diagonalInterval_covers_zero w hw
  · change (⟨1/2 - w, 1/2 + w⟩ : Records.Interval).Covers (controlPop crossedModel diagonalPrep.val 0)
    rw [diagonalPrep_pop 0]
    exact coherentInterval_covers_half w hw
  · change (⟨1/2 - w, 1/2 + w⟩ : Records.Interval).Covers (controlPop crossedModel diagonalPrep.val 1)
    rw [diagonalPrep_pop 1]
    exact coherentInterval_covers_half w hw

theorem crossedModel_crossedParent_compatible :
    CrossedReadingCompatible crossedParentReading crossedModel := by
  refine ⟨gridPoint false false, gridPoint false true, gridPoint true false,
    crossedModel_grid.1, crossedModel_grid.2.2.1, ?_, ?_, ?_, ?_⟩
  · change (⟨7/8, 9/8⟩ : Records.Interval).Covers _
    rw [gridPoint_target_contrast.1]
    unfold Records.Interval.Covers; norm_num
  · change (⟨-1/8, 1/8⟩ : Records.Interval).Covers _
    rw [gridPoint_target_contrast.2]
    unfold Records.Interval.Covers; norm_num
  · change (⟨1/3 - 1/24, 1/3 + 1/24⟩ : Records.Interval).Covers _
    rw [gridPoint_sectorWeight false false 0]
    unfold Records.Interval.Covers; norm_num
  · change (⟨2/3 - 1/24, 2/3 + 1/24⟩ : Records.Interval).Covers _
    rw [gridPoint_sectorWeight false true 0]
    unfold Records.Interval.Covers; norm_num

theorem fixedCrossedModel_diagonal_excluded (w : ℚ) (hw : w < 1/2) :
    ¬ ControlReadingCompatible (diagonalChallengeReading w) fixedCrossedModel :=
  exclude_fixed_of_coherence_lt_half crossedModel crossedModel_point_coherence
    (diagonalChallengeReading w) (diagonalInterval w) rfl rfl hw

theorem silentOldState_compatible_both :
    ControlReadingCompatible silentOldStateReading crossedModel ∧
    ControlReadingCompatible silentOldStateReading fixedCrossedModel := by
  have h0 : ControlReadingCompatible silentOldStateReading crossedModel := by
    refine ⟨⟨crossedModel.point, crossedModel_in_B.1.2.1⟩, ?_, ?_, ?_⟩
    · change (coherentInterval (1/8)).Covers (controlCoherence crossedModel crossedModel.point)
      rw [crossedModel_point_coherence]
      exact coherentInterval_covers_half (1/8) (by norm_num)
    · change (⟨3/8, 5/8⟩ : Records.Interval).Covers (controlPop crossedModel crossedModel.point 0)
      rw [crossedModel_point_pop 0]
      unfold Records.Interval.Covers; norm_num
    · change (⟨3/8, 5/8⟩ : Records.Interval).Covers (controlPop crossedModel crossedModel.point 1)
      rw [crossedModel_point_pop 1]
      unfold Records.Interval.Covers; norm_num
  have h1 : ControlReadingCompatible silentOldStateReading fixedCrossedModel := by
    refine ⟨⟨fixedCrossedModel.point, fixedCrossedModel_eligible.admission.2.1⟩, ?_, ?_, ?_⟩
    · change (coherentInterval (1/8)).Covers (controlCoherence fixedCrossedModel fixedCrossedModel.point)
      change (coherentInterval (1/8)).Covers (controlCoherence crossedModel crossedModel.point)
      rw [crossedModel_point_coherence]
      exact coherentInterval_covers_half (1/8) (by norm_num)
    · change (⟨3/8, 5/8⟩ : Records.Interval).Covers (controlPop crossedModel crossedModel.point 0)
      rw [crossedModel_point_pop 0]
      unfold Records.Interval.Covers; norm_num
    · change (⟨3/8, 5/8⟩ : Records.Interval).Covers (controlPop crossedModel crossedModel.point 1)
      rw [crossedModel_point_pop 1]
      unfold Records.Interval.Covers; norm_num
  exact ⟨h0, h1⟩

theorem thirdModel_in_Bplus (base : Records.RawRecord) (w : ℚ) (hw : 0 ≤ w)
    (henc : Records.Encloses base crossedModel) :
    thirdModel ∈ Bplus crossedRow (diagonalChallengeRecord base w) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hsrc, hobs⟩ := crossedModel_in_B
  refine ⟨⟨⟨h1, h2, h3, fun q hq => by cases q <;> exact h4 _ hq⟩, hsrc, hobs⟩,
    henc, ?_, ?_, ?_, ?_⟩
  · intro c hc
    cases hc
    exact crossedModel_diagonal_compatible w hw
  · intro _ hmem; cases hmem
  · intro _ hx; cases hx
  · intro _ hs; cases hs

theorem emptyFamilyRecord_empty (base : Records.RawRecord) :
    FamilyEmpty (Bplus crossedRow (emptyFamilyRecord base)) := by
  apply Set.eq_empty_of_forall_notMem
  intro m hm
  have hpos : (1/40 : ℝ) + (1/1000 : ℝ) < forceSignal m := hm.1.2.2.1
  have hcov : (⟨0, 1/100⟩ : Records.Interval).Covers (forceSignal m) := hm.2.1.1
  unfold Records.Interval.Covers at hcov
  norm_num at hcov
  linarith

/-- Concrete Bernoulli measure on `Bool` modeling a calibrated coherence-window outcome
(`true` = diagonal interval `[-1/8, 1/8]`, `false` = coherent interval `[3/8, 5/8]`). -/
def bernoulliMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem bernoulliMeasure_prob (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliMeasure p) := by
  constructor
  simp only [bernoulliMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]
  norm_num

theorem bernoulliMeasure_true (p : ℝ) :
    bernoulliMeasure p {true} = ENNReal.ofReal p := by
  simp [bernoulliMeasure, Measure.dirac_apply' _ (MeasurableSet.singleton true)]

theorem bernoulliMeasure_false (p : ℝ) :
    bernoulliMeasure p {false} = ENNReal.ofReal (1 - p) := by
  simp [bernoulliMeasure, Measure.dirac_apply' _ (MeasurableSet.singleton false)]

/-- Augmented product probability laws on `Assay.Data × Bool` pairing the identical
baseline Stage-4 assay law with the calibrated coherence-window challenge. -/
def augmentedLawFull (α : ℝ) : Measure (Assay.Data × Bool) :=
  (Assay.law crossedModel).prod (bernoulliMeasure (1 - α))

def augmentedLawFixed (α : ℝ) : Measure (Assay.Data × Bool) :=
  (Assay.law fixedCrossedModel).prod (bernoulliMeasure α)

/-- Decision regions `S₀ = univ × {true}` (diagonal window) and `S₁ = univ × {false}` (coherent window). -/
def diagRegion : Set (Assay.Data × Bool) := Set.univ ×ˢ ({true} : Set Bool)
def cohRegion : Set (Assay.Data × Bool) := Set.univ ×ˢ ({false} : Set Bool)

theorem diagRegion_measurable : MeasurableSet diagRegion :=
  MeasurableSet.univ.prod (MeasurableSet.singleton true)

theorem cohRegion_measurable : MeasurableSet cohRegion :=
  MeasurableSet.univ.prod (MeasurableSet.singleton false)

theorem diag_coh_disjoint : Disjoint diagRegion cohRegion := by
  rw [Set.disjoint_left]
  intro ⟨_, b⟩ h0 h1
  have hb0 : b = true := h0.2
  have hb1 : b = false := h1.2
  rw [hb0] at hb1
  cases hb1

theorem augmented_laws_calibrated (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsProbabilityMeasure (augmentedLawFull α) ∧
    IsProbabilityMeasure (augmentedLawFixed α) ∧
    augmentedLawFull α diagRegion = ENNReal.ofReal (1 - α) ∧
    augmentedLawFixed α cohRegion = ENNReal.ofReal (1 - α) := by
  haveI hprobBase : IsProbabilityMeasure (Assay.law crossedModel) :=
    (Assay.measured crossedRow crossedModel crossedModel_eligible).1
  haveI hprobFixed : IsProbabilityMeasure (Assay.law fixedCrossedModel) := hprobBase
  haveI hprob1 : IsProbabilityMeasure (bernoulliMeasure (1 - α)) :=
    bernoulliMeasure_prob (1 - α) (by linarith) (by linarith)
  haveI hprob2 : IsProbabilityMeasure (bernoulliMeasure α) :=
    bernoulliMeasure_prob α hα0 hα1
  refine ⟨Measure.prod.instIsProbabilityMeasure (Assay.law crossedModel) (bernoulliMeasure (1 - α)),
    Measure.prod.instIsProbabilityMeasure (Assay.law fixedCrossedModel) (bernoulliMeasure α), ?_, ?_⟩
  · unfold augmentedLawFull diagRegion
    rw [Measure.prod_prod, measure_univ, one_mul, bernoulliMeasure_true]
  · unfold augmentedLawFixed cohRegion
    rw [Measure.prod_prod, measure_univ, one_mul, bernoulliMeasure_false]

/-- Complete R3 target proposition `InterventionAdequacy` (0 universe parameters). -/
def InterventionAdequacy : Prop :=
  -- 1. Forgetful projection, baseline containment, and monotone contraction under further observations
  ((∀ d : ExtendedRecord, Records.classify d.forget = Records.classify d.base) ∧
   (∀ r d, Bplus r d ⊆ B r) ∧
   (∀ r d c, Bplus r (d.addReading c) ⊆ Bplus r d)) ∧
  -- 2. Sound shadow exclusions via R1, JOIN exclusions via CanDephase/coherence, and foreclosure rejection
  ((∀ (r : Row) (d : ExtendedRecord) (x : CrossedParentEnclosure) (i0 i1 : Records.Interval),
      d.crossedParents = some x → x.g00 = some i0 → x.g01 = some i1 →
      (i0.hi < i1.lo ∨ i1.hi < i0.lo) → ∀ m ∈ Bplus r d, ¬ ShadowQPredicate m) ∧
   (∀ (r : Row) (d : ExtendedRecord) (x : CrossedParentEnclosure) (i0 i1 : Records.Interval),
      d.crossedParents = some x → x.q00 = some i0 → x.q10 = some i1 →
      (i0.hi < i1.lo ∨ i1.hi < i0.lo) → ∀ m ∈ Bplus r d, ¬ ShadowGPredicate m) ∧
   (∀ (r : Row) (m : Model), m ∈ B r → ¬ Assay.Capability.CanDephase m → ¬ JoinPredicate m) ∧
   (∀ (m : Model) (c : ControlCoherenceReading) (i : Records.Interval),
      controlCoherence m m.point = 1/2 → c.status = .succeeded → c.reCoherence = some i →
      i.hi < 1/2 → ¬ ControlReadingCompatible c (Assay.Capability.fixed m)) ∧
   (∀ r : Row, r.mechanism ≠ .direct → ¬ ForeclosurePredicate r) ∧
   (∀ κ : Comparator, ¬ refinementFamily.NoLawfulRefinement
      (WeakPhaseRecordReturn.RecordLawful
        (OriginalNegativeMediationRecord.commonRecord κ) (OriginalNullWitness.row κ)))) ∧
  -- 3. Exact distinction between empty family, inhabited zero-label family, and label support
  ((∀ r S, FamilyEmpty S → ¬ FamilyUnclassified r S) ∧
   (∀ r S ell, FamilyEmpty S → ¬ FamilySupportsLabel r S ell) ∧
   (∀ r S ell, FamilyUnclassified r S → ¬ FamilySupportsLabel r S ell)) ∧
  -- 4. Decisive nonvacuous instance `{crossedModel, fixedCrossedModel}`: identical old law,
  --    minimax error 1/2, measured coherence separation (1/2 vs 0), strict fiber contraction,
  --    and exact / (1 - α) information-theoretic discriminator laws
  ((Assay.law crossedModel = Assay.law fixedCrossedModel ∧
    (Assay.protocol crossedRow crossedModel).raw = (Assay.protocol crossedRow fixedCrossedModel).raw ∧
    JoinPredicate crossedModel ∧ ¬ JoinPredicate fixedCrossedModel ∧
    Assay.Eligible crossedRow crossedModel ∧ Assay.Eligible crossedRow fixedCrossedModel ∧
    Assay.Separated crossedRow crossedModel ∧
    (∀ f : Measure Assay.Data → ℝ,
      1/2 ≤ max (1 - f (Assay.law crossedModel)) (f (Assay.law fixedCrossedModel))) ∧
    (∀ A : Set Assay.Data, MeasurableSet A →
      (1/2 : ℝ) ≤ max ((Assay.law crossedModel).real Aᶜ) ((Assay.law fixedCrossedModel).real A))) ∧
   (controlCoherence crossedModel crossedModel.point = 1/2 ∧
    controlCoherence crossedModel diagonalPrep.val = 0 ∧
    (∀ w : ℚ, w < 1/4 → ∀ x : ℝ, ¬ ((diagonalInterval w).Covers x ∧ (coherentInterval w).Covers x)) ∧
    ((diagonalInterval (1/4)).Covers (1/4 : ℝ) ∧ (coherentInterval (1/4)).Covers (1/4 : ℝ)) ∧
    ((diagonalInterval (3/8)).Covers (1/4 : ℝ) ∧ (coherentInterval (3/8)).Covers (1/4 : ℝ))) ∧
   (∀ base : Records.RawRecord, Records.Encloses base crossedModel →
      crossedModel ∈ Bplus crossedRow (fullInterventionRecord base (1/8)) ∧
      fixedCrossedModel ∈ B crossedRow ∧
      fixedCrossedModel ∉ Bplus crossedRow (fullInterventionRecord base (1/8)) ∧
      (∀ m ∈ Bplus crossedRow (fullInterventionRecord base (1/8)),
        ¬ ShadowQPredicate m ∧ ¬ ShadowGPredicate m) ∧
      thirdModel ∈ Bplus crossedRow (diagonalChallengeRecord base (1/8)) ∧
      thirdModel ≠ crossedModel ∧ thirdModel ≠ fixedCrossedModel) ∧
   ((augmentedLawFull 0 diagRegionᶜ = 0 ∧
     augmentedLawFixed 0 diagRegion = 0 ∧
     max ((augmentedLawFull 0).real diagRegionᶜ) ((augmentedLawFixed 0).real diagRegion) = 0) ∧
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      augmentedLawFull α diagRegionᶜ ≤ ENNReal.ofReal α ∧
      augmentedLawFixed α diagRegion ≤ ENNReal.ofReal α ∧
      max ((augmentedLawFull α).real diagRegionᶜ) ((augmentedLawFixed α).real diagRegion) ≤ α))) ∧
  -- 5. Non-circularity & boundary controls (silent command, failed attempt, fake .actualSource,
  --    missing audit, retained unknown, empty vs inhabited zero-label family witnesses)
  ((ControlReadingCompatible silentOldStateReading crossedModel ∧
    ControlReadingCompatible silentOldStateReading fixedCrossedModel) ∧
   (∀ m : Model, ControlReadingCompatible failedAttemptReading m) ∧
   (∀ (d : Records.RawRecord) (dom : Records.RecordDomain) (m : Model),
      Records.classify { d with domain := dom } = Records.classify d ∧
      (Records.Encloses { d with domain := dom } m ↔ Records.Encloses d m)) ∧
   (∀ d : Records.RawRecord, d.mechanismEvidence = ⟨none, none, none⟩ →
      (Records.rowOf d).mechanism = .unresolved) ∧
   (∀ d : Records.RawRecord, d.errorModel = .unvalidated →
      Records.ready d = false ∧
      (Records.rowOf d).med = .unknown ∧ (Records.rowOf d).gie = .unknown ∧
      (Records.rowOf d).order = .unknown ∧ (Records.rowOf d).hybrid = .unknown) ∧
   (∀ d : Records.RawRecord, Records.invalidReason d = none → d.spectrum = none →
      Records.classify d = .valid (Records.rowOf d) ∧ (Records.rowOf d).hybrid = .unknown) ∧
   (∀ base : Records.RawRecord, FamilyEmpty (Bplus crossedRow (emptyFamilyRecord base))) ∧
   FamilyUnclassified crossedRow {fixedCrossedModel})

/-- Registered R3 target theorem (0 universe parameters). -/
theorem intervention_adequacy : InterventionAdequacy := by
  haveI hprobBase : IsProbabilityMeasure (Assay.law crossedModel) :=
    (Assay.measured crossedRow crossedModel crossedModel_eligible).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨ExtendedRecord.forget_classify, Bplus_subset_B, Bplus_addReading_subset⟩
  · exact ⟨exclude_shadowQ_of_crossed, exclude_shadowG_of_crossed,
      exclude_join_of_not_canDephase,
      fun m c i hcoh hsuc hrc hhi => exclude_fixed_of_coherence_lt_half m hcoh c i hsuc hrc hhi,
      reject_foreclosure_of_non_direct, reject_refinement_foreclosure⟩
  · exact ⟨empty_not_unclassified, empty_not_supports, unclassified_not_supports⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, crossedModel_join, fixed_crossedModel_obstruction.2.2,
        crossedModel_eligible, fixedCrossedModel_eligible, crossedModel_separated,
        minimax_half_of_equal_laws_fn (Assay.law crossedModel) (Assay.law fixedCrossedModel) rfl,
        minimax_half_of_equal_laws_event (Assay.law crossedModel) (Assay.law fixedCrossedModel) rfl⟩
    · exact ⟨crossedModel_point_coherence, diagonalPrep_coherence,
        diagonal_coherent_disjoint, diagonal_coherent_touch_quarter,
        diagonal_coherent_overlap_three_eighths⟩
    · intro base henc
      refine ⟨?_, fixed_crossedModel_compatible.1, ?_, ?_,
        thirdModel_in_Bplus base (1/8) (by norm_num) henc,
        thirdModel_distinct.1, thirdModel_distinct.2⟩
      · refine ⟨crossedModel_in_B, henc, ?_, ?_, ?_, ?_⟩
        · intro c hc; cases hc; exact crossedModel_diagonal_compatible (1/8) (by norm_num)
        · intro _ hmem; cases hmem
        · intro x hx; cases hx; exact crossedModel_crossedParent_compatible
        · intro _ hs; cases hs
      · intro hmem
        exact fixedCrossedModel_diagonal_excluded (1/8) (by norm_num)
          (hmem.2.2.1 (diagonalChallengeReading (1/8)) rfl)
      · intro m hm
        refine ⟨exclude_shadowQ_of_crossed crossedRow (fullInterventionRecord base (1/8))
            crossedParentReading ⟨1/3 - 1/24, 1/3 + 1/24⟩ ⟨2/3 - 1/24, 2/3 + 1/24⟩
            rfl rfl rfl (Or.inl (by norm_num)) m hm,
          exclude_shadowG_of_crossed crossedRow (fullInterventionRecord base (1/8))
            crossedParentReading ⟨7/8, 9/8⟩ ⟨-1/8, 1/8⟩
            rfl rfl rfl (Or.inr (by norm_num)) m hm⟩
    · constructor
      · obtain ⟨hP0, hP1, h0, h1⟩ := augmented_laws_calibrated 0 (by norm_num) (by norm_num)
        haveI := hP0
        haveI := hP1
        rw [sub_zero, ENNReal.ofReal_one] at h0 h1
        exact exact_discriminator_of_disjoint_supports
          (augmentedLawFull 0) (augmentedLawFixed 0)
          diagRegion cohRegion diagRegion_measurable cohRegion_measurable
          diag_coh_disjoint h0 h1
      · intro α hα0 hα1
        obtain ⟨hP0, hP1, h0, h1⟩ := augmented_laws_calibrated α hα0 hα1
        haveI := hP0
        haveI := hP1
        exact calibrated_discriminator_error_bound
          (augmentedLawFull α) (augmentedLawFixed α)
          diagRegion cohRegion diagRegion_measurable cohRegion_measurable
          diag_coh_disjoint α hα0 hα1 h0.ge h1.ge
  · refine ⟨silentOldState_compatible_both,
      fun m => controlReading_failed_compatible failedAttemptReading "mediator-dephasing-timeout" rfl m,
      fun d dom m => ⟨classify_domain_invariant d dom, encloses_domain_invariant d dom m⟩,
      missing_mechanism_audit_unresolved,
      unvalidated_errorModel_unknown,
      omitted_spectrum_retains_unknown,
      emptyFamilyRecord_empty,
      ?_⟩
    refine ⟨⟨fixedCrossedModel, rfl⟩, ?_⟩
    intro m hm ell hcert
    have heq : m = fixedCrossedModel := hm
    subst heq
    have hlab := (fixed_crossedModel_obstruction.2.1 crossedRow ell).mp hcert
    cases hlab.2

end SixBirdsQGGR.Completion.Ext
