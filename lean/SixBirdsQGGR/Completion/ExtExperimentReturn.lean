import SixBirdsQGGR.Completion.ExtJointRegions

/-! Route R5 (`ROUTE-EXT-CALIBRATED-EXCLUSION-REGIONS`), Module 5 (Downstream Return):
Explicitly consumes:
- `SixBirdsQGGR.Verdict.Records.scalar_sound` (registered frozen consumer),
- `SixBirdsQGGR.Verdict.Records.temporal_sound`,
- `SixBirdsQGGR.Completion.Ext.calibrated_exclusion_regions` (R5 target),
- `SixBirdsQGGR.Completion.Ext.intervention_return` (R3),
- `SixBirdsQGGR.Completion.Ext.operational_frame_return` (R4), and
- `SixBirdsQGGR.Integration.Stage4Gate.stage4_no_question_settlement_on_frozen_table`
to deliver calibrated scalar and temporal threshold compatibility returns,
experiment-specific model-family rejection vs compatibility vs unresolved vs
semantic unclassified distinctions under R3/R4, error-margin propagation,
and explicit retention of the unchanged baseline `PHYSICAL_QUESTION: UNSETTLED`
no-question-settlement theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped BigOperators Classical

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Process SixBirdsQGGR.Mediation
open SixBirdsQGGR.Verdict SixBirdsQGGR.Verdict.ConcreteSemantics
open SixBirdsQGGR.Completion SixBirdsQGGR.Integration

/-- Calibrated rational temporal branch enclosure for `crossedModel`:
branch 0 encloses `mass = 1/2`, `|CHSH| = 2√2 ∈ [28/10, 29/10]`;
branch 1 encloses `mass = 1/2`, `|CHSH| = 0 ∈ [0, 0]`. -/
def calibratedCrossedBranches : Records.Temporal
  | 0 => ⟨⟨1 / 2, 1 / 2⟩, ⟨28 / 10, 29 / 10⟩⟩
  | 1 => ⟨⟨1 / 2, 1 / 2⟩, ⟨0, 0⟩⟩

theorem calibratedCrossedBranches_covers :
    Records.temporalCovers (some calibratedCrossedBranches) crossedModel := by
  intro z
  fin_cases z
  · have hbell := crossedModel_buffered_return.2.2.2.2.2 0
    refine ⟨?_, ?_⟩
    · change ((1 / 2 : ℚ) : ℝ) ≤ bellMass crossedModel crossedModel.point 0 ∧
        bellMass crossedModel crossedModel.point 0 ≤ ((1 / 2 : ℚ) : ℝ)
      rw [hbell.1]; norm_num
    · change ((28 / 10 : ℚ) : ℝ) ≤ |bellScore crossedModel crossedModel.point 0| ∧
        |bellScore crossedModel crossedModel.point 0| ≤ ((29 / 10 : ℚ) : ℝ)
      have hs0 : bellScore crossedModel crossedModel.point 0 = -2 * Real.sqrt 2 := by
        simpa using hbell.2
      rw [hs0]
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [abs_of_nonpos (by linarith)]
      constructor <;> norm_num <;> nlinarith
  · have hbell := crossedModel_buffered_return.2.2.2.2.2 1
    refine ⟨?_, ?_⟩
    · change ((1 / 2 : ℚ) : ℝ) ≤ bellMass crossedModel crossedModel.point 1 ∧
        bellMass crossedModel crossedModel.point 1 ≤ ((1 / 2 : ℚ) : ℝ)
      rw [hbell.1]; norm_num
    · change ((0 : ℚ) : ℝ) ≤ |bellScore crossedModel crossedModel.point 1| ∧
        |bellScore crossedModel crossedModel.point 1| ≤ ((0 : ℚ) : ℝ)
      have hs1 : bellScore crossedModel crossedModel.point 1 = 0 := by
        simpa using hbell.2
      rw [hs1]; norm_num

/-- Complete R5 downstream return proposition (0 universe parameters). -/
def ExperimentReturn : Prop :=
  -- 1. Direct scalar_sound returns on calibrated force, phase negativity, and environmental spectral bounds
  ((∀ i : Records.Interval, i.Covers (forceSignal crossedModel) →
      (1 / 40 + 1 / 1000 : ℚ) < i.lo →
      Records.scalar (some i) (1 / 40) (1 / 1000) = .pos ∧
      thresholdCompatible .pos (forceSignal crossedModel) (1 / 40 : ℚ) (1 / 1000 : ℚ)) ∧
   (∀ (p : HybridSpectralTest.EnvironmentalParameters) (i : Records.Interval),
      i.Covers (HybridSpectralTest.strainPSD p 100) →
      i.hi + 1 / (10 : ℚ) ^ 48 ≤ 1 / (10 : ℚ) ^ 46 →
      Records.scalar (some i) (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) = .neg ∧
      thresholdCompatible .neg (HybridSpectralTest.strainPSD p 100)
        (1 / (10 : ℚ) ^ 46 : ℚ) (1 / (10 : ℚ) ^ 48 : ℚ) ∧
      HybridSpectralTest.strainPSD p 100 ≤ (99 / (10 : ℚ) ^ 48 : ℝ)) ∧
   (∀ (mu mp : ℝ), 0 < mu → 0 < mp → 2 * mu < 100 →
      (99 / (10 : ℚ) ^ 48 : ℝ) <
        2 * Real.sqrt (envCoeffA 100 mu * envCoeffB 100 mu mp) →
      ∀ (p : HybridSpectralTest.EnvironmentalParameters) (i : Records.Interval),
        p.mu = mu → p.mp = mp →
        i.hi + 1 / (10 : ℚ) ^ 48 ≤ 1 / (10 : ℚ) ^ 46 →
        ¬ i.Covers (HybridSpectralTest.strainPSD p 100)) ∧
   (Records.scalar (some ⟨99 / (10 : ℚ) ^ 48, 99 / (10 : ℚ) ^ 48⟩)
      (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) = .neg ∧
    thresholdCompatible .neg ((99 / (10 : ℚ) ^ 48 : ℚ) : ℝ)
      (1 / (10 : ℚ) ^ 46 : ℚ) (1 / (10 : ℚ) ^ 48 : ℚ) ∧
    (∀ p : HybridSpectralTest.EnvironmentalParameters,
      HybridSpectralTest.strainPSD p HybridSpectralTest.testedFrequency = ((99 / (10 : ℚ) ^ 48 : ℚ) : ℝ) →
      ¬ HybridSpectralTest.belowSensitivity p))) ∧
  -- 2. Direct temporal_sound return on actual calibrated branch enclosures + depolarizing & mass controls
  ((Records.temporal true (some calibratedCrossedBranches) = .pos ∧
    temporalCompatible .pos crossedModel) ∧
   (∀ v : ℝ, 0 ≤ v →
      ((TemporalTest.branchSensitivity ≤ TemporalTest.mass (depolarizedBranch v) ∧
        2 < |TemporalTest.conditionalCHSH (depolarizedBranch v)| - TemporalTest.scoreError) ↔
       criticalVisibility < v)) ∧
   ¬ (TemporalTest.branchSensitivity ≤ TemporalTest.mass (depolarizedBranch criticalVisibility) ∧
        2 < |TemporalTest.conditionalCHSH (depolarizedBranch criticalVisibility)| - TemporalTest.scoreError) ∧
   (TemporalTest.mass subThresholdBranch = 99 / 10000 ∧
      ¬ TemporalTest.branchSensitivity ≤ TemporalTest.mass subThresholdBranch)) ∧
  -- 3. Complete R5 calibrated exclusion regions (all 16 controls, compatible/rejected/unresolved/unclassified & decoupling)
  CalibratedExclusionRegions ∧
  -- 4. R3 & R4 integration: model-family rejection vs semantic interpretation, error-margin propagation & fences
  ((∀ r S, FamilyEmpty S → ¬ FamilyUnclassified r S) ∧
   (∀ r S ell, FamilyEmpty S → ¬ FamilySupportsLabel r S ell) ∧
   (∀ r S ell, FamilyUnclassified r S → ¬ FamilySupportsLabel r S ell) ∧
   (∀ ω ∈ (Assay.protocol crossedRow crossedModel).Acquired crossedRow Adequacy.uniformResolution,
      let rawω := (Assay.protocol crossedRow crossedModel).raw ω
      let extω := fullInterventionRecord rawω (1 / 8)
      (∀ m ∈ preregisteredPair, m ∈ Bplus crossedRow extω ↔ m = crossedModel) ∧
      FamilySupportsLabel crossedRow (Bplus crossedRow extω ∩ preregisteredPair) .join ∧
      FamilyUnclassified crossedRow {fixedCrossedModel}) ∧
   (∀ (Δ_phys Δ_N e_disc e_model e_cal : ℝ),
      |Δ_phys - Δ_N| ≤ e_disc + e_model + e_cal →
      e_disc + e_model + e_cal < |Δ_N| →
      0 < |Δ_phys| ∧ Δ_phys ≠ 0) ∧
   (∀ Δ_phys : ℝ, |Δ_phys - (1 / 2 : ℝ)| ≤ (1 / 8 : ℝ) + 1 / 8 + 1 / 16 →
      (3 / 16 : ℝ) ≤ Δ_phys ∧ 0 < Δ_phys) ∧
   (∃ Δ_phys : ℝ, |Δ_phys - (1 / 2 : ℝ)| ≤ (1 / 4 : ℝ) + 3 / 16 + 1 / 16 ∧ Δ_phys = 0)) ∧
  -- 5. Unchanged baseline no-question-settlement theorem (`PHYSICAL_QUESTION: UNSETTLED`)
  ((∀ (r : Row) (ell : Label), semantics.report r ≠ .conclusive ell) ∧
   (∀ (i : Verdict.Adequacy.ProtocolId) (ω : (Verdict.Adequacy.protocolOf i).Outcome),
      ((Verdict.Adequacy.protocolOf i).raw ω).domain ≠ .actualSource) ∧
   (∀ (i : Verdict.Adequacy.ProtocolId) (ω : (Verdict.Adequacy.empiricalProtocol i).Outcome),
      ((Verdict.Adequacy.empiricalProtocol i).raw ω).domain ≠ .actualSource) ∧
   (relabeledSyntheticAudit.raw.domain = .actualSource ∧
    ¬ RealizationAdmissible relabeledSyntheticAudit))

/-- Registered R5 return theorem (0 universe parameters), explicitly consuming
`SixBirdsQGGR.Completion.Ext.calibrated_exclusion_regions`,
`SixBirdsQGGR.Verdict.Records.scalar_sound`,
`SixBirdsQGGR.Verdict.Records.temporal_sound`,
R3 `SixBirdsQGGR.Completion.Ext.intervention_return`,
R4 `SixBirdsQGGR.Completion.Ext.operational_frame_return`, and
`SixBirdsQGGR.Integration.Stage4Gate.stage4_no_question_settlement_on_frozen_table`. -/
theorem experiment_return : ExperimentReturn := by
  have hR5 : CalibratedExclusionRegions := calibrated_exclusion_regions
  have hR3 : InterventionReturn := intervention_return
  have hR4 : OperationalFrameReturn := operational_frame_return
  have hNoSettle := Stage4Gate.stage4_no_question_settlement_on_frozen_table
  refine ⟨?_, ?_, hR5, ?_, ?_⟩
  · -- Part 1: Explicit applications of `Records.scalar_sound`
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hcov hlo
      have hsc : Records.scalar (some i) (1 / 40) (1 / 1000) = .pos := by
        unfold Records.scalar
        exact if_pos hlo
      have hsnd := SixBirdsQGGR.Verdict.Records.scalar_sound (some i)
        (forceSignal crossedModel) (1 / 40) (1 / 1000) hcov
      rw [hsc] at hsnd
      exact ⟨hsc, hsnd⟩
    · intro p i hcov hhi
      have hord : i.lo ≤ i.hi := by
        have : (i.lo : ℝ) ≤ (i.hi : ℝ) := hcov.1.trans hcov.2
        exact_mod_cast this
      have hnotpos : ¬ (1 / (10 : ℚ) ^ 46 + 1 / (10 : ℚ) ^ 48 < i.lo) := by linarith
      have hsc : Records.scalar (some i) (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) = .neg := by
        unfold Records.scalar
        dsimp only
        rw [if_neg hnotpos, if_pos hhi]
      have hsnd := SixBirdsQGGR.Verdict.Records.scalar_sound (some i)
        (HybridSpectralTest.strainPSD p 100) (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) hcov
      rw [hsc] at hsnd
      have hle : HybridSpectralTest.strainPSD p 100 ≤ (99 / (10 : ℚ) ^ 48 : ℝ) := by
        change HybridSpectralTest.strainPSD p 100 + ((1 / (10 : ℚ) ^ 48 : ℚ) : ℝ) ≤
          ((1 / (10 : ℚ) ^ 46 : ℚ) : ℝ) at hsnd
        norm_num at hsnd ⊢
        linarith
      exact ⟨hsc, hsnd, hle⟩
    · intro mu mp hmu hmp hsup hfl p i hpmu hpmp hhi hcov
      have hord : i.lo ≤ i.hi := by
        have : (i.lo : ℝ) ≤ (i.hi : ℝ) := hcov.1.trans hcov.2
        exact_mod_cast this
      have hnotpos : ¬ (1 / (10 : ℚ) ^ 46 + 1 / (10 : ℚ) ^ 48 < i.lo) := by linarith
      have hsc : Records.scalar (some i) (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) = .neg := by
        unfold Records.scalar
        dsimp only
        rw [if_neg hnotpos, if_pos hhi]
      have hsnd := SixBirdsQGGR.Verdict.Records.scalar_sound (some i)
        (HybridSpectralTest.strainPSD p 100) (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) hcov
      rw [hsc] at hsnd
      have hle : HybridSpectralTest.strainPSD p 100 ≤ (99 / (10 : ℚ) ^ 48 : ℝ) := by
        change HybridSpectralTest.strainPSD p 100 + ((1 / (10 : ℚ) ^ 48 : ℚ) : ℝ) ≤
          ((1 / (10 : ℚ) ^ 46 : ℚ) : ℝ) at hsnd
        norm_num at hsnd ⊢
        linarith
      exact hR5.2.2.2.2.1.1 100 mu mp (99 / (10 : ℚ) ^ 48 : ℝ) hmu hmp hsup hfl p hpmu hpmp hle
    · let bd : ℚ := 99 / (10 : ℚ) ^ 48
      have hcov : Records.optionCovers (some ⟨bd, bd⟩) (bd : ℝ) := ⟨le_rfl, le_rfl⟩
      have hsc : Records.scalar (some ⟨bd, bd⟩) (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) = .neg :=
        hR5.2.2.2.2.1.2.2.2.2.1.1
      have hsnd := SixBirdsQGGR.Verdict.Records.scalar_sound (some ⟨bd, bd⟩)
        (bd : ℝ) (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) hcov
      rw [hsc] at hsnd
      exact ⟨hsc, hsnd, hR5.2.2.2.2.1.2.2.2.2.1.2⟩
  · -- Part 2: Explicit application of `Records.temporal_sound` on calibrated branch enclosures
    have htp : Records.temporal true (some calibratedCrossedBranches) = .pos := by
      have hpos : Records.temporalPositive calibratedCrossedBranches := by
        refine ⟨0, ?_, ?_⟩ <;> norm_num [calibratedCrossedBranches]
      simp [Records.temporal, hpos]
    have htsnd := SixBirdsQGGR.Verdict.Records.temporal_sound true
      (some calibratedCrossedBranches) crossedModel calibratedCrossedBranches_covers
    rw [htp] at htsnd
    exact ⟨⟨htp, htsnd⟩, hR5.2.2.2.1.2.2.2.1, hR5.2.2.2.1.2.2.2.2.1,
      hR5.2.2.2.1.2.2.2.2.2.2⟩
  · -- Part 4: R3 & R4 integration
    refine ⟨hR3.2.2.2.1, hR3.2.2.2.2.1, hR3.2.2.2.2.2.1, ?_,
      hR4.2.2.2.1, hR4.2.2.2.2.1, hR4.2.2.2.2.2.1⟩
    intro ω hω
    have hinst := hR3.2.1 ω hω
    exact ⟨hinst.2.2.2.2.2.2.2.2.2.1, hinst.2.2.2.2.2.2.2.2.2.2.1,
      hinst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1⟩
  · -- Part 5: Unchanged baseline no-question-settlement theorem
    exact ⟨hNoSettle.1, hNoSettle.2.1, hNoSettle.2.2,
      hR5.2.1.2.2.2.1, hR5.2.1.2.2.2.2.1⟩

end SixBirdsQGGR.Completion.Ext
