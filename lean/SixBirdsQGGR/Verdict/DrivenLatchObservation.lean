import SixBirdsQGGR.Verdict.HeadlineEmpiricalReturn

/-! Revised count allocation for the original same-source instrument with
separately charged driven latch pulses. The empirical confidence proof is
conditional on the independently maintained calibration and trial laws. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1000

namespace SixBirdsQGGR.Verdict.DrivenLatchObservation
open ConcreteSemantics

structure Counts where
  branch : Fin 2 → ℕ
  minusInPrefix : Fin 2 → ℕ

def Counts.valid (s : Counts) : Bool :=
  decide (s.branch 0 + s.branch 1 = 1150 ∧
    ∀ z, s.minusInPrefix z ≤ min 515 (s.branch z))

def scorePass (s : Counts) (z : Fin 2) : Prop :=
  515 ≤ s.branch z ∧ (421 ≤ s.minusInPrefix z ∨ 421 ≤ 515 - s.minusInPrefix z)

instance (s : Counts) (z : Fin 2) : Decidable (scorePass s z) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

def massInterval (count : ℕ) : Records.Interval :=
  ⟨max 0 ((count : ℚ)/1150 - 7/100), min 1 ((count : ℚ)/1150 + 7/100)⟩

def scoreInterval (s : Counts) (z : Fin 2) : Records.Interval :=
  ⟨if scorePass s z then 51/25 else 0, 4⟩

/-- Preserve the existing source, audit, and independently enclosed fields.
Only the temporal count allocation and associated interval return change. -/
def record (base : Records.RawRecord) (s : Counts) : Records.RawRecord :=
  {base with
    failedProtocol := base.failedProtocol || !s.valid
    branches := some (fun z => ⟨massInterval (s.branch z), scoreInterval s z⟩)}

private theorem mass_interval_contains (count : ℕ) (mass : ℝ) (h0 : 0 ≤ mass)
    (h1 : mass ≤ 1) (h : |(count : ℝ)/1150 - mass| ≤ 7/100) :
    (massInterval count).Covers mass := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  simp only [massInterval, Records.Interval.Covers, Rat.cast_max, Rat.cast_min,
    Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat,
    Rat.cast_zero, Rat.cast_one, max_le_iff, le_min_iff]
  exact ⟨⟨h0, by linarith⟩, h1, by linarith⟩

/-- The original classifier consumes the new count intervals at their own
coverage hypotheses, while the retained scalar enclosures enter verbatim. -/
theorem sampled_enclosure (base : Records.RawRecord) (s : Counts) (m : Model)
    (retained : Records.Encloses {base with branches := none} m)
    (hm : ∀ z, 0 ≤ bellMass m m.point z ∧ bellMass m m.point z ≤ 1 ∧
      |(s.branch z : ℝ)/1150 - bellMass m m.point z| ≤ 7/100)
    (hs : ∀ z, |bellScore m m.point z| ≤ 4 ∧
      (scorePass s z → (51/25 : ℝ) ≤ |bellScore m m.point z|)) :
    Records.Encloses (record base s) m := by
  refine ⟨retained.1, retained.2.1, ?_, retained.2.2.2⟩
  intro z
  obtain ⟨h0, h1, hd⟩ := hm z
  refine ⟨mass_interval_contains _ _ h0 h1 hd, ?_⟩
  by_cases pass : scorePass s z
  · simpa [scoreInterval, Records.Interval.Covers, pass, Rat.cast_div]
      using And.intro ((hs z).2 pass) (hs z).1
  · simpa [scoreInterval, Records.Interval.Covers, pass]
      using And.intro (abs_nonneg (bellScore m m.point z)) (hs z).1

theorem incomplete_count_invalid (base : Records.RawRecord) (s : Counts)
    (hv : base.version = 1) (h : s.valid = false) :
    Records.classify (record base s) = .invalid .failedProtocol := by
  simp [Records.classify, Records.invalidReason, record, hv, h]

theorem unverified_mediator_unknown (base : Records.RawRecord) (s : Counts)
    (h : base.sameMediator = false) :
    (Records.rowOf (record base s)).order = .unknown := by
  simp [Records.rowOf, Records.temporal, Records.temporalReady, record, h]

def control : Counts :=
  ⟨fun _ => 575, fun z => if z = 0 then 441 else 257⟩

private def controlBase : Records.RawRecord :=
  {HeadlineEmpiricalReturn.commonRecord with
    force := some ⟨79/100,121/100⟩
    negativity := some ⟨11/50,1/2⟩}

def controlRecord : Records.RawRecord := record controlBase control

theorem control_decodes : Records.classify controlRecord = .valid HeadlineEmpiricalReturn.headlineRow := by
  have validCounts : control.valid = true := by decide
  have conf : Records.confidenceWellFormed controlRecord := by
    norm_num [Records.confidenceWellFormed, controlRecord, record, controlBase,
      HeadlineEmpiricalReturn.commonRecord]
  have intervals : Records.intervalsWellFormed controlRecord := by
    norm_num [Records.intervalsWellFormed, Records.optionWellFormed, Records.Interval.WellFormed,
      controlRecord, record, controlBase, control, massInterval, scoreInterval, scorePass,
      HeadlineEmpiricalReturn.commonRecord, Fin.forall_fin_two]
  have hv : controlRecord.version = 1 := rfl
  have failed : controlRecord.failedProtocol = false := by
    simp [controlRecord, record, controlBase, HeadlineEmpiricalReturn.commonRecord, validCounts]
  have ready : Records.ErrorModel.simultaneous ≠ Records.ErrorModel.unvalidated := by decide
  have row : Records.rowOf controlRecord = HeadlineEmpiricalReturn.headlineRow := by
    norm_num [Records.rowOf, Records.ready, Records.temporalReady, Records.mechanism,
      Records.scalar, Records.temporal, Records.temporalPositive, controlRecord, record,
      controlBase, control, massInterval, scoreInterval, scorePass, Fin.exists_fin_two,
      HeadlineEmpiricalReturn.commonRecord, HeadlineEmpiricalReturn.headlineRow,
      OriginalDisjointControl.row, ready]
  simp [Records.classify, Records.invalidReason, hv, failed, conf, intervals, row]

theorem control_observation_return : Records.Encloses controlRecord OriginalTOPlusCore.model ∧
    ObsCompatible OriginalTOPlusCore.model HeadlineEmpiricalReturn.headlineRow := by
  suffices h : Records.Encloses controlRecord OriginalTOPlusCore.model from
    ⟨h, Records.classified_observation_return _ _ _ control_decodes h⟩
  apply sampled_enclosure
  · refine ⟨?_, ?_, trivial, trivial⟩
    · change (⟨79/100,121/100⟩ : Records.Interval).Covers (forceSignal OriginalTOPlusCore.model)
      rw [OriginalTOPlusCore.force_signal]
      norm_num [Records.Interval.Covers]
    · change (⟨11/50,1/2⟩ : Records.Interval).Covers (entanglementSignal OriginalTOPlusCore.model)
      rw [OriginalTOPlusCore.entanglement_signal]
      norm_num [Records.Interval.Covers]
  · intro z
    rw [OriginalTOPlusCore.actual_bell_mass]
    norm_num [control]
  · intro z
    rw [OriginalTOPlusCore.actual_bell_score]
    fin_cases z
    · have h := (HeadlineEmpiricalReturn.rational_branch_enclosure (0 : Fin 2)).2
      norm_num [HeadlineEmpiricalReturn.branchData, Records.Interval.Covers, Rat.cast_div] at h
      change |-2 * Real.sqrt 2| ≤ 4 ∧ (_ → (51/25 : ℝ) ≤ |-2 * Real.sqrt 2|)
      rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      exact ⟨h.2.trans (by norm_num), fun _ => le_trans (by norm_num : (51/25 : ℝ) ≤ 14/5) h.1⟩
    · norm_num [scorePass, control]

def totalCharge (extraPerTemporalTrial : ℕ) : ℕ :=
  assayCost OriginalTOPlusCore.model OriginalTOPlusCore.assay +
    11 * (9 * 240 + 6 * 32) + 6 * 400 + 16 * (544 + 128) + 2 +
    (17 + 4 + extraPerTemporalTrial) * 1150

theorem actual_latch_bill : totalCharge 0 = 128713 := by
  unfold totalCharge
  rw [OriginalTOPlusCore.actual_assay_cost]

theorem latch_budget (extra : ℕ) :
    totalCharge extra ≤ OriginalTOPlusCore.model.capacity ↔ extra ≤ 2 := by
  unfold totalCharge
  rw [OriginalTOPlusCore.actual_assay_cost]
  change 65537 + 11 * (9 * 240 + 6 * 32) + 6 * 400 + 16 * (544 + 128) + 2 +
    (17 + 4 + extra) * 1150 ≤ 131072 ↔ extra ≤ 2
  omega

end SixBirdsQGGR.Verdict.DrivenLatchObservation
