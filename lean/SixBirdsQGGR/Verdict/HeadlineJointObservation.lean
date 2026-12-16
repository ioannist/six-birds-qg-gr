import SixBirdsQGGR.Verdict.HeadlineEmpiricalReturn

/-! Finite-shot numerical return to the original positive shared-source row.
The good events have a separate probability proof under maintained calibration
and sampling laws. The symbolic control exercises the audited and erased cases.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1000

namespace SixBirdsQGGR.Verdict.HeadlineJointObservation
open ConcreteSemantics

structure Summary where
  forceMean : ℚ
  graphFidelity : ℚ
  branchCount : Fin 2 → ℕ
  minusCount : Fin 2 → ℕ

def Summary.validCounts (s : Summary) : Bool :=
  decide (s.branchCount 0 + s.branchCount 1 = 1536 ∧
    ∀ z, s.minusCount z ≤ min 640 (s.branchCount z))

def scorePass (s : Summary) (z : Fin 2) : Prop :=
  640 ≤ s.branchCount z ∧ (519 ≤ s.minusCount z ∨ 519 ≤ 640 - s.minusCount z)

instance (s : Summary) (z : Fin 2) : Decidable (scorePass s z) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

def massInterval (count : ℕ) : Records.Interval :=
  ⟨max 0 ((count : ℚ)/1536 - 7/100), min 1 ((count : ℚ)/1536 + 7/100)⟩

def scoreInterval (s : Summary) (z : Fin 2) : Records.Interval :=
  ⟨if scorePass s z then 51/25 else 0, 4⟩

def record (audit : Records.RawRecord) (s : Summary) : Records.RawRecord :=
  {audit with
    failedProtocol := audit.failedProtocol || !s.validCounts
    force := some ⟨s.forceMean - 21/100, s.forceMean + 21/100⟩
    negativity := some ⟨min (1/2) (max 0 (s.graphFidelity - 39/50)), 1/2⟩
    branches := some (fun z => ⟨massInterval (s.branchCount z), scoreInterval s z⟩)
    spectrum := none}

private theorem mass_interval_contains (count : ℕ) (mass : ℝ) (h0 : 0 ≤ mass)
    (h1 : mass ≤ 1) (h : |(count : ℝ)/1536 - mass| ≤ 7/100) :
    (massInterval count).Covers mass := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  simp only [massInterval, Records.Interval.Covers, Rat.cast_max, Rat.cast_min,
    Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat,
    Rat.cast_zero, Rat.cast_one, max_le_iff, le_min_iff]
  exact ⟨⟨h0, by linarith⟩, h1, by linarith⟩

/-- Recombine both branch events and the scalar events into literal model
enclosure. In particular a branch without a successful sign test falls back
to the full score interval. -/
theorem sampled_enclosure (audit : Records.RawRecord) (s : Summary) (m : Model)
    (hf : |(s.forceMean : ℝ) - forceSignal m| ≤ 21/100)
    (hn : 0 ≤ entanglementSignal m ∧ entanglementSignal m ≤ 1/2 ∧
      (s.graphFidelity : ℝ) - 39/50 ≤ entanglementSignal m)
    (hm : ∀ z, 0 ≤ bellMass m m.point z ∧ bellMass m m.point z ≤ 1 ∧
      |(s.branchCount z : ℝ)/1536 - bellMass m m.point z| ≤ 7/100)
    (hs : ∀ z, |bellScore m m.point z| ≤ 4 ∧
      (scorePass s z → (51/25 : ℝ) ≤ |bellScore m m.point z|)) :
    Records.Encloses (record audit s) m := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · obtain ⟨hl, hu⟩ := abs_le.mp hf
    change ((⟨s.forceMean - 21/100, s.forceMean + 21/100⟩ : Records.Interval).Covers _)
    push_cast [Records.Interval.Covers]
    exact ⟨by linarith, by linarith⟩
  · change ((⟨min (1/2) (max 0 (s.graphFidelity - 39/50)), 1/2⟩ : Records.Interval).Covers _)
    simp only [Records.Interval.Covers, Rat.cast_min, Rat.cast_max, Rat.cast_sub,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero]
    exact ⟨(min_le_right _ _).trans (max_le hn.1 hn.2.2), hn.2.1⟩
  · intro z
    obtain ⟨h0, h1, hd⟩ := hm z
    refine ⟨mass_interval_contains _ _ h0 h1 hd, ?_⟩
    by_cases pass : scorePass s z
    · simpa [scoreInterval, Records.Interval.Covers, pass, Rat.cast_div]
        using And.intro ((hs z).2 pass) (hs z).1
    · simpa [scoreInterval, Records.Interval.Covers, pass]
        using And.intro (abs_nonneg (bellScore m m.point z)) (hs z).1

def control : Summary :=
  ⟨1, 1, fun _ => 768, fun z => if z = 0 then 544 else 320⟩

def controlRecord := record HeadlineEmpiricalReturn.commonRecord control

def erasedRecord :=
  record {HeadlineEmpiricalReturn.commonRecord with sameMediator := false} control

private theorem control_valid : Records.invalidReason controlRecord = none := by
  have validCounts : control.validCounts = true := by decide
  have conf : Records.confidenceWellFormed controlRecord := by
    norm_num [Records.confidenceWellFormed, controlRecord, record, HeadlineEmpiricalReturn.commonRecord]
  have intervals : Records.intervalsWellFormed controlRecord := by
    norm_num [Records.intervalsWellFormed, Records.optionWellFormed, Records.Interval.WellFormed,
      controlRecord, record, control, massInterval, scoreInterval, scorePass, Fin.forall_fin_two]
  have version : controlRecord.version = 1 := rfl
  have failed : controlRecord.failedProtocol = false := by
    simp [controlRecord, record, HeadlineEmpiricalReturn.commonRecord, validCounts]
  simp [Records.invalidReason, version, failed, conf, intervals]

theorem control_decodes : Records.classify controlRecord = .valid HeadlineEmpiricalReturn.headlineRow := by
  have ready : Records.ErrorModel.simultaneous ≠ Records.ErrorModel.unvalidated := by decide
  rw [Records.classify, control_valid]
  norm_num [Records.rowOf, Records.ready, Records.temporalReady, Records.mechanism,
    Records.scalar, Records.temporal, Records.temporalPositive, controlRecord, record, control,
    massInterval, scoreInterval, scorePass, Fin.exists_fin_two,
    HeadlineEmpiricalReturn.commonRecord, OriginalDisjointControl.row, ready]

theorem audit_erasure_decodes :
    Records.classify erasedRecord = .valid HeadlineEmpiricalReturn.erasedRow := by
  have valid : Records.invalidReason erasedRecord = none := control_valid
  have ready : Records.ErrorModel.simultaneous ≠ Records.ErrorModel.unvalidated := by decide
  rw [Records.classify, valid]
  norm_num [Records.rowOf, Records.ready, Records.temporalReady, Records.mechanism,
    Records.scalar, Records.temporal, erasedRecord, record, control,
    HeadlineEmpiricalReturn.commonRecord, HeadlineEmpiricalReturn.erasedRow, ready]

theorem control_observation_return : Records.Encloses controlRecord OriginalTOPlusCore.model ∧
    ObsCompatible OriginalTOPlusCore.model HeadlineEmpiricalReturn.headlineRow := by
  suffices h : Records.Encloses controlRecord OriginalTOPlusCore.model from
    ⟨h, Records.classified_observation_return _ _ _ control_decodes h⟩
  apply sampled_enclosure
  · rw [OriginalTOPlusCore.force_signal]
    norm_num [control]
  · rw [OriginalTOPlusCore.entanglement_signal]
    norm_num [control]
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

/-- Charge three separate temporal detector callbacks and two setting choices
per trial, in addition to the original order assay and native experiments. -/
def totalCharge (forcePerTrial : ℕ) : ℕ :=
  assayCost OriginalTOPlusCore.model OriginalTOPlusCore.assay +
    15 * 240 * 6 + 1536 * (1 + 14 + 2 + 3) + 400 * forcePerTrial

theorem joint_budget (n : ℕ) :
    totalCharge n ≤ OriginalTOPlusCore.model.capacity ↔ n ≤ 33 := by
  unfold totalCharge
  rw [OriginalTOPlusCore.actual_assay_cost]
  change 65537 + 15 * 240 * 6 + 1536 * (1 + 14 + 2 + 3) + 400 * n ≤ 131072 ↔ n ≤ 33
  omega

end SixBirdsQGGR.Verdict.HeadlineJointObservation

#print axioms SixBirdsQGGR.Verdict.HeadlineJointObservation.sampled_enclosure
#print axioms SixBirdsQGGR.Verdict.HeadlineJointObservation.control_decodes
#print axioms SixBirdsQGGR.Verdict.HeadlineJointObservation.audit_erasure_decodes
#print axioms SixBirdsQGGR.Verdict.HeadlineJointObservation.control_observation_return
#print axioms SixBirdsQGGR.Verdict.HeadlineJointObservation.joint_budget
