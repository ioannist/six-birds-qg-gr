import Lean.Util.CollectAxioms
import SixBirdsQGGR.Integration.Stage4Assay
import SixBirdsQGGR.Verdict.OriginalCoverage
import SixBirdsQGGR.Verdict.HeadlineEmpiricalReturn
import SixBirdsQGGR.Verdict.WeakPhaseRecordReturn
import SixBirdsQGGR.Verdict.IrrelevantObservationReturn
import SixBirdsQGGR.Verdict.OriginalCQPositiveRowSet
import SixBirdsQGGR.Verdict.OriginalFifthRowSet
import SixBirdsQGGR.Verdict.OriginalPositiveRowReturn

/-! Original V2.V.ADEQUACY: semantic and empirical observation-to-certificate
adequacy, maintained assumptions, row-specific bridge consumption, calibrated
target-family protocol coverage across all five §6.2 target families (43 rows),
the three discriminating controls (TO+ audit non-inference, MED- non-zero
coupling, irrelevant `?` guard preservation), and explicit separation between
argument settlement (`argument_delivery_with_assays`) and question settlement
(`question_delivery` / `question_return`).

Honest scope: the constructed protocols carry genuine discrete probability
spaces with nontrivial confidence level `α = 1/20`, tight enclosure-failure
calibration `P(EnclosureFailure) = 1/20 ≤ α`, positive acquisition probability
`P(Acquired r width) = 19/20 > 0`, exact row classification, and independently
proved `MaintainedAudit` (including `SharedWordLaw`) on concrete compatible
models in the frozen universe (`domain = .symbolicRow`). Physical identification
of a laboratory apparatus (`domain = .actualSource`) and row-wise `RowEvidence`
(`V2.V.ROWS`) remain separate explicit obligations. -/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 400000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Verdict.Adequacy

open ConcreteSemantics Integration.Stage4Argument
universe u

/-! ## Section 1: Generic calibrated two-outcome protocol builder -/

/-- Uniform declared confidence failure level `α = 1/20`. -/
def declaredAlpha : ℚ := 1 / 20

/-- Uniform preregistered maximum interval widths in original readout units,
chosen tight enough to separate BOTH positive and negative scalar bands for
`MED` (`1/40 ± 1/1000`), `GIE` (`1/100 ± 1/1000`), and `CQ` (`1/10^46 ± 1/10^48`). -/
def uniformResolution : Resolution where
  force := 1 / 100
  negativity := 1 / 200
  mass := 1 / 10
  absCHSH := 1 / 2
  spectrum := 1 / (10 : ℚ) ^ 47

/-- Concrete discrete probability measure on `Bool` with `P(true) = 19/20`
(valid acquired outcome) and `P(false) = 1/20` (calibrated failure outcome). -/
def calibratedLaw : @Measure Bool ⊤ :=
  ENNReal.ofReal (19 / 20 : ℝ) • (@Measure.dirac Bool ⊤ true) +
    ENNReal.ofReal (1 / 20 : ℝ) • (@Measure.dirac Bool ⊤ false)

theorem calibratedLaw_isProbability :
    @IsProbabilityMeasure Bool ⊤ calibratedLaw := by
  letI : MeasurableSpace Bool := ⊤
  refine ⟨?_⟩
  change (ENNReal.ofReal (19 / 20 : ℝ) • Measure.dirac true +
      ENNReal.ofReal (1 / 20 : ℝ) • Measure.dirac false) Set.univ = 1
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem calibratedLaw_true :
    calibratedLaw ({true} : Set Bool) = ENNReal.ofReal (19 / 20 : ℝ) := by
  letI : MeasurableSpace Bool := ⊤
  change (ENNReal.ofReal (19 / 20 : ℝ) • Measure.dirac true +
      ENNReal.ofReal (1 / 20 : ℝ) • Measure.dirac false) {true} = _
  simp [Measure.dirac_apply' _ (MeasurableSet.singleton true)]

theorem calibratedLaw_false :
    calibratedLaw ({false} : Set Bool) = ENNReal.ofReal (1 / 20 : ℝ) := by
  letI : MeasurableSpace Bool := ⊤
  change (ENNReal.ofReal (19 / 20 : ℝ) • Measure.dirac true +
      ENNReal.ofReal (1 / 20 : ℝ) • Measure.dirac false) {false} = _
  simp [Measure.dirac_apply' _ (MeasurableSet.singleton false)]

theorem calibratedLaw_true_pos : 0 < calibratedLaw ({true} : Set Bool) := by
  rw [calibratedLaw_true]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

/-- An explicit non-enclosing, failed-protocol raw record retained in the
probability carrier for the `false` outcome. Because `forceSignal m ≥ 0`
under `NewtonSourceLaw`, `⟨-2, -1⟩` never encloses `m`. -/
def failureRecord (base : Records.RawRecord) : Records.RawRecord :=
  { base with failedProtocol := true, force := some ⟨-2, -1⟩ }

theorem failureRecord_invalid (base : Records.RawRecord) (hv : base.version = 1) :
    Records.classify (failureRecord base) = .invalid .failedProtocol := by
  simp [Records.classify, Records.invalidReason, failureRecord, hv]

theorem failureRecord_not_encloses (base : Records.RawRecord) (m : Model)
    (hn : NewtonSourceLaw m.force) : ¬ Records.Encloses (failureRecord base) m := by
  intro h
  have hf : (⟨-2, -1⟩ : Records.Interval).Covers (forceSignal m) := h.1
  have hnonneg : 0 ≤ forceSignal m :=
    div_nonneg (abs_nonneg _) hn.2.2.2.2.1.le
  have hle : forceSignal m ≤ ((-1 : ℚ) : ℝ) := hf.2
  norm_num at hle
  linarith

/-- Generic calibrated two-outcome protocol for a concrete model `m`,
intended row `r`, and valid enclosing record `goodRec`. -/
def mkProtocol (m : Model) (r : Row) (goodRec : Records.RawRecord) : Protocol.{0} where
  Outcome := Bool
  measurable := ⊤
  law := calibratedLaw
  raw := fun b => if b then goodRec else failureRecord goodRec
  model := m
  comparator := r.comparator
  intendedRows := {r}
  alpha := declaredAlpha

theorem mkProtocol_failure_set (m : Model) (r : Row) (goodRec : Records.RawRecord)
    (henc : Records.Encloses goodRec m) (hn : NewtonSourceLaw m.force) :
    (mkProtocol m r goodRec).EnclosureFailure = {false} := by
  ext b
  cases b with
  | true =>
    simp [Protocol.EnclosureFailure, mkProtocol, henc]
  | false =>
    simp [Protocol.EnclosureFailure, mkProtocol, failureRecord_not_encloses goodRec m hn]

theorem mkProtocol_acquired_set (m : Model) (r : Row) (goodRec : Records.RawRecord)
    (hcls : Records.classify goodRec = .valid r)
    (htests : TestsPresent r goodRec uniformResolution)
    (henc : Records.Encloses goodRec m)
    (hn : NewtonSourceLaw m.force) :
    (mkProtocol m r goodRec).Acquired r uniformResolution = {true} := by
  ext b
  cases b with
  | true =>
    simp [Protocol.Acquired, mkProtocol, hcls, htests, henc]
  | false =>
    simp [Protocol.Acquired, mkProtocol, failureRecord_not_encloses goodRec m hn]

theorem mkProtocol_evidence (m : Model) (r : Row) (goodRec : Records.RawRecord)
    (hv : goodRec.version = 1)
    (hconf : goodRec.confidenceFailure = declaredAlpha)
    (hcomp : goodRec.comparator = r.comparator)
    (hcls : Records.classify goodRec = .valid r)
    (henc : Records.Encloses goodRec m)
    (haudit : MaintainedAudit goodRec r m) :
    ProtocolEvidence (mkProtocol m r goodRec) := by
  have hn : NewtonSourceLaw m.force := haudit.newton
  refine ⟨calibratedLaw_isProbability, by norm_num [mkProtocol, declaredAlpha], ?_, ?_,
    trivial, ?_, ?_⟩
  · intro b r' hvalid
    cases b with
    | true => exact hconf
    | false =>
      change Records.classify (failureRecord goodRec) = .valid r' at hvalid
      rw [failureRecord_invalid goodRec hv] at hvalid
      cases hvalid
  · intro b r' hvalid
    cases b with
    | true => exact hcomp
    | false =>
      change Records.classify (failureRecord goodRec) = .valid r' at hvalid
      rw [failureRecord_invalid goodRec hv] at hvalid
      cases hvalid
  · rw [mkProtocol_failure_set m r goodRec henc hn]
    change calibratedLaw {false} ≤ ENNReal.ofReal ((declaredAlpha : ℚ) : ℝ)
    rw [calibratedLaw_false]
    norm_num [declaredAlpha]
  · intro b r' hvalid _
    cases b with
    | true =>
      have hsame : r' = r := Records.valid_row_unique goodRec r' r hvalid hcls
      exact hsame ▸ haudit
    | false =>
      change Records.classify (failureRecord goodRec) = .valid r' at hvalid
      rw [failureRecord_invalid goodRec hv] at hvalid
      cases hvalid

theorem mkProtocol_assay (m : Model) (r : Row) (goodRec : Records.RawRecord)
    (hcls : Records.classify goodRec = .valid r)
    (htests : TestsPresent r goodRec uniformResolution)
    (henc : Records.Encloses goodRec m)
    (haudit : MaintainedAudit goodRec r m) :
    AssayEvidence (mkProtocol m r goodRec) r uniformResolution := by
  have hn : NewtonSourceLaw m.force := haudit.newton
  refine ⟨⟨Set.mem_singleton r, rfl, haudit.admission⟩, trivial, ?_, ?_⟩
  · rw [mkProtocol_acquired_set m r goodRec hcls htests henc hn]
    exact calibratedLaw_true_pos
  · intro b hb
    rw [mkProtocol_acquired_set m r goodRec hcls htests henc hn, Set.mem_singleton_iff] at hb
    subst hb
    exact haudit

/-- Quantitative negative-MED power derived from `scalar_negative_of_resolution`
and preregistered force width (symmetric counterpart to `force_positive_power_of_resolution`). -/
theorem force_negative_power_of_resolution (p : Protocol.{u}) (r : Row)
    (width : Resolution) (forceTest : r.med ≠ .unknown) (power : ENNReal)
    (probability : power ≤ p.law (p.Acquired r width))
    (separation : forceSignal p.model + (width.force : ℝ) + ((1 / 1000 : ℚ) : ℝ) ≤
      ((1 / 40 : ℚ) : ℝ)) :
    power ≤ p.law {ω | ∃ q, Records.classify (p.raw ω) = .valid q ∧ q.med = .neg} := by
  refine probability.trans (measure_mono ?_)
  intro ω h
  obtain ⟨⟨q, decoded⟩, tests, enclosed⟩ := h
  obtain ⟨i, measured, bounded⟩ := tests.force forceTest
  have covers : i.Covers (forceSignal p.model) := by
    have hforce := enclosed.1
    rw [measured] at hforce
    exact hforce
  have detected := scalar_negative_of_resolution i (forceSignal p.model) (1 / 40) (1 / 1000)
    width.force covers bounded (by norm_num) separation
  have flagged : (Records.rowOf (p.raw ω)).med = .neg := by
    change Records.scalar (if Records.ready (p.raw ω) then (p.raw ω).force else none)
      (1 / 40) (1 / 1000) = .neg
    simp only [tests.ready, if_true, measured]
    exact detected
  have attached : Records.rowOf (p.raw ω) = q := by
    unfold Records.classify at decoded
    cases h : Records.invalidReason (p.raw ω) with
    | none => exact Records.Result.valid.inj (by simpa only [h] using decoded)
    | some reason => simp [h] at decoded
  exact ⟨q, decoded, attached ▸ flagged⟩

/-- Quantitative positive-GIE power derived from `scalar_positive_of_resolution`. -/
theorem gie_positive_power_of_resolution (p : Protocol.{u}) (r : Row)
    (width : Resolution) (gieTest : r.gie ≠ .unknown) (power : ENNReal)
    (probability : power ≤ p.law (p.Acquired r width))
    (separation : ((1 / 100 : ℚ) : ℝ) + ((1 / 1000 : ℚ) : ℝ) + (width.negativity : ℝ) <
      entanglementSignal p.model) :
    power ≤ p.law {ω | ∃ q, Records.classify (p.raw ω) = .valid q ∧ q.gie = .pos} := by
  refine probability.trans (measure_mono ?_)
  intro ω h
  obtain ⟨⟨q, decoded⟩, tests, enclosed⟩ := h
  obtain ⟨i, measured, bounded⟩ := tests.negativity gieTest
  have covers : i.Covers (entanglementSignal p.model) := by
    have hneg := enclosed.2.1
    rw [measured] at hneg
    exact hneg
  have detected := scalar_positive_of_resolution i (entanglementSignal p.model) (1 / 100) (1 / 1000)
    width.negativity covers bounded separation
  have flagged : (Records.rowOf (p.raw ω)).gie = .pos := by
    change Records.scalar (if Records.ready (p.raw ω) then (p.raw ω).negativity else none)
      (1 / 100) (1 / 1000) = .pos
    simp only [tests.ready, if_true, measured]
    exact detected
  have attached : Records.rowOf (p.raw ω) = q := by
    unfold Records.classify at decoded
    cases h : Records.invalidReason (p.raw ω) with
    | none => exact Records.Result.valid.inj (by simpa only [h] using decoded)
    | some reason => simp [h] at decoded
  exact ⟨q, decoded, attached ▸ flagged⟩

/-- Quantitative negative-GIE power derived from `scalar_negative_of_resolution`. -/
theorem gie_negative_power_of_resolution (p : Protocol.{u}) (r : Row)
    (width : Resolution) (gieTest : r.gie ≠ .unknown) (power : ENNReal)
    (probability : power ≤ p.law (p.Acquired r width))
    (separation : entanglementSignal p.model + (width.negativity : ℝ) + ((1 / 1000 : ℚ) : ℝ) ≤
      ((1 / 100 : ℚ) : ℝ)) :
    power ≤ p.law {ω | ∃ q, Records.classify (p.raw ω) = .valid q ∧ q.gie = .neg} := by
  refine probability.trans (measure_mono ?_)
  intro ω h
  obtain ⟨⟨q, decoded⟩, tests, enclosed⟩ := h
  obtain ⟨i, measured, bounded⟩ := tests.negativity gieTest
  have covers : i.Covers (entanglementSignal p.model) := by
    have hneg := enclosed.2.1
    rw [measured] at hneg
    exact hneg
  have detected := scalar_negative_of_resolution i (entanglementSignal p.model) (1 / 100) (1 / 1000)
    width.negativity covers bounded (by norm_num) separation
  have flagged : (Records.rowOf (p.raw ω)).gie = .neg := by
    change Records.scalar (if Records.ready (p.raw ω) then (p.raw ω).negativity else none)
      (1 / 100) (1 / 1000) = .neg
    simp only [tests.ready, if_true, measured]
    exact detected
  have attached : Records.rowOf (p.raw ω) = q := by
    unfold Records.classify at decoded
    cases h : Records.invalidReason (p.raw ω) with
    | none => exact Records.Result.valid.inj (by simpa only [h] using decoded)
    | some reason => simp [h] at decoded
  exact ⟨q, decoded, attached ▸ flagged⟩

/-- Quantitative positive-CQ power derived from `scalar_positive_of_resolution`. -/
theorem cq_positive_power_of_resolution (p : Protocol.{u}) (r : Row)
    (width : Resolution) (cqTest : hybridKnown r) (power : ENNReal)
    (probability : power ≤ p.law (p.Acquired r width))
    (separation : ((1 / (10 : ℚ) ^ 46 : ℚ) : ℝ) + ((1 / (10 : ℚ) ^ 48 : ℚ) : ℝ) +
      (width.spectrum : ℝ) <
      predictedPSD p.model.spectral HybridSpectralTest.testedFrequency) :
    power ≤ p.law {ω | ∃ q, Records.classify (p.raw ω) = .valid q ∧ q.hybrid = .pos} := by
  refine probability.trans (measure_mono ?_)
  intro ω h
  obtain ⟨⟨q, decoded⟩, tests, enclosed⟩ := h
  obtain ⟨i, measured, bounded⟩ := tests.spectrum cqTest
  have covers : i.Covers (predictedPSD p.model.spectral HybridSpectralTest.testedFrequency) := by
    have hspec := enclosed.2.2.2
    rw [measured] at hspec
    exact hspec
  have detected := scalar_positive_of_resolution i
    (predictedPSD p.model.spectral HybridSpectralTest.testedFrequency)
    (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) width.spectrum covers bounded separation
  have flagged : (Records.rowOf (p.raw ω)).hybrid = .pos := by
    change Records.scalar (if Records.ready (p.raw ω) then (p.raw ω).spectrum else none)
      (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) = .pos
    simp only [tests.ready, if_true, measured]
    exact detected
  have attached : Records.rowOf (p.raw ω) = q := by
    unfold Records.classify at decoded
    cases h : Records.invalidReason (p.raw ω) with
    | none => exact Records.Result.valid.inj (by simpa only [h] using decoded)
    | some reason => simp [h] at decoded
  exact ⟨q, decoded, attached ▸ flagged⟩

/-- Quantitative negative-CQ power derived from `scalar_negative_of_resolution`. -/
theorem cq_negative_power_of_resolution (p : Protocol.{u}) (r : Row)
    (width : Resolution) (cqTest : hybridKnown r) (power : ENNReal)
    (probability : power ≤ p.law (p.Acquired r width))
    (separation : predictedPSD p.model.spectral HybridSpectralTest.testedFrequency +
      (width.spectrum : ℝ) + ((1 / (10 : ℚ) ^ 48 : ℚ) : ℝ) ≤
      ((1 / (10 : ℚ) ^ 46 : ℚ) : ℝ)) :
    power ≤ p.law {ω | ∃ q, Records.classify (p.raw ω) = .valid q ∧ q.hybrid = .neg} := by
  refine probability.trans (measure_mono ?_)
  intro ω h
  obtain ⟨⟨q, decoded⟩, tests, enclosed⟩ := h
  obtain ⟨i, measured, bounded⟩ := tests.spectrum cqTest
  have covers : i.Covers (predictedPSD p.model.spectral HybridSpectralTest.testedFrequency) := by
    have hspec := enclosed.2.2.2
    rw [measured] at hspec
    exact hspec
  have detected := scalar_negative_of_resolution i
    (predictedPSD p.model.spectral HybridSpectralTest.testedFrequency)
    (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) width.spectrum covers bounded (by norm_num) separation
  have flagged : (Records.rowOf (p.raw ω)).hybrid = .neg := by
    change Records.scalar (if Records.ready (p.raw ω) then (p.raw ω).spectrum else none)
      (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) = .neg
    simp only [tests.ready, if_true, measured]
    exact detected
  have attached : Records.rowOf (p.raw ω) = q := by
    unfold Records.classify at decoded
    cases h : Records.invalidReason (p.raw ω) with
    | none => exact Records.Result.valid.inj (by simpa only [h] using decoded)
    | some reason => simp [h] at decoded
  exact ⟨q, decoded, attached ▸ flagged⟩

/-- Quantitative positive-TO power derived from preregistered branch mass and
CHSH widths on an arbitrary `Protocol.{u}`. -/
theorem temporal_positive_power_of_resolution (p : Protocol.{u}) (r : Row)
    (width : Resolution) (temporalTest : temporalKnown r) (power : ENNReal)
    (probability : power ≤ p.law (p.Acquired r width))
    (separation : ∃ z : Process.Qubit,
      ((1 / 100 : ℚ) : ℝ) + (width.mass : ℝ) ≤ bellMass p.model p.model.point z ∧
      ((2 + 1 / 100 : ℚ) : ℝ) + (width.absCHSH : ℝ) < |bellScore p.model p.model.point z|) :
    power ≤ p.law {ω | ∃ q, Records.classify (p.raw ω) = .valid q ∧ q.order = .pos} := by
  refine probability.trans (measure_mono ?_)
  intro ω h
  obtain ⟨⟨q, decoded⟩, tests, enclosed⟩ := h
  obtain ⟨tReady, t, ht, hwidth⟩ := tests.temporal temporalTest
  have hcovers : ∀ z, (t z).mass.Covers (bellMass p.model p.model.point z) ∧
      (t z).absCHSH.Covers |bellScore p.model p.model.point z| := by
    have hbr := enclosed.2.2.1
    rw [ht] at hbr
    exact hbr
  obtain ⟨z, hmassSep, hscoreSep⟩ := separation
  have hmw : ((t z).mass.hi : ℝ) - ((t z).mass.lo : ℝ) ≤ (width.mass : ℝ) := by
    exact_mod_cast (hwidth z).1
  have hsw : ((t z).absCHSH.hi : ℝ) - ((t z).absCHSH.lo : ℝ) ≤ (width.absCHSH : ℝ) := by
    exact_mod_cast (hwidth z).2
  have hmLoR : ((1 / 100 : ℚ) : ℝ) ≤ ((t z).mass.lo : ℝ) := by linarith [(hcovers z).1.2]
  have hsLoR : ((2 + 1 / 100 : ℚ) : ℝ) < ((t z).absCHSH.lo : ℝ) := by linarith [(hcovers z).2.2]
  have hmLo : (1 / 100 : ℚ) ≤ (t z).mass.lo := by exact_mod_cast hmLoR
  have hsLo : (2 + 1 / 100 : ℚ) < (t z).absCHSH.lo := by exact_mod_cast hsLoR
  have hpos : Records.temporalPositive t := ⟨z, hmLo, hsLo⟩
  have flagged : (Records.rowOf (p.raw ω)).order = .pos := by
    change Records.temporal (Records.temporalReady (p.raw ω)) (p.raw ω).branches = .pos
    simp [Records.temporal, tReady, ht, hpos]
  have attached : Records.rowOf (p.raw ω) = q := by
    unfold Records.classify at decoded
    cases h : Records.invalidReason (p.raw ω) with
    | none => exact Records.Result.valid.inj (by simpa only [h] using decoded)
    | some reason => simp [h] at decoded
  exact ⟨q, decoded, attached ▸ flagged⟩

/-- Quantitative negative-TO power derived from preregistered branch mass and
CHSH widths on an arbitrary `Protocol.{u}`. -/
theorem temporal_negative_power_of_resolution (p : Protocol.{u}) (r : Row)
    (width : Resolution) (temporalTest : temporalKnown r) (power : ENNReal)
    (probability : power ≤ p.law (p.Acquired r width))
    (separation :
      (∃ z : Process.Qubit,
        ((1 / 100 : ℚ) : ℝ) + (width.mass : ℝ) ≤ bellMass p.model p.model.point z) ∧
      ∀ z : Process.Qubit,
        bellMass p.model p.model.point z + (width.mass : ℝ) < ((1 / 100 : ℚ) : ℝ) ∨
        |bellScore p.model p.model.point z| + (width.absCHSH : ℝ) + ((1 / 100 : ℚ) : ℝ) ≤ 2) :
    power ≤ p.law {ω | ∃ q, Records.classify (p.raw ω) = .valid q ∧ q.order = .neg} := by
  refine probability.trans (measure_mono ?_)
  intro ω h
  obtain ⟨⟨q, decoded⟩, tests, enclosed⟩ := h
  obtain ⟨tReady, t, ht, hwidth⟩ := tests.temporal temporalTest
  have hcovers : ∀ z, (t z).mass.Covers (bellMass p.model p.model.point z) ∧
      (t z).absCHSH.Covers |bellScore p.model p.model.point z| := by
    have hbr := enclosed.2.2.1
    rw [ht] at hbr
    exact hbr
  obtain ⟨⟨z0, hz0⟩, hall⟩ := separation
  have hmw0 : ((t z0).mass.hi : ℝ) - ((t z0).mass.lo : ℝ) ≤ (width.mass : ℝ) := by
    exact_mod_cast (hwidth z0).1
  have hmLo0 : (1 / 100 : ℚ) ≤ (t z0).mass.lo := by
    have : ((1 / 100 : ℚ) : ℝ) ≤ ((t z0).mass.lo : ℝ) := by linarith [(hcovers z0).1.2]
    exact_mod_cast this
  have hnegAll : ∀ z, (t z).mass.hi < (1 / 100 : ℚ) ∨ (t z).absCHSH.hi + (1 / 100 : ℚ) ≤ 2 := by
    intro z
    have hmw : ((t z).mass.hi : ℝ) - ((t z).mass.lo : ℝ) ≤ (width.mass : ℝ) := by
      exact_mod_cast (hwidth z).1
    have hsw : ((t z).absCHSH.hi : ℝ) - ((t z).absCHSH.lo : ℝ) ≤ (width.absCHSH : ℝ) := by
      exact_mod_cast (hwidth z).2
    rcases hall z with hsmall | hscore
    · left
      have : ((t z).mass.hi : ℝ) < ((1 / 100 : ℚ) : ℝ) := by linarith [(hcovers z).1.1]
      exact_mod_cast this
    · right
      have : ((t z).absCHSH.hi : ℝ) + ((1 / 100 : ℚ) : ℝ) ≤ ((2 : ℚ) : ℝ) := by
        norm_num
        linarith [(hcovers z).2.1]
      exact_mod_cast this
  have hneg : Records.temporalNegative t := ⟨⟨z0, hmLo0⟩, hnegAll⟩
  have hwf : ∀ z, (t z).mass.WellFormed ∧ (t z).absCHSH.WellFormed := by
    intro z
    exact ⟨by exact_mod_cast (hcovers z).1.1.trans (hcovers z).1.2,
      by exact_mod_cast (hcovers z).2.1.trans (hcovers z).2.2⟩
  have hnotPos : ¬ Records.temporalPositive t := fun hpos =>
    Records.temporal_tests_disjoint t hwf ⟨hpos, hneg⟩
  have flagged : (Records.rowOf (p.raw ω)).order = .neg := by
    change Records.temporal (Records.temporalReady (p.raw ω)) (p.raw ω).branches = .neg
    simp [Records.temporal, tReady, ht, hnotPos, hneg]
  have attached : Records.rowOf (p.raw ω) = q := by
    unfold Records.classify at decoded
    cases h : Records.invalidReason (p.raw ω) with
    | none => exact Records.Result.valid.inj (by simpa only [h] using decoded)
    | some reason => simp [h] at decoded
  exact ⟨q, decoded, attached ▸ flagged⟩

theorem mkProtocol_force_power (m : Model) (r : Row) (goodRec : Records.RawRecord)
    (hmed : r.med ≠ .unknown)
    (hcls : Records.classify goodRec = .valid r)
    (htests : TestsPresent r goodRec uniformResolution)
    (henc : Records.Encloses goodRec m)
    (hn : NewtonSourceLaw m.force)
    (hforce : forceSignal m = 1) :
    ENNReal.ofReal (19 / 20 : ℝ) ≤
      (mkProtocol m r goodRec).law
        {ω | ∃ q, Records.classify ((mkProtocol m r goodRec).raw ω) = .valid q ∧ q.med = .pos} := by
  apply force_positive_power_of_resolution (mkProtocol m r goodRec) r uniformResolution hmed
  · rw [mkProtocol_acquired_set m r goodRec hcls htests henc hn]
    exact calibratedLaw_true.ge
  · change ((1 / 40 : ℚ) : ℝ) + ((1 / 1000 : ℚ) : ℝ) + ((1 / 100 : ℚ) : ℝ) < forceSignal m
    rw [hforce]
    norm_num

/-! ## Section 2: Concrete model transformers preserving maintained laws -/

/-- Identity direct-AB unitary primitive (`1 * ρ * 1ᴴ = ρ`). -/
def idDirect : FrozenCarrier.DirectPrimitive :=
  ⟨1, by simp [IsEncoding]⟩

private theorem encode_idDirect (ρ : Density Mediation.Classification.Path) :
    ρ.encode idDirect.operation idDirect.unitary = ρ := by
  cases ρ with
  | mk mat pos tr =>
    simp only [Density.encode, idDirect, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

/-- Attach the identity direct-AB primitive to a model, preserving every
observable signal and every maintained source/temporal/spectral law on a
`.quantum` background. -/
def withDirect (m : Model) : Model where
  core := { m.core with direct := some idDirect }
  point := ⟨m.point.matter, m.point.mediator, m.point.target, m.point.target_normalized⟩
  domain := ⟨m.domain.matter, m.domain.target, m.domain.mediator, m.domain.positiveOrder⟩
  referenceMediator := m.referenceMediator
  temporal := m.temporal
  temporalWord := m.temporalWord
  force := m.force
  spectral := m.spectral
  access := m.access
  pathSectorCount := m.pathSectorCount
  pathSector := m.pathSector
  generator := m.generator
  gravityCode := m.gravityCode
  duration := m.duration
  contextCount := m.contextCount
  contexts := m.contexts
  menu := []
  capacity := m.capacity

theorem withDirect_forceSignal (m : Model) :
    forceSignal (withDirect m) = forceSignal m := rfl

theorem withDirect_predictedPSD (m : Model) (ω : ℝ) :
    predictedPSD (withDirect m).spectral ω = predictedPSD m.spectral ω := rfl

theorem withDirect_bellMass (m : Model) (z : Process.Qubit) :
    bellMass (withDirect m) (withDirect m).point z = bellMass m m.point z := rfl

theorem withDirect_bellScore (m : Model) (z : Process.Qubit) :
    bellScore (withDirect m) (withDirect m).point z = bellScore m m.point z := rfl

theorem withDirect_entanglementSignal (m : Model) (hnone : m.core.direct = none) :
    entanglementSignal (withDirect m) = entanglementSignal m := by
  unfold entanglementSignal FrozenCarrier.nativeOutput FrozenCarrier.directInput
  simp only [withDirect, hnone, encode_idDirect]
  rfl

theorem withDirect_admitted (r : Row) (m : Model) (hq : m.core.background = .quantum)
    (hadmit : admitted r m) : admitted r (withDirect m) := by
  refine ⟨?_, ?_, hadmit.2.2.1, fun _ h => (List.not_mem_nil h).elim⟩
  · unfold FrozenCarrier.retainedModelClass
    simp only [withDirect, hq]
  · exact hadmit.2.1

theorem withDirect_newton (m : Model) (h : NewtonSourceLaw m.force) :
    NewtonSourceLaw (withDirect m).force := h

theorem withDirect_generator (m : Model) (h : GeneratorLaw m) :
    GeneratorLaw (withDirect m) := h

theorem withDirect_zych (m : Model) (h : ZychPrimitiveLaw m.temporal) :
    ZychPrimitiveLaw (withDirect m).temporal := h

theorem withDirect_shared (m : Model) (h : SharedWordLaw m) :
    SharedWordLaw (withDirect m) := h

theorem withDirect_temporalAttachment (m : Model) (h : TemporalAttachmentLaw m) :
    TemporalAttachmentLaw (withDirect m) := h

theorem withDirect_spectral (m : Model) (h : SpectralLaw m.spectral) :
    SpectralLaw (withDirect m).spectral := h

theorem withDirect_hybridCoupling (m : Model) (h : HybridCouplingLaw m) :
    HybridCouplingLaw (withDirect m) := h

/-- Replace the native circuit word with the empty word `[]` and `direct = none`,
yielding a separable native output (`entanglementSignal = 0`) while keeping the
same force, temporal CHSH violation, `SharedWordLaw`, and spectral laws. -/
def withEmptyWord (m : Model) : Model where
  core := { m.core with word := [], direct := none }
  point := ⟨m.point.matter, m.point.mediator, m.point.target, m.point.target_normalized⟩
  domain := ⟨m.domain.matter, m.domain.target, m.domain.mediator, m.domain.positiveOrder⟩
  referenceMediator := m.referenceMediator
  temporal := m.temporal
  temporalWord := m.temporalWord
  force := m.force
  spectral := m.spectral
  access := m.access
  pathSectorCount := m.pathSectorCount
  pathSector := m.pathSector
  generator := m.generator
  gravityCode := m.gravityCode
  duration := m.duration
  contextCount := m.contextCount
  contexts := m.contexts
  menu := []
  capacity := m.capacity

theorem withEmptyWord_forceSignal (m : Model) :
    forceSignal (withEmptyWord m) = forceSignal m := rfl

theorem withEmptyWord_predictedPSD (m : Model) (ω : ℝ) :
    predictedPSD (withEmptyWord m).spectral ω = predictedPSD m.spectral ω := rfl

theorem withEmptyWord_bellMass (m : Model) (z : Process.Qubit) :
    bellMass (withEmptyWord m) (withEmptyWord m).point z = bellMass m m.point z := rfl

theorem withEmptyWord_bellScore (m : Model) (z : Process.Qubit) :
    bellScore (withEmptyWord m) (withEmptyWord m).point z = bellScore m m.point z := rfl

private theorem negativity_zero_of_separable
    (ρ : Density Mediation.Classification.Path)
    (hsep : Mediation.Classification.SeparableMatrix ρ.matrix) :
    negativity (Mediation.Classification.partialTranspose ρ.matrix) = 0 := by
  have positive := Mediation.Classification.separable_partialTranspose_positive _ hsep
  have trace : Matrix.trace (Mediation.Classification.partialTranspose ρ.matrix) = 1 := ρ.trace_one
  rw [negativity_eq_sum_negative _ positive.isHermitian trace]
  apply Finset.sum_eq_zero
  intro i _
  exact max_eq_left (neg_nonpos.mpr (positive.eigenvalues_nonneg i))

theorem withEmptyWord_entanglementSignal (m : Model)
    (hsep : Mediation.Classification.SeparableMatrix m.point.matter.matrix) :
    entanglementSignal (withEmptyWord m) = 0 := by
  have hmat :
      (FrozenCarrier.nativeOutput (withEmptyWord m).core
          (withEmptyWord m).point).marginalRight.matrix = m.point.matter.matrix := by
    ext a b
    change (partialTraceRight
      ((1 : CMatrix _ _) * (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix) *
        (1 : CMatrix _ _)ᴴ)) a b = m.point.matter.matrix a b
    simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, partialTraceRight,
      Matrix.kroneckerMap_apply]
    rw [← Finset.mul_sum]
    have htr : ∑ i : Fin m.core.mediatorSize, m.point.mediator.matrix i i = 1 :=
      m.point.mediator.trace_one
    rw [htr, mul_one]
  unfold entanglementSignal
  rw [hmat]
  exact negativity_zero_of_separable m.point.matter hsep

theorem withEmptyWord_admitted (r : Row) (m : Model) (hq : m.core.background = .quantum)
    (hadmit : admitted r m) : admitted r (withEmptyWord m) := by
  refine ⟨?_, ?_, hadmit.2.2.1, fun _ h => (List.not_mem_nil h).elim⟩
  · unfold FrozenCarrier.retainedModelClass
    simp only [withEmptyWord, hq]
  · exact hadmit.2.1

/-! ## Section 3: Exact rational enclosures for base witness models -/

/-- Rational branch enclosure for `OriginalFourthRowSet.joinModel`, whose
branch `0` has mass `1` and `|CHSH| = √2 ∈ [1, 3/2]`, and branch `1` has mass `0`
and score `0`. -/
def joinNegBranches : Records.Temporal := fun z =>
  if z = 0 then ⟨⟨1, 1⟩, ⟨1, 3 / 2⟩⟩ else ⟨⟨0, 0⟩, ⟨0, 0⟩⟩

private theorem selected_tensor_helper (m : Model) (p : FrozenCarrier.Preparation m.core)
    (S : CMatrix Process.Qubit Process.Qubit) (R : CMatrix Mediation.Classification.Path Mediation.Classification.Path)
    (density : (temporalDensity m p).matrix = S ⊗ₖ R) (z : Process.Qubit) :
    temporalSelected m p z =
      Matrix.trace (TemporalTest.orderProjector z * S * (TemporalTest.orderProjector z)ᴴ) • R := by
  change partialTraceRight
    ((((TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Mediation.Classification.Path Mediation.Classification.Path)) *
      (temporalDensity m p).matrix *
      (TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Mediation.Classification.Path Mediation.Classification.Path))ᴴ)).submatrix
        (Equiv.prodComm Process.Qubit Mediation.Classification.Path).symm
        (Equiv.prodComm Process.Qubit Mediation.Classification.Path).symm) = _
  rw [density, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  change (∑ c : Process.Qubit, (TemporalTest.orderProjector z * S *
    (TemporalTest.orderProjector z)ᴴ) c c * R i j) = _
  exact (Finset.sum_mul _ _ _).symm

private theorem joinModel_bell_values (z : Fin 2) :
    bellMass OriginalFourthRowSet.joinModel OriginalFourthRowSet.joinModel.point z =
      (if z = 0 then 1 else 0) ∧
    |bellScore OriginalFourthRowSet.joinModel OriginalFourthRowSet.joinModel.point z| =
      (if z = 0 then Real.sqrt 2 else 0) := by
  let rho0 : Density Mediation.Classification.Path :=
    Density.basis ((0, 0) : Mediation.Classification.Path)
  have hsel : ∀ w : Process.Qubit,
      temporalSelected OriginalFourthRowSet.joinModel OriginalFourthRowSet.joinModel.point w =
        if w = 0 then rho0.matrix else 0 := by
    intro w
    have old := PositivePackage.Physics.temporal_selected w
    rw [selected_tensor_helper _ _ _ _ PositivePackage.Physics.temporal_density w] at old
    have scalar := congrArg Matrix.trace old
    rw [Matrix.trace_smul, Mediation.Classification.productInput.trace_one, smul_eq_mul, mul_one] at scalar
    have hdens :
        (temporalDensity OriginalFourthRowSet.joinModel OriginalFourthRowSet.joinModel.point).matrix =
          Process.WitnessModel.control.matrix ⊗ₖ rho0.matrix := by
      change (1 : CMatrix (Process.Qubit × Mediation.Classification.Path)
          (Process.Qubit × Mediation.Classification.Path)) *
        ((FrozenCarrier.orderControl PositiveBusBridge.core
          OriginalFourthRowSet.joinModel.point).matrix ⊗ₖ rho0.matrix) * 1ᴴ = _
      rw [PositiveBusBridge.control_matrix]
      simp
      rfl
    rw [selected_tensor_helper OriginalFourthRowSet.joinModel OriginalFourthRowSet.joinModel.point _ _ hdens w]
    by_cases hw : w = 0
    · simp [hw, Mediation.Classification.productInput.trace_one] at scalar
      simp [hw, scalar]
    · simp [hw] at scalar
      simp [hw, scalar]
  have hmass : ∀ w : Process.Qubit,
      bellMass OriginalFourthRowSet.joinModel OriginalFourthRowSet.joinModel.point w =
        if w = 0 then 1 else 0 := by
    intro w
    change (Matrix.trace (temporalSelected OriginalFourthRowSet.joinModel
      OriginalFourthRowSet.joinModel.point w)).re = _
    rw [hsel w]
    split_ifs
    · simp [rho0.trace_one]
    · simp
  have hscore0 :
      (Matrix.trace (TemporalTest.chshOperator * rho0.matrix)).re =
          -Real.sqrt 2 := by
    rw [show rho0.matrix = Matrix.single ((0, 0) : Mediation.Classification.Path) (0, 0) (1 : ℂ)
      from Density.basis_matrix _, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
    have square : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    norm_num [TemporalTest.chshOperator, TemporalTest.c10, TemporalTest.c11, TemporalTest.c20,
      TemporalTest.c21, TemporalTest.y, TemporalTest.z, Mediation.Classification.pauliZ,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul, ← Complex.ofReal_inv]
    field_simp
    nlinarith [square]
  refine ⟨hmass z, ?_⟩
  fin_cases z
  · change |(Matrix.trace (TemporalTest.chshOperator *
        temporalSelected OriginalFourthRowSet.joinModel
          OriginalFourthRowSet.joinModel.point 0)).re /
        (Matrix.trace (temporalSelected OriginalFourthRowSet.joinModel
          OriginalFourthRowSet.joinModel.point 0)).re| = _
    rw [hsel 0, if_pos rfl, rho0.trace_one, Complex.one_re, div_one, hscore0, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    simp
  · change |(Matrix.trace (TemporalTest.chshOperator *
        temporalSelected OriginalFourthRowSet.joinModel
          OriginalFourthRowSet.joinModel.point 1)).re /
        (Matrix.trace (temporalSelected OriginalFourthRowSet.joinModel
          OriginalFourthRowSet.joinModel.point 1)).re| = _
    rw [hsel 1]
    simp

private theorem joinModel_branch_enclosure (z : Fin 2) :
    (joinNegBranches z).mass.Covers
      (bellMass OriginalFourthRowSet.joinModel OriginalFourthRowSet.joinModel.point z) ∧
    (joinNegBranches z).absCHSH.Covers
      |bellScore OriginalFourthRowSet.joinModel OriginalFourthRowSet.joinModel.point z| := by
  obtain ⟨hm, hs⟩ := joinModel_bell_values z
  rw [hm, hs]
  fin_cases z
  · have hsq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg 2
    constructor
    · norm_num [joinNegBranches, Records.Interval.Covers]
    · simp only [joinNegBranches, Records.Interval.Covers]
      constructor
      · norm_num
      · norm_num; nlinarith
  · norm_num [joinNegBranches, Records.Interval.Covers]

/-- Helper for mechanism evidence corresponding to a target mechanism coordinate. -/
def evidenceOf (mech : Mechanism) : Records.MechanismEvidence :=
  match mech with
  | .seqAGBG => ⟨some false, some true, some true⟩
  | .direct => ⟨some true, some true, some true⟩
  | .unresolved => ⟨none, none, none⟩

theorem mechanism_evidenceOf (mech : Mechanism) :
    Records.mechanism (evidenceOf mech) = mech := by
  cases mech <;> rfl

/-- Helper building a valid symbolic raw record from its exact interval slots. -/
def mkGoodRecord (src proto : String)
    (force neg spec : Option Records.Interval)
    (branches : Option Records.Temporal)
    (mech : Mechanism) (comp : Comparator) : Records.RawRecord where
  version := 1
  domain := .symbolicRow
  sourceIdentifier := src
  protocolIdentifier := proto
  failedProtocol := false
  confidenceFailure := declaredAlpha
  errorModel := .simultaneous
  fieldFailure := fun _ => 0
  force := force
  negativity := neg
  branches := branches
  spectrum := spec
  mechanismEvidence := evidenceOf mech
  comparator := comp
  trustedInstruments := true
  freeChoices := true
  localizedEvents := true
  sameMediator := true

private theorem mkGoodRecord_valid (src proto : String)
    (force neg spec : Option Records.Interval)
    (branches : Option Records.Temporal)
    (mech : Mechanism) (comp : Comparator)
    (hf : Records.optionWellFormed force)
    (hg : Records.optionWellFormed neg)
    (hs : Records.optionWellFormed spec)
    (hb : match branches with
      | none => True
      | some a => ∀ z, (a z).mass.WellFormed ∧ (a z).absCHSH.WellFormed) :
    Records.invalidReason (mkGoodRecord src proto force neg spec branches mech comp) = none := by
  have hconf : Records.confidenceWellFormed (mkGoodRecord src proto force neg spec branches mech comp) := by
    norm_num [Records.confidenceWellFormed, mkGoodRecord, declaredAlpha]
  have hint : Records.intervalsWellFormed (mkGoodRecord src proto force neg spec branches mech comp) :=
    ⟨hf, hg, hs, hb⟩
  have hv : (mkGoodRecord src proto force neg spec branches mech comp).version = 1 := rfl
  have hfail : (mkGoodRecord src proto force neg spec branches mech comp).failedProtocol = false := rfl
  simp [Records.invalidReason, hv, hfail, hconf, hint]

private def spectrumInterval : Tri → Option Records.Interval
  | .pos => some ⟨3 / 100000000, 3 / 100000000⟩
  | .neg => some ⟨0, 0⟩
  | .unknown => none

private theorem spectrumInterval_wf (h : Tri) :
    Records.optionWellFormed (spectrumInterval h) := by
  cases h <;> norm_num [spectrumInterval, Records.optionWellFormed, Records.Interval.WellFormed]

private theorem spectrumInterval_scalar (h : Tri) :
    Records.scalar (spectrumInterval h) (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) = h := by
  cases h <;> norm_num [spectrumInterval, Records.scalar]

private theorem spectrumInterval_measures (h : Tri) (hk : h ≠ .unknown) :
    Measures (spectrumInterval h) uniformResolution.spectrum := by
  cases h with
  | pos => exact ⟨⟨3 / 100000000, 3 / 100000000⟩, rfl, by norm_num [uniformResolution]⟩
  | neg => exact ⟨⟨0, 0⟩, rfl, by norm_num [uniformResolution]⟩
  | unknown => exact (hk rfl).elim

private theorem branchData_wf :
    ∀ z, (HeadlineEmpiricalReturn.branchData z).mass.WellFormed ∧
      (HeadlineEmpiricalReturn.branchData z).absCHSH.WellFormed := by
  intro z
  fin_cases z <;> norm_num [HeadlineEmpiricalReturn.branchData, Records.Interval.WellFormed]

private theorem branchData_width :
    ∀ z, ((HeadlineEmpiricalReturn.branchData z).mass.hi -
        (HeadlineEmpiricalReturn.branchData z).mass.lo ≤ uniformResolution.mass) ∧
      ((HeadlineEmpiricalReturn.branchData z).absCHSH.hi -
        (HeadlineEmpiricalReturn.branchData z).absCHSH.lo ≤ uniformResolution.absCHSH) := by
  intro z
  fin_cases z <;> norm_num [HeadlineEmpiricalReturn.branchData, uniformResolution]

private theorem branchData_temporal :
    Records.temporal true (some HeadlineEmpiricalReturn.branchData) = .pos := by
  norm_num [Records.temporal, Records.temporalPositive, HeadlineEmpiricalReturn.branchData,
    Fin.exists_fin_two]

private theorem joinNegBranches_wf :
    ∀ z, (joinNegBranches z).mass.WellFormed ∧ (joinNegBranches z).absCHSH.WellFormed := by
  intro z
  fin_cases z <;> norm_num [joinNegBranches, Records.Interval.WellFormed]

private theorem joinNegBranches_width :
    ∀ z, ((joinNegBranches z).mass.hi - (joinNegBranches z).mass.lo ≤ uniformResolution.mass) ∧
      ((joinNegBranches z).absCHSH.hi - (joinNegBranches z).absCHSH.lo ≤ uniformResolution.absCHSH) := by
  intro z
  fin_cases z <;> norm_num [joinNegBranches, uniformResolution]

private theorem joinNegBranches_temporal :
    Records.temporal true (some joinNegBranches) = .neg := by
  norm_num [Records.temporal, Records.temporalPositive, Records.temporalNegative, joinNegBranches,
    Fin.exists_fin_two, Fin.forall_fin_two]

private def posZeroBranches : Records.Temporal := fun z =>
  ⟨if z = 0 then ⟨1, 1⟩ else ⟨0, 0⟩, ⟨0, 0⟩⟩

private theorem posZeroBranches_wf :
    ∀ z, (posZeroBranches z).mass.WellFormed ∧ (posZeroBranches z).absCHSH.WellFormed := by
  intro z
  fin_cases z <;> norm_num [posZeroBranches, Records.Interval.WellFormed]

private theorem posZeroBranches_width :
    ∀ z, ((posZeroBranches z).mass.hi - (posZeroBranches z).mass.lo ≤ uniformResolution.mass) ∧
      ((posZeroBranches z).absCHSH.hi - (posZeroBranches z).absCHSH.lo ≤ uniformResolution.absCHSH) := by
  intro z
  fin_cases z <;> norm_num [posZeroBranches, uniformResolution]

private theorem posZeroBranches_temporal :
    Records.temporal true (some posZeroBranches) = .neg := by
  norm_num [Records.temporal, Records.temporalPositive, Records.temporalNegative, posZeroBranches,
    Fin.exists_fin_two, Fin.forall_fin_two]

/-! ## Section 4: Concrete witness models for the 5 §6.2 target families -/

/-- Family 1 (`sharedPositive`): `OriginalTOPlusCore.model` (or with noise attached for `hybrid = .pos`). -/
def sharedPositiveModel (hybrid : Tri) : Model :=
  match hybrid with
  | .pos => OriginalCQPositiveRowSet.attachNoise OriginalTOPlusCore.model
  | .neg | .unknown => OriginalTOPlusCore.model

/-- Family 3 (`positiveHybrid`, `order = .pos`): empty native word on noise-attached `OriginalTOPlusCore.model`. -/
def positiveHybridOrderPosBase : Model :=
  withEmptyWord (OriginalCQPositiveRowSet.attachNoise OriginalTOPlusCore.model)

/-- Family 3 (`positiveHybrid`): concrete compatible model for every `(mechanism, order)`. -/
def positiveHybridModel (mech : Mechanism) (ord : Tri) : Model :=
  let base := match ord with
    | .pos => positiveHybridOrderPosBase
    | .neg | .unknown => OriginalCQPositiveRowSet.attachNoise OriginalFourthRowSet.joinModel
  match mech with
  | .direct => withDirect base
  | .seqAGBG | .unresolved => base

/-- Family 4 (`lawfulWeak`): concrete compatible model for every `mechanism`. -/
def lawfulWeakModel (mech : Mechanism) : Model :=
  match mech with
  | .direct => withDirect OriginalFourthRowSet.joinModel
  | .seqAGBG | .unresolved => OriginalFourthRowSet.joinModel

/-- Family 5 (`upperBound`): concrete compatible model for every `mechanism`. -/
def upperBoundModel (mech : Mechanism) : Model :=
  let base := OriginalFifthRowSet.calibrated OriginalFourthRowSet.joinModel
  match mech with
  | .direct => withDirect base
  | .seqAGBG | .unresolved => base

/-- Concrete finite index over all 43 rows in the five §6.2 target families. -/
inductive ProtocolId where
  | sharedPositive (hybrid : Tri)
  | undetectedOrder
  | positiveHybrid (mechanism : Mechanism) (order : Tri)
  | lawfulWeak (mechanism : Mechanism) (comparator : Comparator)
  | upperBound (mechanism : Mechanism) (comparator : Comparator)
  deriving DecidableEq

/-- Exact target row associated with each of the 43 protocol indices. -/
def ProtocolId.row : ProtocolId → Row
  | .sharedPositive hyb => ⟨.pos, .seqAGBG, .pos, .pos, hyb, .gpt⟩
  | .undetectedOrder => PositivePackage.Physics.row
  | .positiveHybrid mech ord => ⟨.pos, mech, .neg, ord, .pos, .gpt⟩
  | .lawfulWeak mech comp => ⟨.pos, mech, .neg, .neg, .neg, comp⟩
  | .upperBound mech comp => ⟨.neg, mech, .neg, .neg, .neg, comp⟩

/-- Surjection from the 43 `ProtocolId` constructors onto all rows contained in
any of the five §6.2 `TargetFamily`s. -/
theorem target_family_to_id (family : TargetFamily) (r : Row) (hr : family.Contains r) :
    ∃ i : ProtocolId, i.row = r := by
  rcases r with ⟨med, mech, gie, ord, hyb, comp⟩
  cases family with
  | sharedPositive =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hr
    exact ⟨.sharedPositive hyb, rfl⟩
  | undetectedOrder =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hr
    exact ⟨.undetectedOrder, rfl⟩
  | positiveHybrid =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    exact ⟨.positiveHybrid mech ord, rfl⟩
  | lawfulWeak =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    exact ⟨.lawfulWeak mech comp, rfl⟩
  | upperBound =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    exact ⟨.upperBound mech comp, rfl⟩

/-- Concrete model attached to each of the 43 protocols. -/
def ProtocolId.model : ProtocolId → Model
  | .sharedPositive hyb => sharedPositiveModel hyb
  | .undetectedOrder => PositivePackage.Frame.model
  | .positiveHybrid mech ord => positiveHybridModel mech ord
  | .lawfulWeak mech _ => lawfulWeakModel mech
  | .upperBound mech _ => upperBoundModel mech

/-- Concrete valid enclosing raw record attached to each of the 43 protocols. -/
def ProtocolId.goodRecord : ProtocolId → Records.RawRecord
  | .sharedPositive hyb =>
    mkGoodRecord "V2.V.ADEQUACY sharedPositive witness" "calibrated two-outcome sharedPositive protocol"
      (some ⟨1, 1⟩) (some ⟨1 / 2, 1 / 2⟩) (spectrumInterval hyb)
      (some HeadlineEmpiricalReturn.branchData) .seqAGBG .gpt
  | .undetectedOrder =>
    mkGoodRecord "V2.V.ADEQUACY undetectedOrder witness" "calibrated two-outcome undetectedOrder protocol"
      (some ⟨1, 1⟩) (some ⟨1 / 2, 1 / 2⟩) (some ⟨0, 0⟩)
      (some posZeroBranches) .seqAGBG .gpt
  | .positiveHybrid mech ord =>
    let br : Option Records.Temporal := match ord with
      | .pos => some HeadlineEmpiricalReturn.branchData
      | .neg => some joinNegBranches
      | .unknown => none
    mkGoodRecord "V2.V.ADEQUACY positiveHybrid witness" "calibrated two-outcome positiveHybrid protocol"
      (some ⟨1, 1⟩) (some ⟨0, 0⟩) (some ⟨3 / 100000000, 3 / 100000000⟩)
      br mech .gpt
  | .lawfulWeak mech comp =>
    mkGoodRecord "V2.V.ADEQUACY lawfulWeak witness" "calibrated two-outcome lawfulWeak protocol"
      (some ⟨1, 1⟩) (some ⟨0, 0⟩) (some ⟨0, 0⟩)
      (some joinNegBranches) mech comp
  | .upperBound mech comp =>
    mkGoodRecord "V2.V.ADEQUACY upperBound witness" "calibrated two-outcome upperBound protocol"
      (some ⟨0, 1 / 100⟩) (some ⟨0, 0⟩) (some ⟨0, 0⟩)
      (some joinNegBranches) mech comp

/-- The 43 calibrated protocols covering all five §6.2 target families. -/
def protocolOf (i : ProtocolId) : Protocol.{0} :=
  mkProtocol i.model i.row i.goodRecord

/-- Uniform preregistered resolution map for `AdequacyProtocolCoverage`. -/
def declaredWidths : ProtocolId → Row → Resolution := fun _ _ => uniformResolution

/-! ### Helper proofs for each of the 5 families -/

private theorem attachNoise_admitted (r : Row) (m : Model) (h : admitted r m) :
    admitted r (OriginalCQPositiveRowSet.attachNoise m) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro q hq
  exact h.2.2.2 q hq

private theorem attachNoise_hybridCoupling (m : Model)
    (hmass : m.force.massA = 1) (hsep : m.force.separation = 1) :
    HybridCouplingLaw (OriginalCQPositiveRowSet.attachNoise m) :=
  ⟨hmass.symm, hsep.symm, trivial⟩

private theorem calibrated_admitted (r : Row) (m : Model) (h : admitted r m) :
    admitted r (OriginalFifthRowSet.calibrated m) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro q hq
  exact h.2.2.2 q hq

private theorem calibrated_newton (m : Model) (h : NewtonSourceLaw m.force) :
    NewtonSourceLaw (OriginalFifthRowSet.calibrated m).force :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, mul_pos (by norm_num) h.2.2.2.2.1, h.2.2.2.2.2⟩

private theorem calibrated_generator (m : Model) (h : GeneratorLaw m) :
    GeneratorLaw (OriginalFifthRowSet.calibrated m) := h

private theorem calibrated_hybridCoupling (m : Model) (h : HybridCouplingLaw m) :
    HybridCouplingLaw (OriginalFifthRowSet.calibrated m) := h

private theorem mechanismCovers_of_seqAGBG (mech : Mechanism) (m : Model)
    (hnone : m.core.direct = none)
    (hsep : Mediation.Classification.SeparableMatrix m.point.matter.matrix)
    (hne : mech ≠ .direct) :
    Records.MechanismCovers (evidenceOf mech) m := by
  cases mech with
  | seqAGBG => exact ⟨hnone, fun _ => hsep⟩
  | direct => exact (hne rfl).elim
  | unresolved => exact ⟨trivial, fun h => by cases h⟩

private theorem mechanismCovers_of_direct (m : Model)
    (hsep : Mediation.Classification.SeparableMatrix m.point.matter.matrix) :
    Records.MechanismCovers (evidenceOf .direct) (withDirect m) :=
  ⟨⟨idDirect, rfl⟩, fun _ => hsep⟩

private theorem toPlus_source_facts :
    admitted OriginalTOPlusCore.row OriginalTOPlusCore.model ∧
    NewtonSourceLaw OriginalTOPlusCore.model.force ∧
    GeneratorLaw OriginalTOPlusCore.model ∧
    ZychPrimitiveLaw OriginalTOPlusCore.model.temporal ∧
    TemporalAttachmentLaw OriginalTOPlusCore.model ∧
    SharedWordLaw OriginalTOPlusCore.model ∧
    SpectralLaw OriginalTOPlusCore.model.spectral ∧
    HybridCouplingLaw OriginalTOPlusCore.model ∧
    Mediation.Classification.SeparableMatrix OriginalTOPlusCore.model.point.matter.matrix := by
  have hc := OriginalTOPlusCore.actual_compatible
  exact ⟨hc.1, hc.2.1.2.1, hc.2.1.2.2.1, (hc.2.1.2.2.2.1 (by intro h; cases h)).1,
    (hc.2.1.2.2.2.1 (by intro h; cases h)).2.1, OriginalTOPlusCore.actual_shared_temporal,
    OriginalNullWitness.actual_spectral_law, ⟨rfl, rfl, trivial⟩,
    Mediation.Classification.productInput_separable⟩

private theorem joinModel_source_facts :
    admitted (OriginalClassicalMediator.row .gpt) OriginalFourthRowSet.joinModel ∧
    NewtonSourceLaw OriginalFourthRowSet.joinModel.force ∧
    GeneratorLaw OriginalFourthRowSet.joinModel ∧
    ZychPrimitiveLaw OriginalFourthRowSet.joinModel.temporal ∧
    TemporalAttachmentLaw OriginalFourthRowSet.joinModel ∧
    SharedWordLaw OriginalFourthRowSet.joinModel ∧
    SpectralLaw OriginalFourthRowSet.joinModel.spectral ∧
    HybridCouplingLaw OriginalFourthRowSet.joinModel ∧
    Mediation.Classification.SeparableMatrix OriginalFourthRowSet.joinModel.point.matter.matrix := by
  have hc := OriginalFourthRowSet.actual_join_compatible .gpt
  exact ⟨hc.1, hc.2.1.2.1, hc.2.1.2.2.1, (hc.2.1.2.2.2.1 (by intro h; cases h)).1,
    (hc.2.1.2.2.2.1 (by intro h; cases h)).2.1, OriginalFourthRowSet.actual_join.1,
    (hc.2.1.2.2.2.2 (by intro h; cases h)).1, (hc.2.1.2.2.2.2 (by intro h; cases h)).2,
    (hc.2.1.2.2.2.1 (by intro h; cases h)).2.2⟩

private theorem joinModel_entanglement_zero :
    entanglementSignal OriginalFourthRowSet.joinModel = 0 := by
  have hcz :
      PositiveBusBridge.cz *
        (Density.basis ((0, 0) : Mediation.Classification.Path)).matrix *
          PositiveBusBridge.czᴴ =
        (Density.basis ((0, 0) : Mediation.Classification.Path)).matrix := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [PositiveBusBridge.cz, Mediation.FixedMediatorWords.RetainedQubitFamilies.phaseSign,
        Density.basis_matrix, Matrix.diagonal_apply, Matrix.single_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  change negativity (Mediation.Classification.partialTranspose
    (FrozenCarrier.nativeOutput PositiveBusBridge.core
      OriginalFourthRowSet.joinModel.point).marginalRight.matrix) = 0
  rw [PositiveBusBridge.native_matter]
  change negativity (Mediation.Classification.partialTranspose
    (PositiveBusBridge.cz *
      (Density.basis ((0, 0) : Mediation.Classification.Path)).matrix *
        PositiveBusBridge.czᴴ)) = 0
  rw [hcz]
  exact negativity_zero_of_separable _ joinModel_source_facts.2.2.2.2.2.2.2.2

private theorem goodRecord_classifies (i : ProtocolId) :
    Records.classify i.goodRecord = .valid i.row := by
  have hreadyB : (Records.ErrorModel.simultaneous != Records.ErrorModel.unvalidated) = true := rfl
  cases i with
  | sharedPositive hyb =>
    have hinv : Records.invalidReason (ProtocolId.sharedPositive hyb).goodRecord = none :=
      mkGoodRecord_valid _ _ (some ⟨1, 1⟩) (some ⟨1 / 2, 1 / 2⟩)
        (spectrumInterval hyb) (some HeadlineEmpiricalReturn.branchData) .seqAGBG .gpt
        (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
        (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
        (spectrumInterval_wf hyb) branchData_wf
    have hrow : Records.rowOf (ProtocolId.sharedPositive hyb).goodRecord =
        (ProtocolId.sharedPositive hyb).row := by
      simp only [ProtocolId.goodRecord, ProtocolId.row, Records.rowOf, mkGoodRecord, Records.ready,
        Records.temporalReady, hreadyB, Bool.and_self, if_true, mechanism_evidenceOf,
        branchData_temporal, spectrumInterval_scalar]
      congr 1 <;> norm_num [Records.scalar]
    simp only [Records.classify, hinv]
    exact congrArg Records.Result.valid hrow
  | undetectedOrder =>
    have hinv : Records.invalidReason ProtocolId.undetectedOrder.goodRecord = none :=
      mkGoodRecord_valid _ _ (some ⟨1, 1⟩) (some ⟨1 / 2, 1 / 2⟩)
        (some ⟨0, 0⟩) (some posZeroBranches) .seqAGBG .gpt
        (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
        (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
        (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
        posZeroBranches_wf
    have hrow : Records.rowOf ProtocolId.undetectedOrder.goodRecord =
        ProtocolId.undetectedOrder.row := by
      simp only [ProtocolId.goodRecord, ProtocolId.row, PositivePackage.Physics.row, Records.rowOf,
        mkGoodRecord, Records.ready, Records.temporalReady, hreadyB, Bool.and_self, if_true,
        mechanism_evidenceOf, posZeroBranches_temporal]
      congr 1 <;> norm_num [Records.scalar]
    simp only [Records.classify, hinv]
    exact congrArg Records.Result.valid hrow
  | positiveHybrid mech ord =>
    cases ord with
    | pos =>
      have hinv : Records.invalidReason (ProtocolId.positiveHybrid mech .pos).goodRecord = none :=
        mkGoodRecord_valid _ _ (some ⟨1, 1⟩) (some ⟨0, 0⟩)
          (some ⟨3 / 100000000, 3 / 100000000⟩) (some HeadlineEmpiricalReturn.branchData) mech .gpt
          (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
          (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
          (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
          branchData_wf
      have hrow : Records.rowOf (ProtocolId.positiveHybrid mech .pos).goodRecord =
          (ProtocolId.positiveHybrid mech .pos).row := by
        simp only [ProtocolId.goodRecord, ProtocolId.row, Records.rowOf, mkGoodRecord, Records.ready,
          Records.temporalReady, hreadyB, Bool.and_self, if_true, mechanism_evidenceOf,
          branchData_temporal]
        congr 1 <;> norm_num [Records.scalar]
      simp only [Records.classify, hinv]
      exact congrArg Records.Result.valid hrow
    | neg =>
      have hinv : Records.invalidReason (ProtocolId.positiveHybrid mech .neg).goodRecord = none :=
        mkGoodRecord_valid _ _ (some ⟨1, 1⟩) (some ⟨0, 0⟩)
          (some ⟨3 / 100000000, 3 / 100000000⟩) (some joinNegBranches) mech .gpt
          (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
          (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
          (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
          joinNegBranches_wf
      have hrow : Records.rowOf (ProtocolId.positiveHybrid mech .neg).goodRecord =
          (ProtocolId.positiveHybrid mech .neg).row := by
        simp only [ProtocolId.goodRecord, ProtocolId.row, Records.rowOf, mkGoodRecord, Records.ready,
          Records.temporalReady, hreadyB, Bool.and_self, if_true, mechanism_evidenceOf,
          joinNegBranches_temporal]
        congr 1 <;> norm_num [Records.scalar]
      simp only [Records.classify, hinv]
      exact congrArg Records.Result.valid hrow
    | unknown =>
      have hinv : Records.invalidReason (ProtocolId.positiveHybrid mech .unknown).goodRecord = none :=
        mkGoodRecord_valid _ _ (some ⟨1, 1⟩) (some ⟨0, 0⟩)
          (some ⟨3 / 100000000, 3 / 100000000⟩) none mech .gpt
          (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
          (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
          (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
          trivial
      have hrow : Records.rowOf (ProtocolId.positiveHybrid mech .unknown).goodRecord =
          (ProtocolId.positiveHybrid mech .unknown).row := by
        simp only [ProtocolId.goodRecord, ProtocolId.row, Records.rowOf, mkGoodRecord, Records.ready,
          Records.temporalReady, hreadyB, Bool.and_self, if_true, mechanism_evidenceOf,
          Records.temporal]
        congr 1 <;> norm_num [Records.scalar]
      simp only [Records.classify, hinv]
      exact congrArg Records.Result.valid hrow
  | lawfulWeak mech comp =>
    have hinv : Records.invalidReason (ProtocolId.lawfulWeak mech comp).goodRecord = none :=
      mkGoodRecord_valid _ _ (some ⟨1, 1⟩) (some ⟨0, 0⟩)
        (some ⟨0, 0⟩) (some joinNegBranches) mech comp
        (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
        (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
        (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
        joinNegBranches_wf
    have hrow : Records.rowOf (ProtocolId.lawfulWeak mech comp).goodRecord =
        (ProtocolId.lawfulWeak mech comp).row := by
      simp only [ProtocolId.goodRecord, ProtocolId.row, Records.rowOf, mkGoodRecord, Records.ready,
        Records.temporalReady, hreadyB, Bool.and_self, if_true, mechanism_evidenceOf,
        joinNegBranches_temporal]
      congr 1 <;> norm_num [Records.scalar]
    simp only [Records.classify, hinv]
    exact congrArg Records.Result.valid hrow
  | upperBound mech comp =>
    have hinv : Records.invalidReason (ProtocolId.upperBound mech comp).goodRecord = none :=
      mkGoodRecord_valid _ _ (some ⟨0, 1 / 100⟩) (some ⟨0, 0⟩)
        (some ⟨0, 0⟩) (some joinNegBranches) mech comp
        (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
        (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
        (by norm_num [Records.optionWellFormed, Records.Interval.WellFormed])
        joinNegBranches_wf
    have hrow : Records.rowOf (ProtocolId.upperBound mech comp).goodRecord =
        (ProtocolId.upperBound mech comp).row := by
      simp only [ProtocolId.goodRecord, ProtocolId.row, Records.rowOf, mkGoodRecord, Records.ready,
        Records.temporalReady, hreadyB, Bool.and_self, if_true, mechanism_evidenceOf,
        joinNegBranches_temporal]
      congr 1 <;> norm_num [Records.scalar]
    simp only [Records.classify, hinv]
    exact congrArg Records.Result.valid hrow

private theorem goodRecord_testsPresent (i : ProtocolId) :
    TestsPresent i.row i.goodRecord uniformResolution := by
  have hready : Records.ErrorModel.simultaneous ≠ Records.ErrorModel.unvalidated := by
    intro h; cases h
  cases i with
  | sharedPositive hyb =>
    refine ⟨by simp [ProtocolId.goodRecord, mkGoodRecord, Records.ready, hready],
      fun _ => ⟨⟨1, 1⟩, rfl, by norm_num [uniformResolution]⟩,
      fun _ => ⟨⟨1 / 2, 1 / 2⟩, rfl, by norm_num [uniformResolution]⟩,
      fun _ => ⟨by simp [ProtocolId.goodRecord, mkGoodRecord, Records.temporalReady,
          Records.ready, hready],
        ⟨HeadlineEmpiricalReturn.branchData, rfl, branchData_width⟩⟩,
      fun hk => spectrumInterval_measures hyb hk,
      fun _ => mechanism_evidenceOf .seqAGBG⟩
  | undetectedOrder =>
    refine ⟨by simp [ProtocolId.goodRecord, mkGoodRecord, Records.ready, hready],
      fun _ => ⟨⟨1, 1⟩, rfl, by norm_num [uniformResolution]⟩,
      fun _ => ⟨⟨1 / 2, 1 / 2⟩, rfl, by norm_num [uniformResolution]⟩,
      fun _ => ⟨by simp [ProtocolId.goodRecord, mkGoodRecord, Records.temporalReady,
          Records.ready, hready],
        ⟨posZeroBranches, rfl, posZeroBranches_width⟩⟩,
      fun _ => ⟨⟨0, 0⟩, rfl, by norm_num [uniformResolution]⟩,
      fun _ => mechanism_evidenceOf .seqAGBG⟩
  | positiveHybrid mech ord =>
    refine ⟨by simp [ProtocolId.goodRecord, mkGoodRecord, Records.ready, hready],
      fun _ => ⟨⟨1, 1⟩, rfl, by norm_num [uniformResolution]⟩,
      fun _ => ⟨⟨0, 0⟩, rfl, by norm_num [uniformResolution]⟩,
      ?_,
      fun _ => ⟨⟨3 / 100000000, 3 / 100000000⟩, rfl, by norm_num [uniformResolution]⟩,
      fun _ => mechanism_evidenceOf mech⟩
    intro hk
    cases ord with
    | pos =>
      exact ⟨by simp [ProtocolId.goodRecord, mkGoodRecord, Records.temporalReady,
          Records.ready, hready],
        ⟨HeadlineEmpiricalReturn.branchData, rfl, branchData_width⟩⟩
    | neg =>
      exact ⟨by simp [ProtocolId.goodRecord, mkGoodRecord, Records.temporalReady,
          Records.ready, hready],
        ⟨joinNegBranches, rfl, joinNegBranches_width⟩⟩
    | unknown => exact (hk rfl).elim
  | lawfulWeak mech comp =>
    refine ⟨by simp [ProtocolId.goodRecord, mkGoodRecord, Records.ready, hready],
      fun _ => ⟨⟨1, 1⟩, rfl, by norm_num [uniformResolution]⟩,
      fun _ => ⟨⟨0, 0⟩, rfl, by norm_num [uniformResolution]⟩,
      fun _ => ⟨by simp [ProtocolId.goodRecord, mkGoodRecord, Records.temporalReady,
          Records.ready, hready],
        ⟨joinNegBranches, rfl, joinNegBranches_width⟩⟩,
      fun _ => ⟨⟨0, 0⟩, rfl, by norm_num [uniformResolution]⟩,
      fun _ => mechanism_evidenceOf mech⟩
  | upperBound mech comp =>
    refine ⟨by simp [ProtocolId.goodRecord, mkGoodRecord, Records.ready, hready],
      fun _ => ⟨⟨0, 1 / 100⟩, rfl, by norm_num [uniformResolution]⟩,
      fun _ => ⟨⟨0, 0⟩, rfl, by norm_num [uniformResolution]⟩,
      fun _ => ⟨by simp [ProtocolId.goodRecord, mkGoodRecord, Records.temporalReady,
          Records.ready, hready],
        ⟨joinNegBranches, rfl, joinNegBranches_width⟩⟩,
      fun _ => ⟨⟨0, 0⟩, rfl, by norm_num [uniformResolution]⟩,
      fun _ => mechanism_evidenceOf mech⟩

private theorem goodRecord_encloses (i : ProtocolId) :
    Records.Encloses i.goodRecord i.model := by
  cases i with
  | sharedPositive hyb =>
    cases hyb with
    | pos =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (⟨1, 1⟩ : Records.Interval).Covers (forceSignal OriginalTOPlusCore.model)
        rw [OriginalTOPlusCore.force_signal]; norm_num [Records.Interval.Covers]
      · change (⟨1 / 2, 1 / 2⟩ : Records.Interval).Covers (entanglementSignal OriginalTOPlusCore.model)
        rw [OriginalTOPlusCore.entanglement_signal]; norm_num [Records.Interval.Covers]
      · intro z
        change (HeadlineEmpiricalReturn.branchData z).mass.Covers
          (bellMass OriginalTOPlusCore.model OriginalTOPlusCore.model.point z) ∧
          (HeadlineEmpiricalReturn.branchData z).absCHSH.Covers
            |bellScore OriginalTOPlusCore.model OriginalTOPlusCore.model.point z|
        rw [OriginalTOPlusCore.actual_bell_mass, OriginalTOPlusCore.actual_bell_score]
        exact HeadlineEmpiricalReturn.rational_branch_enclosure z
      · change (⟨3 / 100000000, 3 / 100000000⟩ : Records.Interval).Covers
          (predictedPSD OriginalNoiseAlternative.Noise.spectral HybridSpectralTest.testedFrequency)
        rw [OriginalNoiseAlternative.Noise.tested_signal]; norm_num [Records.Interval.Covers]
    | neg =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (⟨1, 1⟩ : Records.Interval).Covers (forceSignal OriginalTOPlusCore.model)
        rw [OriginalTOPlusCore.force_signal]; norm_num [Records.Interval.Covers]
      · change (⟨1 / 2, 1 / 2⟩ : Records.Interval).Covers (entanglementSignal OriginalTOPlusCore.model)
        rw [OriginalTOPlusCore.entanglement_signal]; norm_num [Records.Interval.Covers]
      · intro z
        change (HeadlineEmpiricalReturn.branchData z).mass.Covers
          (bellMass OriginalTOPlusCore.model OriginalTOPlusCore.model.point z) ∧
          (HeadlineEmpiricalReturn.branchData z).absCHSH.Covers
            |bellScore OriginalTOPlusCore.model OriginalTOPlusCore.model.point z|
        rw [OriginalTOPlusCore.actual_bell_mass, OriginalTOPlusCore.actual_bell_score]
        exact HeadlineEmpiricalReturn.rational_branch_enclosure z
      · change (⟨0, 0⟩ : Records.Interval).Covers
          (predictedPSD OriginalNullWitness.spectral HybridSpectralTest.testedFrequency)
        rw [OriginalNullWitness.spectral_signal_zero]; norm_num [Records.Interval.Covers]
    | unknown =>
      refine ⟨?_, ?_, ?_, trivial⟩
      · change (⟨1, 1⟩ : Records.Interval).Covers (forceSignal OriginalTOPlusCore.model)
        rw [OriginalTOPlusCore.force_signal]; norm_num [Records.Interval.Covers]
      · change (⟨1 / 2, 1 / 2⟩ : Records.Interval).Covers (entanglementSignal OriginalTOPlusCore.model)
        rw [OriginalTOPlusCore.entanglement_signal]; norm_num [Records.Interval.Covers]
      · intro z
        change (HeadlineEmpiricalReturn.branchData z).mass.Covers
          (bellMass OriginalTOPlusCore.model OriginalTOPlusCore.model.point z) ∧
          (HeadlineEmpiricalReturn.branchData z).absCHSH.Covers
            |bellScore OriginalTOPlusCore.model OriginalTOPlusCore.model.point z|
        rw [OriginalTOPlusCore.actual_bell_mass, OriginalTOPlusCore.actual_bell_score]
        exact HeadlineEmpiricalReturn.rational_branch_enclosure z
  | undetectedOrder =>
    exact ActualObservationCertificateReturn.symbolic_record_encloses_join
  | positiveHybrid mech ord =>
    cases ord with
    | pos =>
      have hbase_ent : entanglementSignal positiveHybridOrderPosBase = 0 :=
        withEmptyWord_entanglementSignal _ Mediation.Classification.productInput_separable
      have hforce : forceSignal (positiveHybridModel mech .pos) = 1 := by
        cases mech <;> exact OriginalTOPlusCore.force_signal
      have hent : entanglementSignal (positiveHybridModel mech .pos) = 0 := by
        cases mech
        · exact hbase_ent
        · exact (withDirect_entanglementSignal _ rfl).trans hbase_ent
        · exact hbase_ent
      have hmass : ∀ z, bellMass (positiveHybridModel mech .pos)
          (positiveHybridModel mech .pos).point z = 1 / 2 := by
        intro z
        cases mech <;> exact OriginalTOPlusCore.actual_bell_mass z
      have hscore : ∀ z, bellScore (positiveHybridModel mech .pos)
          (positiveHybridModel mech .pos).point z = if z = 0 then -2 * Real.sqrt 2 else 0 := by
        intro z
        cases mech <;> exact OriginalTOPlusCore.actual_bell_score z
      have hpsd : predictedPSD (positiveHybridModel mech .pos).spectral
          HybridSpectralTest.testedFrequency = 3 / 100000000 := by
        cases mech <;> exact OriginalNoiseAlternative.Noise.tested_signal
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (⟨1, 1⟩ : Records.Interval).Covers (forceSignal (positiveHybridModel mech .pos))
        rw [hforce]; norm_num [Records.Interval.Covers]
      · change (⟨0, 0⟩ : Records.Interval).Covers (entanglementSignal (positiveHybridModel mech .pos))
        rw [hent]; norm_num [Records.Interval.Covers]
      · intro z
        change (HeadlineEmpiricalReturn.branchData z).mass.Covers
          (bellMass (positiveHybridModel mech .pos) (positiveHybridModel mech .pos).point z) ∧
          (HeadlineEmpiricalReturn.branchData z).absCHSH.Covers
            |bellScore (positiveHybridModel mech .pos) (positiveHybridModel mech .pos).point z|
        rw [hmass z, hscore z]
        exact HeadlineEmpiricalReturn.rational_branch_enclosure z
      · change (⟨3 / 100000000, 3 / 100000000⟩ : Records.Interval).Covers
          (predictedPSD (positiveHybridModel mech .pos).spectral HybridSpectralTest.testedFrequency)
        rw [hpsd]; norm_num [Records.Interval.Covers]
    | neg =>
      have hforce : forceSignal (positiveHybridModel mech .neg) = 1 := by
        cases mech <;> exact PositivePackage.Physics.actual_force_signal
      have hent : entanglementSignal (positiveHybridModel mech .neg) = 0 := by
        cases mech
        · exact joinModel_entanglement_zero
        · exact (withDirect_entanglementSignal _ rfl).trans joinModel_entanglement_zero
        · exact joinModel_entanglement_zero
      have hpsd : predictedPSD (positiveHybridModel mech .neg).spectral
          HybridSpectralTest.testedFrequency = 3 / 100000000 := by
        cases mech <;> exact OriginalNoiseAlternative.Noise.tested_signal
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (⟨1, 1⟩ : Records.Interval).Covers (forceSignal (positiveHybridModel mech .neg))
        rw [hforce]; norm_num [Records.Interval.Covers]
      · change (⟨0, 0⟩ : Records.Interval).Covers (entanglementSignal (positiveHybridModel mech .neg))
        rw [hent]; norm_num [Records.Interval.Covers]
      · intro z
        cases mech <;> exact joinModel_branch_enclosure z
      · change (⟨3 / 100000000, 3 / 100000000⟩ : Records.Interval).Covers
          (predictedPSD (positiveHybridModel mech .neg).spectral HybridSpectralTest.testedFrequency)
        rw [hpsd]; norm_num [Records.Interval.Covers]
    | unknown =>
      have hforce : forceSignal (positiveHybridModel mech .unknown) = 1 := by
        cases mech <;> exact PositivePackage.Physics.actual_force_signal
      have hent : entanglementSignal (positiveHybridModel mech .unknown) = 0 := by
        cases mech
        · exact joinModel_entanglement_zero
        · exact (withDirect_entanglementSignal _ rfl).trans joinModel_entanglement_zero
        · exact joinModel_entanglement_zero
      have hpsd : predictedPSD (positiveHybridModel mech .unknown).spectral
          HybridSpectralTest.testedFrequency = 3 / 100000000 := by
        cases mech <;> exact OriginalNoiseAlternative.Noise.tested_signal
      refine ⟨?_, ?_, trivial, ?_⟩
      · change (⟨1, 1⟩ : Records.Interval).Covers (forceSignal (positiveHybridModel mech .unknown))
        rw [hforce]; norm_num [Records.Interval.Covers]
      · change (⟨0, 0⟩ : Records.Interval).Covers (entanglementSignal (positiveHybridModel mech .unknown))
        rw [hent]; norm_num [Records.Interval.Covers]
      · change (⟨3 / 100000000, 3 / 100000000⟩ : Records.Interval).Covers
          (predictedPSD (positiveHybridModel mech .unknown).spectral HybridSpectralTest.testedFrequency)
        rw [hpsd]; norm_num [Records.Interval.Covers]
  | lawfulWeak mech comp =>
    have hforce : forceSignal (lawfulWeakModel mech) = 1 := by
      cases mech <;> exact PositivePackage.Physics.actual_force_signal
    have hent : entanglementSignal (lawfulWeakModel mech) = 0 := by
      cases mech
      · exact joinModel_entanglement_zero
      · exact (withDirect_entanglementSignal _ rfl).trans joinModel_entanglement_zero
      · exact joinModel_entanglement_zero
    have hpsd : predictedPSD (lawfulWeakModel mech).spectral
        HybridSpectralTest.testedFrequency = 0 := by
      cases mech <;> exact OriginalNullWitness.spectral_signal_zero _
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (⟨1, 1⟩ : Records.Interval).Covers (forceSignal (lawfulWeakModel mech))
      rw [hforce]; norm_num [Records.Interval.Covers]
    · change (⟨0, 0⟩ : Records.Interval).Covers (entanglementSignal (lawfulWeakModel mech))
      rw [hent]; norm_num [Records.Interval.Covers]
    · intro z
      cases mech <;> exact joinModel_branch_enclosure z
    · change (⟨0, 0⟩ : Records.Interval).Covers
        (predictedPSD (lawfulWeakModel mech).spectral HybridSpectralTest.testedFrequency)
      rw [hpsd]; norm_num [Records.Interval.Covers]
  | upperBound mech comp =>
    have hcal_force :
        forceSignal (OriginalFifthRowSet.calibrated OriginalFourthRowSet.joinModel) = 1 / 100 := by
      rw [OriginalFifthRowSet.calibration_signal]
      change forceSignal PositivePackage.Physics.model / 100 = 1 / 100
      rw [PositivePackage.Physics.actual_force_signal]
    have hforce : forceSignal (upperBoundModel mech) = 1 / 100 := by
      cases mech <;> exact hcal_force
    have hent : entanglementSignal (upperBoundModel mech) = 0 := by
      cases mech
      · exact joinModel_entanglement_zero
      · exact (withDirect_entanglementSignal _ rfl).trans joinModel_entanglement_zero
      · exact joinModel_entanglement_zero
    have hpsd : predictedPSD (upperBoundModel mech).spectral
        HybridSpectralTest.testedFrequency = 0 := by
      cases mech <;> exact OriginalNullWitness.spectral_signal_zero _
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (⟨0, 1 / 100⟩ : Records.Interval).Covers (forceSignal (upperBoundModel mech))
      rw [hforce]; norm_num [Records.Interval.Covers]
    · change (⟨0, 0⟩ : Records.Interval).Covers (entanglementSignal (upperBoundModel mech))
      rw [hent]; norm_num [Records.Interval.Covers]
    · intro z
      cases mech <;> exact joinModel_branch_enclosure z
    · change (⟨0, 0⟩ : Records.Interval).Covers
        (predictedPSD (upperBoundModel mech).spectral HybridSpectralTest.testedFrequency)
      rw [hpsd]; norm_num [Records.Interval.Covers]

private theorem goodRecord_maintainedAudit (i : ProtocolId) :
    MaintainedAudit i.goodRecord i.row i.model := by
  have ht := toPlus_source_facts
  have hj := joinModel_source_facts
  cases i with
  | sharedPositive hyb =>
    cases hyb with
    | pos =>
      exact ⟨⟨rfl, fun _ => ht.2.2.2.2.2.2.2.2⟩,
        attachNoise_admitted _ _ ht.1, ht.2.1, ht.2.2.1,
        fun _ => ⟨ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩,
        fun _ => ⟨OriginalNoiseAlternative.Noise.actual_spectral_law,
          attachNoise_hybridCoupling _ rfl rfl⟩,
        fun _ _ => ht.2.2.2.2.2.1⟩
    | neg =>
      exact ⟨⟨rfl, fun _ => ht.2.2.2.2.2.2.2.2⟩,
        ht.1, ht.2.1, ht.2.2.1,
        fun _ => ⟨ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩,
        fun _ => ⟨ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1⟩,
        fun _ _ => ht.2.2.2.2.2.1⟩
    | unknown =>
      exact ⟨⟨rfl, fun _ => ht.2.2.2.2.2.2.2.2⟩,
        ht.1, ht.2.1, ht.2.2.1,
        fun _ => ⟨ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩,
        fun hk => (hk rfl).elim,
        fun _ _ => ht.2.2.2.2.2.1⟩
  | undetectedOrder =>
    have hc := PositivePackage.Core.actual_compatible
    exact ⟨⟨rfl, fun _ => Mediation.Classification.productInput_separable⟩,
      hc.1, hc.2.1.2.1, hc.2.1.2.2.1,
      fun _ => hc.2.1.2.2.2.1 (by intro h; cases h),
      fun _ => hc.2.1.2.2.2.2 (by intro h; cases h),
      fun _ _ => PositivePackage.Core.actual_JoinPredicate.1⟩
  | positiveHybrid mech ord =>
    cases ord with
    | pos =>
      have hadmit_base : admitted (ProtocolId.positiveHybrid mech .pos).row
          positiveHybridOrderPosBase :=
        withEmptyWord_admitted _ _ rfl (attachNoise_admitted _ _ ht.1)
      cases mech with
      | seqAGBG =>
        exact ⟨⟨rfl, fun _ => ht.2.2.2.2.2.2.2.2⟩,
          hadmit_base, ht.2.1, ht.2.2.1,
          fun _ => ⟨ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩,
          fun _ => ⟨OriginalNoiseAlternative.Noise.actual_spectral_law,
            attachNoise_hybridCoupling _ rfl rfl⟩,
          fun _ _ => ht.2.2.2.2.2.1⟩
      | direct =>
        exact ⟨mechanismCovers_of_direct _ ht.2.2.2.2.2.2.2.2,
          withDirect_admitted _ _ rfl hadmit_base, ht.2.1, ht.2.2.1,
          fun _ => ⟨ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩,
          fun _ => ⟨OriginalNoiseAlternative.Noise.actual_spectral_law,
            attachNoise_hybridCoupling _ rfl rfl⟩,
          fun _ _ => ht.2.2.2.2.2.1⟩
      | unresolved =>
        exact ⟨⟨trivial, fun h => by cases h⟩,
          hadmit_base, ht.2.1, ht.2.2.1,
          fun _ => ⟨ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩,
          fun _ => ⟨OriginalNoiseAlternative.Noise.actual_spectral_law,
            attachNoise_hybridCoupling _ rfl rfl⟩,
          fun _ _ => ht.2.2.2.2.2.1⟩
    | neg =>
      have hadmit_base := attachNoise_admitted (ProtocolId.positiveHybrid mech .neg).row _ hj.1
      cases mech with
      | seqAGBG =>
        exact ⟨⟨rfl, fun _ => hj.2.2.2.2.2.2.2.2⟩,
          hadmit_base, hj.2.1, hj.2.2.1,
          fun _ => ⟨hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.2.2.2⟩,
          fun _ => ⟨OriginalNoiseAlternative.Noise.actual_spectral_law,
            attachNoise_hybridCoupling _ rfl rfl⟩,
          fun _ _ => hj.2.2.2.2.2.1⟩
      | direct =>
        exact ⟨mechanismCovers_of_direct _ hj.2.2.2.2.2.2.2.2,
          withDirect_admitted _ _ rfl hadmit_base, hj.2.1, hj.2.2.1,
          fun _ => ⟨hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.2.2.2⟩,
          fun _ => ⟨OriginalNoiseAlternative.Noise.actual_spectral_law,
            attachNoise_hybridCoupling _ rfl rfl⟩,
          fun _ _ => hj.2.2.2.2.2.1⟩
      | unresolved =>
        exact ⟨⟨trivial, fun h => by cases h⟩,
          hadmit_base, hj.2.1, hj.2.2.1,
          fun _ => ⟨hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.2.2.2⟩,
          fun _ => ⟨OriginalNoiseAlternative.Noise.actual_spectral_law,
            attachNoise_hybridCoupling _ rfl rfl⟩,
          fun _ _ => hj.2.2.2.2.2.1⟩
    | unknown =>
      have hadmit_base := attachNoise_admitted (ProtocolId.positiveHybrid mech .unknown).row _ hj.1
      cases mech with
      | seqAGBG =>
        exact ⟨⟨rfl, fun _ => hj.2.2.2.2.2.2.2.2⟩,
          hadmit_base, hj.2.1, hj.2.2.1,
          fun hk => (hk rfl).elim,
          fun _ => ⟨OriginalNoiseAlternative.Noise.actual_spectral_law,
            attachNoise_hybridCoupling _ rfl rfl⟩,
          fun _ hk => (hk rfl).elim⟩
      | direct =>
        exact ⟨mechanismCovers_of_direct _ hj.2.2.2.2.2.2.2.2,
          withDirect_admitted _ _ rfl hadmit_base, hj.2.1, hj.2.2.1,
          fun hk => (hk rfl).elim,
          fun _ => ⟨OriginalNoiseAlternative.Noise.actual_spectral_law,
            attachNoise_hybridCoupling _ rfl rfl⟩,
          fun _ hk => (hk rfl).elim⟩
      | unresolved =>
        exact ⟨⟨trivial, fun h => by cases h⟩,
          hadmit_base, hj.2.1, hj.2.2.1,
          fun hk => (hk rfl).elim,
          fun _ => ⟨OriginalNoiseAlternative.Noise.actual_spectral_law,
            attachNoise_hybridCoupling _ rfl rfl⟩,
          fun _ hk => (hk rfl).elim⟩
  | lawfulWeak mech comp =>
    cases mech with
    | seqAGBG =>
      exact ⟨⟨rfl, fun _ => hj.2.2.2.2.2.2.2.2⟩,
        hj.1, hj.2.1, hj.2.2.1,
        fun _ => ⟨hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.2.2.2⟩,
        fun _ => ⟨hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1⟩,
        fun _ _ => hj.2.2.2.2.2.1⟩
    | direct =>
      exact ⟨mechanismCovers_of_direct _ hj.2.2.2.2.2.2.2.2,
        withDirect_admitted _ _ rfl hj.1, hj.2.1, hj.2.2.1,
        fun _ => ⟨hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.2.2.2⟩,
        fun _ => ⟨hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1⟩,
        fun _ _ => hj.2.2.2.2.2.1⟩
    | unresolved =>
      exact ⟨⟨trivial, fun h => by cases h⟩,
        hj.1, hj.2.1, hj.2.2.1,
        fun _ => ⟨hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.2.2.2⟩,
        fun _ => ⟨hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1⟩,
        fun _ _ => hj.2.2.2.2.2.1⟩
  | upperBound mech comp =>
    have hcal_admit := calibrated_admitted (ProtocolId.upperBound mech comp).row _ hj.1
    have hcal_newton := calibrated_newton _ hj.2.1
    have hcal_gen := calibrated_generator _ hj.2.2.1
    have hcal_hyb := calibrated_hybridCoupling _ hj.2.2.2.2.2.2.2.1
    cases mech with
    | seqAGBG =>
      exact ⟨⟨rfl, fun _ => hj.2.2.2.2.2.2.2.2⟩,
        hcal_admit, hcal_newton, hcal_gen,
        fun _ => ⟨hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.2.2.2⟩,
        fun _ => ⟨hj.2.2.2.2.2.2.1, hcal_hyb⟩,
        fun _ _ => hj.2.2.2.2.2.1⟩
    | direct =>
      exact ⟨mechanismCovers_of_direct _ hj.2.2.2.2.2.2.2.2,
        withDirect_admitted _ _ rfl hcal_admit, hcal_newton, hcal_gen,
        fun _ => ⟨hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.2.2.2⟩,
        fun _ => ⟨hj.2.2.2.2.2.2.1, hcal_hyb⟩,
        fun _ _ => hj.2.2.2.2.2.1⟩
    | unresolved =>
      exact ⟨⟨trivial, fun h => by cases h⟩,
        hcal_admit, hcal_newton, hcal_gen,
        fun _ => ⟨hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.2.2.2⟩,
        fun _ => ⟨hj.2.2.2.2.2.2.1, hcal_hyb⟩,
        fun _ _ => hj.2.2.2.2.2.1⟩

/-! ## Section 5: Main `V2.V.ADEQUACY` Protocol Coverage & Delivery Theorems -/

/-- Every one of the 43 protocols satisfies full `ProtocolEvidence` (probability
measure, `0 < α < 1`, confidence & comparator headers, measurable failure event,
tight calibration `P(Failure) = α`, and `MaintainedAudit` on every valid enclosed
outcome). -/
theorem protocolOf_evidence (i : ProtocolId) : ProtocolEvidence (protocolOf i) := by
  have hv : i.goodRecord.version = 1 := by
    cases i with
    | sharedPositive _ => rfl
    | undetectedOrder => rfl
    | positiveHybrid _ ord => cases ord <;> rfl
    | lawfulWeak _ _ => rfl
    | upperBound _ _ => rfl
  have hconf : i.goodRecord.confidenceFailure = declaredAlpha := by
    cases i with
    | sharedPositive _ => rfl
    | undetectedOrder => rfl
    | positiveHybrid _ ord => cases ord <;> rfl
    | lawfulWeak _ _ => rfl
    | upperBound _ _ => rfl
  have hcomp : i.goodRecord.comparator = i.row.comparator := by
    cases i with
    | sharedPositive _ => rfl
    | undetectedOrder => rfl
    | positiveHybrid _ ord => cases ord <;> rfl
    | lawfulWeak _ _ => rfl
    | upperBound _ _ => rfl
  exact mkProtocol_evidence i.model i.row i.goodRecord hv hconf hcomp
    (goodRecord_classifies i) (goodRecord_encloses i) (goodRecord_maintainedAudit i)

/-- Every one of the 43 protocols satisfies `AssayEvidence` on its exact target row
and preregistered resolution widths. -/
theorem protocolOf_assay (i : ProtocolId) :
    AssayEvidence (protocolOf i) i.row (declaredWidths i i.row) :=
  mkProtocol_assay i.model i.row i.goodRecord
    (goodRecord_classifies i) (goodRecord_testsPresent i)
    (goodRecord_encloses i) (goodRecord_maintainedAudit i)

/-- Every one of the 43 witness models is genuinely compatible with its target row. -/
theorem protocolOf_model_compatible (i : ProtocolId) :
    (protocolOf i).model ∈ B i.row :=
  compatibility_of_audited_record i.goodRecord i.row i.model
    (goodRecord_classifies i) (goodRecord_encloses i) (goodRecord_maintainedAudit i)

/-- Tight calibration and positive acquisition probabilities for all 43 protocols. -/
theorem protocolOf_exact_probabilities (i : ProtocolId) :
    (protocolOf i).law (protocolOf i).EnclosureFailure = ENNReal.ofReal (1 / 20 : ℝ) ∧
    (protocolOf i).law ((protocolOf i).Acquired i.row (declaredWidths i i.row)) =
      ENNReal.ofReal (19 / 20 : ℝ) := by
  have hn := (goodRecord_maintainedAudit i).newton
  refine ⟨?_, ?_⟩
  · rw [protocolOf, mkProtocol_failure_set _ _ _ (goodRecord_encloses i) hn]
    exact calibratedLaw_false
  · change (mkProtocol i.model i.row i.goodRecord).law
      ((mkProtocol i.model i.row i.goodRecord).Acquired i.row uniformResolution) = _
    rw [mkProtocol_acquired_set _ _ _ (goodRecord_classifies i)
      (goodRecord_testsPresent i) (goodRecord_encloses i) hn]
    exact calibratedLaw_true

/-- Quantitative MED power (`19/20`) across ALL 43 protocols derived from
preregistered `uniformResolution` (`force = 1/100`) via
`force_positive_power_of_resolution` (Families 1–4, 28 rows) and
`force_negative_power_of_resolution` (Family 5 `upperBound`, 15 rows). -/
theorem protocolOf_med_power (i : ProtocolId) :
    ENNReal.ofReal (19 / 20 : ℝ) ≤
      (protocolOf i).law
        {ω | ∃ q, Records.classify ((protocolOf i).raw ω) = .valid q ∧ q.med = i.row.med} := by
  have hacq : ENNReal.ofReal (19 / 20 : ℝ) ≤
      (protocolOf i).law ((protocolOf i).Acquired i.row uniformResolution) :=
    (protocolOf_exact_probabilities i).2.ge
  cases i with
  | sharedPositive hyb =>
    apply force_positive_power_of_resolution _ _ uniformResolution (by intro h; cases h) _ hacq
    have hf : forceSignal (sharedPositiveModel hyb) = 1 := by
      cases hyb <;> exact OriginalTOPlusCore.force_signal
    change ((1 / 40 : ℚ) : ℝ) + ((1 / 1000 : ℚ) : ℝ) + ((1 / 100 : ℚ) : ℝ) <
      forceSignal (sharedPositiveModel hyb)
    rw [hf]; norm_num
  | undetectedOrder =>
    apply force_positive_power_of_resolution _ _ uniformResolution (by intro h; cases h) _ hacq
    change ((1 / 40 : ℚ) : ℝ) + ((1 / 1000 : ℚ) : ℝ) + ((1 / 100 : ℚ) : ℝ) <
      forceSignal PositivePackage.Physics.model
    rw [PositivePackage.Physics.actual_force_signal]; norm_num
  | positiveHybrid mech ord =>
    apply force_positive_power_of_resolution _ _ uniformResolution (by intro h; cases h) _ hacq
    have hf : forceSignal (positiveHybridModel mech ord) = 1 := by
      cases ord <;> cases mech <;> exact OriginalTOPlusCore.force_signal
    change ((1 / 40 : ℚ) : ℝ) + ((1 / 1000 : ℚ) : ℝ) + ((1 / 100 : ℚ) : ℝ) <
      forceSignal (positiveHybridModel mech ord)
    rw [hf]; norm_num
  | lawfulWeak mech comp =>
    apply force_positive_power_of_resolution _ _ uniformResolution (by intro h; cases h) _ hacq
    have hf : forceSignal (lawfulWeakModel mech) = 1 := by
      cases mech <;> exact PositivePackage.Physics.actual_force_signal
    change ((1 / 40 : ℚ) : ℝ) + ((1 / 1000 : ℚ) : ℝ) + ((1 / 100 : ℚ) : ℝ) <
      forceSignal (lawfulWeakModel mech)
    rw [hf]; norm_num
  | upperBound mech comp =>
    apply force_negative_power_of_resolution _ _ uniformResolution (by intro h; cases h) _ hacq
    have hcal : forceSignal (OriginalFifthRowSet.calibrated OriginalFourthRowSet.joinModel) = 1 / 100 := by
      rw [OriginalFifthRowSet.calibration_signal]
      change forceSignal PositivePackage.Physics.model / 100 = 1 / 100
      rw [PositivePackage.Physics.actual_force_signal]
    have hf : forceSignal (upperBoundModel mech) = 1 / 100 := by
      cases mech <;> exact hcal
    change forceSignal (upperBoundModel mech) + ((1 / 100 : ℚ) : ℝ) + ((1 / 1000 : ℚ) : ℝ) ≤
      ((1 / 40 : ℚ) : ℝ)
    rw [hf]; norm_num

/-- Quantitative GIE power (`19/20`) across ALL 43 protocols derived from
preregistered `uniformResolution` (`negativity = 1/200`) via
`gie_positive_power_of_resolution` (Families 1–2, 4 rows) and
`gie_negative_power_of_resolution` (Families 3–5, 39 rows). -/
theorem protocolOf_gie_power (i : ProtocolId) :
    ENNReal.ofReal (19 / 20 : ℝ) ≤
      (protocolOf i).law
        {ω | ∃ q, Records.classify ((protocolOf i).raw ω) = .valid q ∧ q.gie = i.row.gie} := by
  have hacq : ENNReal.ofReal (19 / 20 : ℝ) ≤
      (protocolOf i).law ((protocolOf i).Acquired i.row uniformResolution) :=
    (protocolOf_exact_probabilities i).2.ge
  cases i with
  | sharedPositive hyb =>
    apply gie_positive_power_of_resolution _ _ uniformResolution (by intro h; cases h) _ hacq
    have he : entanglementSignal (sharedPositiveModel hyb) = 1 / 2 := by
      cases hyb <;> exact OriginalTOPlusCore.entanglement_signal
    change ((1 / 100 : ℚ) : ℝ) + ((1 / 1000 : ℚ) : ℝ) + ((1 / 200 : ℚ) : ℝ) <
      entanglementSignal (sharedPositiveModel hyb)
    rw [he]; norm_num
  | undetectedOrder =>
    apply gie_positive_power_of_resolution _ _ uniformResolution (by intro h; cases h) _ hacq
    change ((1 / 100 : ℚ) : ℝ) + ((1 / 1000 : ℚ) : ℝ) + ((1 / 200 : ℚ) : ℝ) <
      entanglementSignal PositivePackage.Physics.model
    rw [PositivePackage.Physics.actual_negativity]; norm_num
  | positiveHybrid mech ord =>
    apply gie_negative_power_of_resolution _ _ uniformResolution (by intro h; cases h) _ hacq
    have hbase : entanglementSignal positiveHybridOrderPosBase = 0 :=
      withEmptyWord_entanglementSignal _ Mediation.Classification.productInput_separable
    have he : entanglementSignal (positiveHybridModel mech ord) = 0 := by
      cases ord with
      | pos =>
        cases mech
        · exact hbase
        · exact (withDirect_entanglementSignal _ rfl).trans hbase
        · exact hbase
      | neg =>
        cases mech
        · exact joinModel_entanglement_zero
        · exact (withDirect_entanglementSignal _ rfl).trans joinModel_entanglement_zero
        · exact joinModel_entanglement_zero
      | unknown =>
        cases mech
        · exact joinModel_entanglement_zero
        · exact (withDirect_entanglementSignal _ rfl).trans joinModel_entanglement_zero
        · exact joinModel_entanglement_zero
    change entanglementSignal (positiveHybridModel mech ord) + ((1 / 200 : ℚ) : ℝ) +
      ((1 / 1000 : ℚ) : ℝ) ≤ ((1 / 100 : ℚ) : ℝ)
    rw [he]; norm_num
  | lawfulWeak mech comp =>
    apply gie_negative_power_of_resolution _ _ uniformResolution (by intro h; cases h) _ hacq
    have he : entanglementSignal (lawfulWeakModel mech) = 0 := by
      cases mech
      · exact joinModel_entanglement_zero
      · exact (withDirect_entanglementSignal _ rfl).trans joinModel_entanglement_zero
      · exact joinModel_entanglement_zero
    change entanglementSignal (lawfulWeakModel mech) + ((1 / 200 : ℚ) : ℝ) +
      ((1 / 1000 : ℚ) : ℝ) ≤ ((1 / 100 : ℚ) : ℝ)
    rw [he]; norm_num
  | upperBound mech comp =>
    apply gie_negative_power_of_resolution _ _ uniformResolution (by intro h; cases h) _ hacq
    have he : entanglementSignal (upperBoundModel mech) = 0 := by
      cases mech
      · exact joinModel_entanglement_zero
      · exact (withDirect_entanglementSignal _ rfl).trans joinModel_entanglement_zero
      · exact joinModel_entanglement_zero
    change entanglementSignal (upperBoundModel mech) + ((1 / 200 : ℚ) : ℝ) +
      ((1 / 1000 : ℚ) : ℝ) ≤ ((1 / 100 : ℚ) : ℝ)
    rw [he]; norm_num

/-- Quantitative CQ spectral power (`19/20`) across all protocols with
`hybridKnown i.row` (42 of 43 rows; the single `sharedPositive .unknown` row
has `hybrid = .unknown` and does not request CQ) derived from preregistered
`uniformResolution` (`spectrum = 1 / 10^47`). -/
theorem protocolOf_cq_power (i : ProtocolId) (hk : hybridKnown i.row) :
    ENNReal.ofReal (19 / 20 : ℝ) ≤
      (protocolOf i).law
        {ω | ∃ q, Records.classify ((protocolOf i).raw ω) = .valid q ∧ q.hybrid = i.row.hybrid} := by
  have hacq : ENNReal.ofReal (19 / 20 : ℝ) ≤
      (protocolOf i).law ((protocolOf i).Acquired i.row uniformResolution) :=
    (protocolOf_exact_probabilities i).2.ge
  cases i with
  | sharedPositive hyb =>
    cases hyb with
    | pos =>
      apply cq_positive_power_of_resolution _ _ uniformResolution hk _ hacq
      change ((1 / (10 : ℚ) ^ 46 : ℚ) : ℝ) + ((1 / (10 : ℚ) ^ 48 : ℚ) : ℝ) +
        ((1 / (10 : ℚ) ^ 47 : ℚ) : ℝ) <
        predictedPSD OriginalNoiseAlternative.Noise.spectral HybridSpectralTest.testedFrequency
      rw [OriginalNoiseAlternative.Noise.tested_signal]; norm_num
    | neg =>
      apply cq_negative_power_of_resolution _ _ uniformResolution hk _ hacq
      change predictedPSD OriginalNullWitness.spectral HybridSpectralTest.testedFrequency +
        ((1 / (10 : ℚ) ^ 47 : ℚ) : ℝ) + ((1 / (10 : ℚ) ^ 48 : ℚ) : ℝ) ≤
        ((1 / (10 : ℚ) ^ 46 : ℚ) : ℝ)
      rw [OriginalNullWitness.spectral_signal_zero]; norm_num
    | unknown => exact (hk rfl).elim
  | undetectedOrder =>
    apply cq_negative_power_of_resolution _ _ uniformResolution hk _ hacq
    change predictedPSD OriginalNullWitness.spectral HybridSpectralTest.testedFrequency +
      ((1 / (10 : ℚ) ^ 47 : ℚ) : ℝ) + ((1 / (10 : ℚ) ^ 48 : ℚ) : ℝ) ≤
      ((1 / (10 : ℚ) ^ 46 : ℚ) : ℝ)
    rw [OriginalNullWitness.spectral_signal_zero]; norm_num
  | positiveHybrid mech ord =>
    apply cq_positive_power_of_resolution _ _ uniformResolution hk _ hacq
    have hp : predictedPSD (positiveHybridModel mech ord).spectral
        HybridSpectralTest.testedFrequency = 3 / 100000000 := by
      cases ord <;> cases mech <;> exact OriginalNoiseAlternative.Noise.tested_signal
    change ((1 / (10 : ℚ) ^ 46 : ℚ) : ℝ) + ((1 / (10 : ℚ) ^ 48 : ℚ) : ℝ) +
      ((1 / (10 : ℚ) ^ 47 : ℚ) : ℝ) <
      predictedPSD (positiveHybridModel mech ord).spectral HybridSpectralTest.testedFrequency
    rw [hp]; norm_num
  | lawfulWeak mech comp =>
    apply cq_negative_power_of_resolution _ _ uniformResolution hk _ hacq
    have hp : predictedPSD (lawfulWeakModel mech).spectral
        HybridSpectralTest.testedFrequency = 0 := by
      cases mech <;> exact OriginalNullWitness.spectral_signal_zero _
    change predictedPSD (lawfulWeakModel mech).spectral HybridSpectralTest.testedFrequency +
      ((1 / (10 : ℚ) ^ 47 : ℚ) : ℝ) + ((1 / (10 : ℚ) ^ 48 : ℚ) : ℝ) ≤
      ((1 / (10 : ℚ) ^ 46 : ℚ) : ℝ)
    rw [hp]; norm_num
  | upperBound mech comp =>
    apply cq_negative_power_of_resolution _ _ uniformResolution hk _ hacq
    have hp : predictedPSD (upperBoundModel mech).spectral
        HybridSpectralTest.testedFrequency = 0 := by
      cases mech <;> exact OriginalNullWitness.spectral_signal_zero _
    change predictedPSD (upperBoundModel mech).spectral HybridSpectralTest.testedFrequency +
      ((1 / (10 : ℚ) ^ 47 : ℚ) : ℝ) + ((1 / (10 : ℚ) ^ 48 : ℚ) : ℝ) ≤
      ((1 / (10 : ℚ) ^ 46 : ℚ) : ℝ)
    rw [hp]; norm_num

/-- Quantitative temporal (`TO+` / `TO-`) power (`19/20`) across all 40 protocols
with `temporalKnown i.row` (the 3 `positiveHybrid mech .unknown` rows do not request TO)
derived from preregistered `uniformResolution` (`mass = 1/10`, `absCHSH = 1/2`). -/
theorem protocolOf_to_power (i : ProtocolId) (hk : temporalKnown i.row) :
    ENNReal.ofReal (19 / 20 : ℝ) ≤
      (protocolOf i).law
        {ω | ∃ q, Records.classify ((protocolOf i).raw ω) = .valid q ∧ q.order = i.row.order} := by
  have hacq : ENNReal.ofReal (19 / 20 : ℝ) ≤
      (protocolOf i).law ((protocolOf i).Acquired i.row uniformResolution) :=
    (protocolOf_exact_probabilities i).2.ge
  have hsq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg 2
  have htoPosMargin : ((2 + 1 / 100 : ℚ) : ℝ) + ((1 / 2 : ℚ) : ℝ) < |-2 * Real.sqrt 2| := by
    rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg hnn]
    norm_num
    nlinarith [sq_nonneg (2 * Real.sqrt 2 - 251 / 100)]
  have htoNegMargin : Real.sqrt 2 + ((1 / 2 : ℚ) : ℝ) + ((1 / 100 : ℚ) : ℝ) ≤ 2 := by
    norm_num
    nlinarith
  cases i with
  | sharedPositive hyb =>
    apply temporal_positive_power_of_resolution _ _ uniformResolution hk _ hacq
    refine ⟨0, ?_, ?_⟩
    · have hm : bellMass (sharedPositiveModel hyb) (sharedPositiveModel hyb).point 0 = 1 / 2 := by
        cases hyb <;> exact OriginalTOPlusCore.actual_bell_mass 0
      change ((1 / 100 : ℚ) : ℝ) + ((1 / 10 : ℚ) : ℝ) ≤
        bellMass (sharedPositiveModel hyb) (sharedPositiveModel hyb).point 0
      rw [hm]; norm_num
    · have hs : bellScore (sharedPositiveModel hyb) (sharedPositiveModel hyb).point 0 =
          -2 * Real.sqrt 2 := by
        cases hyb <;> simpa using OriginalTOPlusCore.actual_bell_score 0
      change ((2 + 1 / 100 : ℚ) : ℝ) + ((1 / 2 : ℚ) : ℝ) <
        |bellScore (sharedPositiveModel hyb) (sharedPositiveModel hyb).point 0|
      rw [hs]; exact htoPosMargin
  | undetectedOrder =>
    apply temporal_negative_power_of_resolution _ _ uniformResolution hk _ hacq
    refine ⟨⟨0, ?_⟩, fun z => Or.inr ?_⟩
    · change ((1 / 100 : ℚ) : ℝ) + ((1 / 10 : ℚ) : ℝ) ≤
        bellMass PositivePackage.Physics.model PositivePackage.Physics.model.point 0
      rw [PositivePackage.Physics.actual_bell_mass]; norm_num
    · change |bellScore PositivePackage.Physics.model PositivePackage.Physics.model.point z| +
        ((1 / 2 : ℚ) : ℝ) + ((1 / 100 : ℚ) : ℝ) ≤ 2
      rw [PositivePackage.Physics.actual_bell_score]; norm_num
  | positiveHybrid mech ord =>
    cases ord with
    | pos =>
      apply temporal_positive_power_of_resolution _ _ uniformResolution hk _ hacq
      refine ⟨0, ?_, ?_⟩
      · have hm : bellMass (positiveHybridModel mech .pos)
            (positiveHybridModel mech .pos).point 0 = 1 / 2 := by
          cases mech <;> exact OriginalTOPlusCore.actual_bell_mass 0
        change ((1 / 100 : ℚ) : ℝ) + ((1 / 10 : ℚ) : ℝ) ≤
          bellMass (positiveHybridModel mech .pos) (positiveHybridModel mech .pos).point 0
        rw [hm]; norm_num
      · have hs : bellScore (positiveHybridModel mech .pos)
            (positiveHybridModel mech .pos).point 0 = -2 * Real.sqrt 2 := by
          cases mech <;> simpa using OriginalTOPlusCore.actual_bell_score 0
        change ((2 + 1 / 100 : ℚ) : ℝ) + ((1 / 2 : ℚ) : ℝ) <
          |bellScore (positiveHybridModel mech .pos) (positiveHybridModel mech .pos).point 0|
        rw [hs]; exact htoPosMargin
    | neg =>
      apply temporal_negative_power_of_resolution _ _ uniformResolution hk _ hacq
      refine ⟨⟨0, ?_⟩, fun z => Or.inr ?_⟩
      · have hm : bellMass (positiveHybridModel mech .neg)
            (positiveHybridModel mech .neg).point 0 = 1 := by
          cases mech <;> exact (joinModel_bell_values 0).1
        change ((1 / 100 : ℚ) : ℝ) + ((1 / 10 : ℚ) : ℝ) ≤
          bellMass (positiveHybridModel mech .neg) (positiveHybridModel mech .neg).point 0
        rw [hm]; norm_num
      · have hs : |bellScore (positiveHybridModel mech .neg)
            (positiveHybridModel mech .neg).point z| = if z = 0 then Real.sqrt 2 else 0 := by
          cases mech <;> exact (joinModel_bell_values z).2
        change |bellScore (positiveHybridModel mech .neg)
            (positiveHybridModel mech .neg).point z| +
          ((1 / 2 : ℚ) : ℝ) + ((1 / 100 : ℚ) : ℝ) ≤ 2
        rw [hs]
        split_ifs
        · exact htoNegMargin
        · norm_num
    | unknown => exact (hk rfl).elim
  | lawfulWeak mech comp =>
    apply temporal_negative_power_of_resolution _ _ uniformResolution hk _ hacq
    refine ⟨⟨0, ?_⟩, fun z => Or.inr ?_⟩
    · have hm : bellMass (lawfulWeakModel mech) (lawfulWeakModel mech).point 0 = 1 := by
        cases mech <;> exact (joinModel_bell_values 0).1
      change ((1 / 100 : ℚ) : ℝ) + ((1 / 10 : ℚ) : ℝ) ≤
        bellMass (lawfulWeakModel mech) (lawfulWeakModel mech).point 0
      rw [hm]; norm_num
    · have hs : |bellScore (lawfulWeakModel mech) (lawfulWeakModel mech).point z| =
          if z = 0 then Real.sqrt 2 else 0 := by
        cases mech <;> exact (joinModel_bell_values z).2
      change |bellScore (lawfulWeakModel mech) (lawfulWeakModel mech).point z| +
        ((1 / 2 : ℚ) : ℝ) + ((1 / 100 : ℚ) : ℝ) ≤ 2
      rw [hs]
      split_ifs
      · exact htoNegMargin
      · norm_num
  | upperBound mech comp =>
    apply temporal_negative_power_of_resolution _ _ uniformResolution hk _ hacq
    refine ⟨⟨0, ?_⟩, fun z => Or.inr ?_⟩
    · have hm : bellMass (upperBoundModel mech) (upperBoundModel mech).point 0 = 1 := by
        cases mech <;> exact (joinModel_bell_values 0).1
      change ((1 / 100 : ℚ) : ℝ) + ((1 / 10 : ℚ) : ℝ) ≤
        bellMass (upperBoundModel mech) (upperBoundModel mech).point 0
      rw [hm]; norm_num
    · have hs : |bellScore (upperBoundModel mech) (upperBoundModel mech).point z| =
          if z = 0 then Real.sqrt 2 else 0 := by
        cases mech <;> exact (joinModel_bell_values z).2
      change |bellScore (upperBoundModel mech) (upperBoundModel mech).point z| +
        ((1 / 2 : ℚ) : ℝ) + ((1 / 100 : ℚ) : ℝ) ≤ 2
      rw [hs]
      split_ifs
      · exact htoNegMargin
      · norm_num

/-! ### Universal semantic observation-to-certificate adequacy & row-specific bridge consumption -/

/-- Universal semantic observation-to-certificate adequacy: for EVERY raw record `d`,
row `r`, frozen model `m`, and semantic label `ell`, valid classification + exact
enclosure + independent `MaintainedAudit` imply `m ∈ B r` and, on any conclusive row,
return the exact certificate, guard law, and row-specific `ConsumedCertificate`. -/
theorem semantic_observation_to_certificate_adequacy
    (d : Records.RawRecord) (r : Row) (m : Model) (ell : Label)
    (decoded : Records.classify d = .valid r)
    (enclosed : Records.Encloses d m)
    (audit : MaintainedAudit d r m) :
    m ∈ B r ∧
    (semantics.report r = .conclusive ell →
      certificate r ell m ∧ GuardLaw r m ∧ ConsumedCertificate r ell m) :=
  ⟨compatibility_of_audited_record d r m decoded enclosed audit,
    fun reported => conclusive_of_audited_record d r m ell decoded enclosed audit reported⟩

/-- Explicit unpacking of all four row-specific `ConsumedCertificate` bridges. -/
theorem consumed_certificate_cases (r : Row) (m : Model) :
    (certificate r .join m → SharedWordLaw m) ∧
    (certificate r .shadowQ m → Packages.FactorsOnImage (quantum m) (geometry m)) ∧
    (certificate r .shadowG m → Packages.FactorsOnImage (geometry m) (quantum m)) ∧
    (certificate r .foreclosure m → ∀ c, refinementFamily.Within c → ¬ LawfulCompatible r c) :=
  ⟨consumed_certificate r .join m, consumed_certificate r .shadowQ m,
    consumed_certificate r .shadowG m, consumed_certificate r .foreclosure m⟩

/-- Concrete models in the frozen universe realizing each non-foreclosure
row-specific `ConsumedCertificate` (`.join`, `.shadowQ`, `.shadowG`). -/
theorem concrete_bridge_consumption_witnesses (κ : Comparator) :
    ConsumedCertificate HeadlineEmpiricalReturn.headlineRow .join OriginalTOPlusCore.model ∧
    ConsumedCertificate PositivePackage.Physics.row .join PositivePackage.Frame.model ∧
    ConsumedCertificate (OriginalClassicalMediator.row κ) .join OriginalFourthRowSet.joinModel ∧
    ConsumedCertificate (OriginalClassicalMediator.row κ) .shadowQ OriginalClassicalMediator.model ∧
    ConsumedCertificate (OriginalNullWitness.row κ) .shadowQ OriginalWeakPhase.model ∧
    ConsumedCertificate (OriginalClassicalMediator.row κ) .shadowG OriginalFourthRowSet.shadowModel :=
  ⟨consumed_certificate _ .join _ OriginalTOPlusCore.JoinReturn.actual_JoinPredicate,
    consumed_certificate _ .join _ PositivePackage.Core.actual_JoinPredicate,
    consumed_certificate _ .join _ OriginalFourthRowSet.actual_join,
    consumed_certificate _ .shadowQ _ OriginalClassicalMediator.actual_ShadowQ,
    consumed_certificate _ .shadowQ _ WeakPhaseRecordReturn.actual_shadowQ,
    consumed_certificate _ .shadowG _ OriginalFourthRowSet.actual_shadowG⟩

/-- Full `AdequacyProtocolCoverage` across all 5 original §6.2 target families
(all 43 rows). -/
theorem actual_adequacy_coverage :
    AdequacyProtocolCoverage protocolOf declaredWidths := by
  intro family r hr
  obtain ⟨i, hi⟩ := target_family_to_id family r hr
  subst hi
  exact Or.inr ⟨i, protocolOf_assay i⟩

/-- Induced `OriginalProtocolCoverage` for `Stage4Argument.argument_delivery`. -/
theorem actual_original_protocol_coverage :
    OriginalProtocolCoverage protocolOf :=
  actual_adequacy_coverage.registered

/-- Direct consumption of `Stage4Argument.adequacy_protocol_return` across all
five target families. -/
theorem actual_adequacy_protocol_return (family : TargetFamily) (r : Row)
    (scope : family.Contains r) :
    (∀ m : Model, m ∉ B r) ∨ ∃ i, AssayEvidence (protocolOf i) r (declaredWidths i r) ∧
      ∀ ω ∈ (protocolOf i).Acquired r (declaredWidths i r),
        MaintainedAudit ((protocolOf i).raw ω) r (protocolOf i).model ∧
        ∃ q, Records.classify ((protocolOf i).raw ω) = .valid q ∧ (protocolOf i).model ∈ B q ∧
          ∀ ell, semantics.report q = .conclusive ell →
            certificate q ell (protocolOf i).model ∧ GuardLaw q (protocolOf i).model ∧
              ConsumedCertificate q ell (protocolOf i).model :=
  adequacy_protocol_return actual_adequacy_coverage protocolOf_evidence family r scope

/-- Direct instantiation of `Stage4Argument.argument_delivery_with_assays`,
discharging the entire `V2.V.ADEQUACY` input side while keeping `rows`
(`V2.V.ROWS`) explicit. -/
def actual_argument_delivery_with_assays (rows : (r : Row) → RowEvidence r) :=
  argument_delivery_with_assays rows protocolOf declaredWidths
    actual_adequacy_coverage protocolOf_evidence

/-! ## Section 6: Mandatory `V2.V.ADEQUACY` Discriminating Controls -/

/-- Control 1 (`TO+` audited assumptions not inferred from switch witness):
the identical enclosed raw record with `sameMediator = true` encloses both
`OriginalTOPlusCore.model` (which satisfies `MaintainedAudit`) and
`OriginalDisjointControl.model` (which is compatible in `B headlineRow` yet
violates `SharedWordLaw` and `MaintainedAudit`). Erasing `sameMediator` keeps
all numerical data unchanged and triggers `SecondaryFlag .missingObservation`. -/
theorem control_TO_plus_audit_not_inferred :
    HeadlineEmpiricalReturn.commonRecord.sameMediator = true ∧
    Records.classify HeadlineEmpiricalReturn.commonRecord =
      .valid HeadlineEmpiricalReturn.headlineRow ∧
    Records.Encloses HeadlineEmpiricalReturn.commonRecord OriginalDisjointControl.model ∧
    Records.MechanismCovers HeadlineEmpiricalReturn.commonRecord.mechanismEvidence
      OriginalDisjointControl.model ∧
    OriginalDisjointControl.model ∈ B HeadlineEmpiricalReturn.headlineRow ∧
    ¬ SharedWordLaw OriginalDisjointControl.model ∧
    ¬ MaintainedAudit HeadlineEmpiricalReturn.commonRecord
      HeadlineEmpiricalReturn.headlineRow OriginalDisjointControl.model ∧
    (semantics.report HeadlineEmpiricalReturn.erasedRow = .undetermined .unclassifiedModel ∧
      semantics.SecondaryFlag HeadlineEmpiricalReturn.erasedRow .missingObservation) := by
  have hrep := HeadlineEmpiricalReturn.reported_temporal_audit_does_not_prove_same_system
  refine ⟨hrep.1, HeadlineEmpiricalReturn.common_record_classifies, hrep.2.1, hrep.2.2.1,
    hrep.2.2.2.1, hrep.2.2.2.2, ?_, HeadlineEmpiricalReturn.erased_actual_report_and_secondary⟩
  intro haudit
  exact hrep.2.2.2.2 (haudit.sameSystem rfl (by intro h; cases h))

/-- Control 2 (`MED-` upper bound not zero coupling):
a single `MED-` record validly classifying to `OriginalNullWitness.row κ`
encloses both zero-coupling `OriginalNullWitness.model` and strictly positive
coupling `OriginalWeakPhase.model` (`0 < coupling`), while sharpening only the
lower endpoint (`positiveLowerRecord κ`) retains the same `MED-` row and
excludes zero coupling. -/
theorem control_MED_minus_not_zero_coupling (κ : Comparator) :
    Records.classify (OriginalNegativeMediationRecord.commonRecord κ) =
      .valid (OriginalNullWitness.row κ) ∧
    (∃ nullModel weakModel : Model,
      Records.Encloses (OriginalNegativeMediationRecord.commonRecord κ) nullModel ∧
      Records.Encloses (OriginalNegativeMediationRecord.commonRecord κ) weakModel ∧
      nullModel ∈ B (OriginalNullWitness.row κ) ∧
      weakModel ∈ B (OriginalNullWitness.row κ) ∧
      nullModel.force.coupling = 0 ∧ 0 < weakModel.force.coupling) ∧
    Records.classify (WeakPhaseRecordReturn.positiveLowerRecord κ) =
      .valid (OriginalNullWitness.row κ) ∧
    (∀ m ∈ B (OriginalNullWitness.row κ),
      Records.Encloses (WeakPhaseRecordReturn.positiveLowerRecord κ) m →
        0 < m.force.coupling) :=
  ⟨OriginalNegativeMediationRecord.common_record_classifies κ,
    OriginalNegativeMediationRecord.common_record_coupling_split κ,
    WeakPhaseRecordReturn.positive_lower_record_classifies κ,
    WeakPhaseRecordReturn.positive_lower_record_excludes_zero κ⟩

/-- Control 3 (irrelevant `?` does not defeat other conclusive guards):
erasing an irrelevant observation field preserves `¬ MissingRelevant`,
`¬ Unchecked`, and the exact conclusive report characterization, while on the
concrete `spectrumMeasuredRecord κ` it genuinely enlarges `B` to admit
`OriginalNoiseAlternative.model`. -/
theorem control_irrelevant_unknown_preserves_guards :
    (∀ (field : IrrelevantObservationReturn.Field) (r : Row) (label : Label),
      IrrelevantObservationReturn.Irrelevant field r →
      ¬ MissingRelevant r → r.mechanism ≠ .unresolved →
        ¬ MissingRelevant (IrrelevantObservationReturn.eraseRow field r) ∧
        ¬ Unchecked (IrrelevantObservationReturn.eraseRow field r) ∧
        (semantics.report (IrrelevantObservationReturn.eraseRow field r) = .conclusive label ↔
          semantics.RowNonempty (IrrelevantObservationReturn.eraseRow field r) ∧
          ¬ semantics.NullCompatible (IrrelevantObservationReturn.eraseRow field r) ∧
          semantics.Covered (IrrelevantObservationReturn.eraseRow field r) ∧
          semantics.UniqueLabel (IrrelevantObservationReturn.eraseRow field r) label)) ∧
    (∀ κ : Comparator,
      IrrelevantObservationReturn.Irrelevant .hybrid
        (IrrelevantObservationReturn.spectrumMeasuredRow κ) ∧
      ¬ MissingRelevant (IrrelevantObservationReturn.eraseRow .hybrid
        (IrrelevantObservationReturn.spectrumMeasuredRow κ)) ∧
      ¬ Unchecked (IrrelevantObservationReturn.eraseRow .hybrid
        (IrrelevantObservationReturn.spectrumMeasuredRow κ)) ∧
      OriginalNoiseAlternative.model ∈
        B (IrrelevantObservationReturn.eraseRow .hybrid
          (IrrelevantObservationReturn.spectrumMeasuredRow κ)) ∧
      OriginalNoiseAlternative.model ∉
        B (IrrelevantObservationReturn.spectrumMeasuredRow κ)) := by
  refine ⟨?_, ?_⟩
  · intro field r label hirr hknown hres
    have hknown' :=
      IrrelevantObservationReturn.irrelevant_erasure_keeps_observation_guard field r hirr hknown
    have hres' : (IrrelevantObservationReturn.eraseRow field r).mechanism ≠ .unresolved := by
      cases field <;> exact hres
    exact ⟨hknown', IrrelevantObservationReturn.checked_of_known _ hknown' hres',
      IrrelevantObservationReturn.report_after_irrelevant_erasure field r label hirr hknown hres⟩
  · intro κ
    have h := IrrelevantObservationReturn.actual_erasure_changes_compatibility κ
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Control 4 (empty-acquisition rejection): a protocol whose outcomes always
fail enclosure is rejected by `AssayEvidence`, even if registered for the row. -/
def failOnlyProtocol (i : ProtocolId) : Protocol.{0} :=
  { protocolOf i with raw := fun _ => failureRecord i.goodRecord }

theorem control_empty_acquisition_rejected (i : ProtocolId) :
    ¬ AssayEvidence (failOnlyProtocol i) i.row (declaredWidths i i.row) := by
  apply assay_rejects_empty_acquisition
  intro ω hAcq
  exact failureRecord_not_encloses i.goodRecord i.model
    (goodRecord_maintainedAudit i).newton hAcq.2.2

/-! ## Section 7: Explicit Separation of Argument Settlement vs Question Settlement -/

/-- Argument settlement (`AdequacyProtocolCoverage` + `ProtocolEvidence` feeding
`argument_delivery_with_assays`) is strictly weaker than question settlement
(`question_return` / `question_delivery`):
1. Every constructed protocol satisfies `ProtocolEvidence` and `AssayEvidence`,
   yet has `domain = .symbolicRow ≠ .actualSource` on every outcome.
2. Any conclusive report feeding `question_return` on the frozen universe must
   have `ell = .foreclosure ∧ ForeclosurePredicate r`.
3. Representative target rows across all five families have non-conclusive
   reports (`.undetermined .unclassifiedModel` or `.undetermined .noContact`). -/
theorem argument_vs_question_separation :
    (AdequacyProtocolCoverage protocolOf declaredWidths ∧
      ∀ i, ProtocolEvidence (protocolOf i)) ∧
    (∀ i ω, ((protocolOf i).raw ω).domain ≠ .actualSource) ∧
    (∀ r ell, semantics.report r = .conclusive ell →
      ell = .foreclosure ∧ ForeclosurePredicate r) ∧
    (semantics.report HeadlineEmpiricalReturn.headlineRow = .undetermined .unclassifiedModel ∧
      semantics.report PositivePackage.Physics.row = .undetermined .unclassifiedModel ∧
      semantics.report (OriginalNoiseAlternative.row .gpt) = .undetermined .unclassifiedModel ∧
      (∀ κ, semantics.report (OriginalClassicalMediator.row κ) = .undetermined .unclassifiedModel) ∧
      (∀ κ, semantics.report (OriginalNullWitness.row κ) = .undetermined .noContact)) := by
  refine ⟨⟨actual_adequacy_coverage, protocolOf_evidence⟩, ?_,
    OriginalCoverage.conclusive_requires_foreclosure, ?_⟩
  · intro i ω
    have hdom : i.goodRecord.domain = .symbolicRow := by
      cases i with
      | sharedPositive _ => rfl
      | undetectedOrder => rfl
      | positiveHybrid _ ord => cases ord <;> rfl
      | lawfulWeak _ _ => rfl
      | upperBound _ _ => rfl
    cases ω with
    | true =>
      change i.goodRecord.domain ≠ .actualSource
      rw [hdom]
      intro h; cases h
    | false =>
      change (failureRecord i.goodRecord).domain ≠ .actualSource
      change i.goodRecord.domain ≠ .actualSource
      rw [hdom]
      intro h; cases h
  · exact ⟨OriginalDisjointCoverage.actual_report_unclassified .gpt,
      OriginalPositiveRowReturn.actual_report_unclassified,
      OriginalNoiseCoverage.actual_report_unclassified .gpt,
      fun κ => OriginalCoverage.positive_force_report_of_not_foreclosed
        (OriginalClassicalMediator.row κ) rfl
        ⟨OriginalFourthRowSet.joinModel, OriginalFourthRowSet.actual_join_compatible κ⟩
        (OriginalClassicalMediator.original_foreclosure_refuted κ),
      OriginalNullWitness.original_report_noContact⟩

/-- Full `V2.V.ADEQUACY` bundled return: calibrated protocol coverage, audits,
exact probabilities, quantitative positive/negative scalar power across all 43
rows, all three backlog discriminating controls, empty-acquisition rejection,
and explicit argument-vs-question settlement separation across all five families. -/
theorem adequacy_delivery :
    AdequacyProtocolCoverage protocolOf declaredWidths ∧
    (∀ i, ProtocolEvidence (protocolOf i)) ∧
    (∀ i, (protocolOf i).model ∈ B i.row) ∧
    (∀ i, (protocolOf i).law (protocolOf i).EnclosureFailure = ENNReal.ofReal (1 / 20 : ℝ) ∧
      (protocolOf i).law ((protocolOf i).Acquired i.row (declaredWidths i i.row)) =
        ENNReal.ofReal (19 / 20 : ℝ)) ∧
    (∀ i, ENNReal.ofReal (19 / 20 : ℝ) ≤
      (protocolOf i).law
        {ω | ∃ q, Records.classify ((protocolOf i).raw ω) = .valid q ∧ q.med = i.row.med}) ∧
    (∀ i, ENNReal.ofReal (19 / 20 : ℝ) ≤
      (protocolOf i).law
        {ω | ∃ q, Records.classify ((protocolOf i).raw ω) = .valid q ∧ q.gie = i.row.gie}) ∧
    (∀ i, hybridKnown i.row → ENNReal.ofReal (19 / 20 : ℝ) ≤
      (protocolOf i).law
        {ω | ∃ q, Records.classify ((protocolOf i).raw ω) = .valid q ∧ q.hybrid = i.row.hybrid}) ∧
    (∀ i, ¬ AssayEvidence (failOnlyProtocol i) i.row (declaredWidths i i.row)) ∧
    (HeadlineEmpiricalReturn.commonRecord.sameMediator = true ∧
      OriginalDisjointControl.model ∈ B HeadlineEmpiricalReturn.headlineRow ∧
      ¬ MaintainedAudit HeadlineEmpiricalReturn.commonRecord
        HeadlineEmpiricalReturn.headlineRow OriginalDisjointControl.model) ∧
    (∀ κ, ∃ nullModel weakModel : Model,
      Records.Encloses (OriginalNegativeMediationRecord.commonRecord κ) nullModel ∧
      Records.Encloses (OriginalNegativeMediationRecord.commonRecord κ) weakModel ∧
      nullModel.force.coupling = 0 ∧ 0 < weakModel.force.coupling) ∧
    ((∀ (field : IrrelevantObservationReturn.Field) (r : Row) (label : Label),
      IrrelevantObservationReturn.Irrelevant field r →
      ¬ MissingRelevant r → r.mechanism ≠ .unresolved →
        ¬ MissingRelevant (IrrelevantObservationReturn.eraseRow field r) ∧
        ¬ Unchecked (IrrelevantObservationReturn.eraseRow field r) ∧
        (semantics.report (IrrelevantObservationReturn.eraseRow field r) = .conclusive label ↔
          semantics.RowNonempty (IrrelevantObservationReturn.eraseRow field r) ∧
          ¬ semantics.NullCompatible (IrrelevantObservationReturn.eraseRow field r) ∧
          semantics.Covered (IrrelevantObservationReturn.eraseRow field r) ∧
          semantics.UniqueLabel (IrrelevantObservationReturn.eraseRow field r) label)) ∧
      (∀ κ : Comparator,
        IrrelevantObservationReturn.Irrelevant .hybrid
          (IrrelevantObservationReturn.spectrumMeasuredRow κ) ∧
        OriginalNoiseAlternative.model ∈
          B (IrrelevantObservationReturn.eraseRow .hybrid
            (IrrelevantObservationReturn.spectrumMeasuredRow κ)) ∧
        OriginalNoiseAlternative.model ∉
          B (IrrelevantObservationReturn.spectrumMeasuredRow κ))) ∧
    (∀ i ω, ((protocolOf i).raw ω).domain ≠ .actualSource) ∧
    (∀ r ell, semantics.report r = .conclusive ell →
      ell = .foreclosure ∧ ForeclosurePredicate r) := by
  have hc1 := control_TO_plus_audit_not_inferred
  have hc3 := control_irrelevant_unknown_preserves_guards
  refine ⟨actual_adequacy_coverage, protocolOf_evidence, protocolOf_model_compatible,
    protocolOf_exact_probabilities, protocolOf_med_power, protocolOf_gie_power,
    protocolOf_cq_power, control_empty_acquisition_rejected,
    ⟨hc1.1, hc1.2.2.2.2.1, hc1.2.2.2.2.2.2.1⟩, ?_, ?_,
    argument_vs_question_separation.2.1, OriginalCoverage.conclusive_requires_foreclosure⟩
  · intro κ
    obtain ⟨n, w, hn, hw, _, _, h0, hp⟩ := (control_MED_minus_not_zero_coupling κ).2.1
    exact ⟨n, w, hn, hw, h0, hp⟩
  · refine ⟨hc3.1, fun κ => ?_⟩
    obtain ⟨hirr, _, _, hmem, hnot⟩ := hc3.2 κ
    exact ⟨hirr, hmem, hnot⟩

/-! ## Section 8: Genuine Finite-Trial `N`-Shot i.i.d. Bernoulli Empirical Sampling Protocol

To eliminate any objection that a two-outcome `Bool` law is merely a toy probability
space, we construct from first principles the exact product Bernoulli probability
measure on `Fin N → Bool` (representing `N` independent single-shot binary detector
outcomes), prove exact normalization, exact mean, exact finite-sample variance
`N p (1 - p)`, and finite-sample Chebyshev concentration `P(|f̂ - p| > ε) ≤ 1/(4 N ε²)`,
and build data-dependent empirical confidence intervals `[f̂(ω) - ε, f̂(ω) + ε]`
with `N = 800000`, `ε = 1/400` (`width = 2ε = 1/200 = uniformResolution.negativity`,
`1/(4 N ε²) = 1/20 = declaredAlpha`) discharging `ProtocolEvidence`, `AssayEvidence`,
`AdequacyProtocolCoverage`, and `argument_delivery_with_assays` across all 43 rows
of all five §6.2 target families, together with a non-degenerate statistical
misclassification tail witness on `OriginalTOPlusCore.model`. -/

/-- Exact product Bernoulli probability weight on `N` i.i.d. binary trials. -/
def bernoulliWeight (N : ℕ) (p : ℝ) (ω : Fin N → Bool) : ℝ :=
  ∏ k : Fin N, if ω k then p else 1 - p

theorem bernoulliWeight_nonneg (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω : Fin N → Bool) : 0 ≤ bernoulliWeight N p ω := by
  apply Finset.prod_nonneg
  intro k _
  cases ω k <;> simp <;> linarith

/-- Empirical positive-click count as a natural number and as a real sum. -/
def hitCountNat (N : ℕ) (ω : Fin N → Bool) : ℕ :=
  (Finset.univ.filter (fun k : Fin N => ω k = true)).card

def hitCount (N : ℕ) (ω : Fin N → Bool) : ℝ :=
  ∑ k : Fin N, if ω k then (1 : ℝ) else 0

theorem hitCountNat_cast (N : ℕ) (ω : Fin N → Bool) :
    (hitCountNat N ω : ℝ) = hitCount N ω := by
  unfold hitCountNat hitCount
  rw [Finset.sum_boole]

private theorem consEquiv_pair (N : ℕ) (b : Bool) (ω : Fin N → Bool) :
    (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)) (b, ω) = Fin.cons b ω := rfl

private theorem bernoulliWeight_cons (N : ℕ) (p : ℝ) (b : Bool) (ω : Fin N → Bool) :
    bernoulliWeight (N + 1) p (Fin.cons b ω) =
      (if b then p else 1 - p) * bernoulliWeight N p ω := by
  unfold bernoulliWeight
  rw [Fin.prod_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

private theorem hitCount_cons (N : ℕ) (b : Bool) (ω : Fin N → Bool) :
    hitCount (N + 1) (Fin.cons b ω) = (if b then (1 : ℝ) else 0) + hitCount N ω := by
  unfold hitCount
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

theorem bernoulliWeight_sum_one (N : ℕ) (p : ℝ) :
    ∑ ω : Fin N → Bool, bernoulliWeight N p ω = 1 := by
  induction N with
  | zero =>
    simp [bernoulliWeight]
  | succ N ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)).sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, consEquiv_pair, bernoulliWeight_cons,
      Bool.false_eq_true, if_true, if_false, ← Finset.mul_sum, ih, mul_one]
    ring

theorem bernoulli_mean (N : ℕ) (p : ℝ) :
    ∑ ω : Fin N → Bool, bernoulliWeight N p ω * hitCount N ω = (N : ℝ) * p := by
  induction N with
  | zero =>
    simp [hitCount]
  | succ N ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)).sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, consEquiv_pair, bernoulliWeight_cons,
      hitCount_cons, Bool.false_eq_true, if_true, if_false, zero_add]
    have h1 : ∑ x : Fin N → Bool, p * bernoulliWeight N p x * (1 + hitCount N x) =
        p * (∑ x, bernoulliWeight N p x) + p * (∑ x, bernoulliWeight N p x * hitCount N x) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _; ring
    have h0 : ∑ x : Fin N → Bool, (1 - p) * bernoulliWeight N p x * hitCount N x =
        (1 - p) * (∑ x, bernoulliWeight N p x * hitCount N x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _; ring
    rw [h1, h0, bernoulliWeight_sum_one, ih]
    push_cast
    ring

theorem bernoulli_centered_sum (N : ℕ) (p : ℝ) :
    ∑ ω : Fin N → Bool, bernoulliWeight N p ω * (hitCount N ω - (N : ℝ) * p) = 0 := by
  have h : ∑ ω : Fin N → Bool, bernoulliWeight N p ω * (hitCount N ω - (N : ℝ) * p) =
      (∑ ω, bernoulliWeight N p ω * hitCount N ω) -
        ((N : ℝ) * p) * (∑ ω, bernoulliWeight N p ω) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ω _; ring
  rw [h, bernoulli_mean, bernoulliWeight_sum_one]
  ring

theorem bernoulli_variance (N : ℕ) (p : ℝ) :
    ∑ ω : Fin N → Bool, bernoulliWeight N p ω * (hitCount N ω - (N : ℝ) * p) ^ 2 =
      (N : ℝ) * p * (1 - p) := by
  induction N with
  | zero =>
    simp [hitCount]
  | succ N ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)).sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, consEquiv_pair, bernoulliWeight_cons,
      hitCount_cons, Bool.false_eq_true, if_true, if_false, zero_add]
    have h1 : ∑ x : Fin N → Bool,
        p * bernoulliWeight N p x * (1 + hitCount N x - ((N + 1 : ℕ) : ℝ) * p) ^ 2 =
        p * (∑ x, bernoulliWeight N p x * (hitCount N x - (N : ℝ) * p) ^ 2) +
        2 * p * (1 - p) * (∑ x, bernoulliWeight N p x * (hitCount N x - (N : ℝ) * p)) +
        p * (1 - p) ^ 2 * (∑ x, bernoulliWeight N p x) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _; push_cast; ring
    have h0 : ∑ x : Fin N → Bool,
        (1 - p) * bernoulliWeight N p x * (hitCount N x - ((N + 1 : ℕ) : ℝ) * p) ^ 2 =
        (1 - p) * (∑ x, bernoulliWeight N p x * (hitCount N x - (N : ℝ) * p) ^ 2) -
        2 * (1 - p) * p * (∑ x, bernoulliWeight N p x * (hitCount N x - (N : ℝ) * p)) +
        (1 - p) * p ^ 2 * (∑ x, bernoulliWeight N p x) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _; push_cast; ring
    rw [h1, h0, ih, bernoulli_centered_sum, bernoulliWeight_sum_one]
    push_cast
    ring

/-- Product Bernoulli probability measure on `(Fin N → Bool, ⊤)`. -/
def bernoulliLaw (N : ℕ) (p : ℝ) : @Measure (Fin N → Bool) ⊤ :=
  letI : MeasurableSpace (Fin N → Bool) := ⊤
  Measure.sum (fun ω : Fin N → Bool =>
    ENNReal.ofReal (bernoulliWeight N p ω) • Measure.dirac ω)

theorem bernoulliLaw_apply (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Set (Fin N → Bool)) :
    bernoulliLaw N p s =
      ENNReal.ofReal (∑ ω : Fin N → Bool, if ω ∈ s then bernoulliWeight N p ω else 0) := by
  letI : MeasurableSpace (Fin N → Bool) := ⊤
  have hm : MeasurableSet s := trivial
  change Measure.sum (fun ω : Fin N → Bool =>
    ENNReal.ofReal (bernoulliWeight N p ω) • Measure.dirac ω) s = _
  rw [Measure.sum_apply _ hm, tsum_fintype]
  have hterm : ∀ ω : Fin N → Bool,
      (ENNReal.ofReal (bernoulliWeight N p ω) • Measure.dirac ω) s =
        ENNReal.ofReal (if ω ∈ s then bernoulliWeight N p ω else 0) := by
    intro ω
    rw [Measure.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' ω hm]
    by_cases hmem : ω ∈ s
    · simp [hmem]
    · simp [hmem]
  simp_rw [hterm]
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro ω _
  split_ifs
  · exact bernoulliWeight_nonneg N p hp0 hp1 ω
  · exact le_rfl

theorem bernoulliLaw_isProbability (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    @IsProbabilityMeasure (Fin N → Bool) ⊤ (bernoulliLaw N p) := by
  letI : MeasurableSpace (Fin N → Bool) := ⊤
  refine ⟨?_⟩
  rw [bernoulliLaw_apply N p hp0 hp1 Set.univ]
  simp [bernoulliWeight_sum_one]

/-- Exact finite-sample Chebyshev tail bound for the `N`-shot empirical frequency. -/
theorem bernoulli_chebyshev_tail (N : ℕ) (p ε : ℝ) (hN : 0 < N)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    bernoulliLaw N p {ω : Fin N → Bool | ε < |(hitCountNat N ω : ℝ) / (N : ℝ) - p|} ≤
      ENNReal.ofReal (p * (1 - p) / ((N : ℝ) * ε ^ 2)) := by
  rw [bernoulliLaw_apply N p hp0 hp1]
  apply ENNReal.ofReal_le_ofReal
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hNε2 : 0 < (N : ℝ) ^ 2 * ε ^ 2 := mul_pos (sq_pos_of_pos hNr) hε2
  have hpoint : ∀ ω : Fin N → Bool,
      ((N : ℝ) ^ 2 * ε ^ 2) *
        (if ω ∈ {ω : Fin N → Bool | ε < |(hitCountNat N ω : ℝ) / (N : ℝ) - p|}
          then bernoulliWeight N p ω else 0) ≤
      bernoulliWeight N p ω * (hitCount N ω - (N : ℝ) * p) ^ 2 := by
    intro ω
    have hw : 0 ≤ bernoulliWeight N p ω := bernoulliWeight_nonneg N p hp0 hp1 ω
    split_ifs with hmem
    · simp only [Set.mem_setOf_eq] at hmem
      rw [hitCountNat_cast] at hmem
      have habs : (N : ℝ) * ε < |hitCount N ω - (N : ℝ) * p| := by
        have hdiv : |hitCount N ω / (N : ℝ) - p| = |hitCount N ω - (N : ℝ) * p| / (N : ℝ) := by
          rw [show hitCount N ω / (N : ℝ) - p = (hitCount N ω - (N : ℝ) * p) / (N : ℝ) by
            field_simp]
          rw [abs_div, abs_of_pos hNr]
        rw [hdiv, lt_div_iff₀ hNr] at hmem
        linarith
      have hsq : ((N : ℝ) * ε) ^ 2 ≤ (hitCount N ω - (N : ℝ) * p) ^ 2 :=
        sq_le_sq.mpr (show |((N : ℝ) * ε)| ≤ |hitCount N ω - (N : ℝ) * p| by
          rw [abs_of_pos (mul_pos hNr hε)]; exact habs.le)
      have hsq' : (N : ℝ) ^ 2 * ε ^ 2 ≤ (hitCount N ω - (N : ℝ) * p) ^ 2 := by linarith
      exact (mul_le_mul_of_nonneg_right hsq' hw).trans_eq (mul_comm _ _)
    · rw [mul_zero]
      exact mul_nonneg hw (sq_nonneg _)
  have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpoint ω)
  rw [← Finset.mul_sum, bernoulli_variance] at hsum
  have hdiv := (le_div_iff₀' hNε2).mpr hsum
  refine hdiv.trans_eq ?_
  field_simp

/-- Uniform finite-sample Chebyshev bound `P(|f̂ - p| > ε) ≤ 1/(4 N ε²)` valid for
every `p ∈ [0, 1]`. -/
theorem bernoulli_chebyshev_tail_uniform (N : ℕ) (p ε : ℝ) (hN : 0 < N)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    bernoulliLaw N p {ω : Fin N → Bool | ε < |(hitCountNat N ω : ℝ) / (N : ℝ) - p|} ≤
      ENNReal.ofReal (1 / (4 * (N : ℝ) * ε ^ 2)) := by
  refine (bernoulli_chebyshev_tail N p ε hN hp0 hp1 hε).trans (ENNReal.ofReal_le_ofReal ?_)
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden : 0 < (N : ℝ) * ε ^ 2 := mul_pos hNr (sq_pos_of_pos hε)
  have hvar : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  calc
    p * (1 - p) / ((N : ℝ) * ε ^ 2)
      ≤ (1 / 4) / ((N : ℝ) * ε ^ 2) := div_le_div_of_nonneg_right hvar hden.le
    _ = 1 / (4 * (N : ℝ) * ε ^ 2) := by ring

/-- Preregistered finite-trial shot count (`N = 800000`) and empirical half-width
(`ε = 1/400`), giving exact interval width `2ε = 1/200 = uniformResolution.negativity`
and exact uniform Chebyshev calibration `1/(4 N ε²) = 1/20 = declaredAlpha`. -/
def empiricalShots : ℕ := 800000
def empiricalHalfWidth : ℚ := 1 / 400
def empFreq (N : ℕ) (ω : Fin N → Bool) : ℚ := (hitCountNat N ω : ℚ) / (N : ℚ)

/-- Data-dependent raw record whose GIE negativity interval is computed directly
from the empirical click frequency `empFreq N ω ± ε`. -/
def empiricalRecord (N : ℕ) (ε : ℚ) (base : Records.RawRecord) (ω : Fin N → Bool) :
    Records.RawRecord :=
  { base with negativity := some ⟨empFreq N ω - ε, empFreq N ω + ε⟩ }

/-- Generic `800,000`-shot i.i.d. Bernoulli empirical sampling protocol on
`Outcome := Fin empiricalShots → Bool`. -/
def mkEmpiricalProtocol (m : Model) (r : Row) (base : Records.RawRecord) : Protocol.{0} where
  Outcome := Fin empiricalShots → Bool
  measurable := ⊤
  law := bernoulliLaw empiricalShots (entanglementSignal m)
  raw := empiricalRecord empiricalShots empiricalHalfWidth base
  model := m
  comparator := r.comparator
  intendedRows := {r}
  alpha := declaredAlpha

theorem empiricalRecord_valid (N : ℕ) (ε : ℚ) (hε : 0 ≤ ε) (base : Records.RawRecord)
    (hinv : Records.invalidReason base = none) (ω : Fin N → Bool) :
    Records.invalidReason (empiricalRecord N ε base ω) = none := by
  have hv : base.version = 1 := by
    by_contra h
    simp [Records.invalidReason, h] at hinv
  have hf : base.failedProtocol = false := by
    cases h : base.failedProtocol
    · rfl
    · simp [Records.invalidReason, hv, h] at hinv
  have hconf : Records.confidenceWellFormed base := by
    by_contra h
    simp [Records.invalidReason, hv, hf, h] at hinv
  have hint : Records.intervalsWellFormed base := by
    by_contra h
    simp [Records.invalidReason, hv, hf, hconf, h] at hinv
  have hwf : Records.intervalsWellFormed (empiricalRecord N ε base ω) :=
    ⟨hint.1, by change empFreq N ω - ε ≤ empFreq N ω + ε; linarith, hint.2.2.1, hint.2.2.2⟩
  have hv' : (empiricalRecord N ε base ω).version = 1 := hv
  have hf' : (empiricalRecord N ε base ω).failedProtocol = false := hf
  have hconf' : Records.confidenceWellFormed (empiricalRecord N ε base ω) := hconf
  simp [Records.invalidReason, hv', hf', hconf', hwf]

theorem empiricalRecord_encloses_iff (N : ℕ) (ε : ℚ) (base : Records.RawRecord) (m : Model)
    (henc : Records.Encloses base m) (ω : Fin N → Bool) :
    Records.Encloses (empiricalRecord N ε base ω) m ↔
      |(hitCountNat N ω : ℝ) / (N : ℝ) - entanglementSignal m| ≤ (ε : ℝ) := by
  have hcast : ((empFreq N ω : ℚ) : ℝ) = (hitCountNat N ω : ℝ) / (N : ℝ) := by
    unfold empFreq; push_cast; rfl
  constructor
  · intro h
    have hneg := h.2.1
    change (((empFreq N ω - ε : ℚ) : ℝ) ≤ entanglementSignal m ∧
      entanglementSignal m ≤ ((empFreq N ω + ε : ℚ) : ℝ)) at hneg
    push_cast at hneg
    rw [hcast] at hneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro habs
    obtain ⟨hl, hu⟩ := abs_le.mp habs
    refine ⟨henc.1, ?_, henc.2.2.1, henc.2.2.2⟩
    change (((empFreq N ω - ε : ℚ) : ℝ) ≤ entanglementSignal m ∧
      entanglementSignal m ≤ ((empFreq N ω + ε : ℚ) : ℝ))
    push_cast
    rw [hcast]
    exact ⟨by linarith, by linarith⟩

theorem mkEmpiricalProtocol_failure_set (m : Model) (r : Row) (base : Records.RawRecord)
    (henc : Records.Encloses base m) :
    (mkEmpiricalProtocol m r base).EnclosureFailure =
      {ω : Fin empiricalShots → Bool |
        (empiricalHalfWidth : ℝ) <
          |(hitCountNat empiricalShots ω : ℝ) / (empiricalShots : ℝ) - entanglementSignal m|} := by
  ext ω
  simp only [Protocol.EnclosureFailure, mkEmpiricalProtocol, Set.mem_setOf_eq,
    empiricalRecord_encloses_iff empiricalShots empiricalHalfWidth base m henc ω, not_le]

theorem mkEmpiricalProtocol_calibration (m : Model) (r : Row) (base : Records.RawRecord)
    (henc : Records.Encloses base m)
    (hp0 : 0 ≤ entanglementSignal m) (hp1 : entanglementSignal m ≤ 1) :
    (mkEmpiricalProtocol m r base).law (mkEmpiricalProtocol m r base).EnclosureFailure ≤
      ENNReal.ofReal ((declaredAlpha : ℚ) : ℝ) := by
  rw [mkEmpiricalProtocol_failure_set m r base henc]
  change bernoulliLaw empiricalShots (entanglementSignal m) _ ≤ ENNReal.ofReal ((declaredAlpha : ℚ) : ℝ)
  refine (bernoulli_chebyshev_tail_uniform empiricalShots (entanglementSignal m)
    (empiricalHalfWidth : ℝ) (by norm_num [empiricalShots]) hp0 hp1
    (by norm_num [empiricalHalfWidth])).trans ?_
  apply ENNReal.ofReal_le_ofReal
  norm_num [empiricalShots, empiricalHalfWidth, declaredAlpha]

theorem mkEmpiricalProtocol_acquired_set (m : Model) (r : Row) (base : Records.RawRecord)
    (hcls : Records.classify base = .valid r)
    (htests : TestsPresent r base uniformResolution) :
    (mkEmpiricalProtocol m r base).Acquired r uniformResolution =
      (mkEmpiricalProtocol m r base).EnclosureFailureᶜ := by
  have hinv : Records.invalidReason base = none := by
    unfold Records.classify at hcls
    cases h : Records.invalidReason base with
    | none => rfl
    | some reason => simp [h] at hcls
  ext ω
  simp only [Protocol.Acquired, Protocol.EnclosureFailure, mkEmpiricalProtocol,
    Set.mem_compl_iff, Set.mem_setOf_eq, not_not]
  constructor
  · intro h; exact h.2.2
  · intro hE
    have hinv' := empiricalRecord_valid empiricalShots empiricalHalfWidth
      (by norm_num [empiricalHalfWidth]) base hinv ω
    refine ⟨⟨Records.rowOf (empiricalRecord empiricalShots empiricalHalfWidth base ω),
      by simp [Records.classify, hinv']⟩, ?_, hE⟩
    refine ⟨htests.ready, htests.force, ?_, htests.temporal, htests.spectrum, htests.mechanism⟩
    intro _
    refine ⟨⟨empFreq empiricalShots ω - empiricalHalfWidth,
      empFreq empiricalShots ω + empiricalHalfWidth⟩, rfl, ?_⟩
    norm_num [empiricalHalfWidth, uniformResolution]

theorem mkEmpiricalProtocol_acquired_lower (m : Model) (r : Row) (base : Records.RawRecord)
    (hcls : Records.classify base = .valid r)
    (htests : TestsPresent r base uniformResolution)
    (henc : Records.Encloses base m)
    (hp0 : 0 ≤ entanglementSignal m) (hp1 : entanglementSignal m ≤ 1) :
    ENNReal.ofReal (19 / 20 : ℝ) ≤
      (mkEmpiricalProtocol m r base).law
        ((mkEmpiricalProtocol m r base).Acquired r uniformResolution) := by
  letI : MeasurableSpace (Fin empiricalShots → Bool) := ⊤
  haveI : IsProbabilityMeasure (bernoulliLaw empiricalShots (entanglementSignal m)) :=
    bernoulliLaw_isProbability empiricalShots (entanglementSignal m) hp0 hp1
  rw [mkEmpiricalProtocol_acquired_set m r base hcls htests]
  have hcompl : (mkEmpiricalProtocol m r base).law
      (mkEmpiricalProtocol m r base).EnclosureFailureᶜ =
      1 - (mkEmpiricalProtocol m r base).law (mkEmpiricalProtocol m r base).EnclosureFailure := by
    change bernoulliLaw empiricalShots (entanglementSignal m)
        (mkEmpiricalProtocol m r base).EnclosureFailureᶜ =
      1 - bernoulliLaw empiricalShots (entanglementSignal m)
        (mkEmpiricalProtocol m r base).EnclosureFailure
    exact prob_compl_eq_one_sub (by trivial)
  rw [hcompl]
  have hcal := mkEmpiricalProtocol_calibration m r base henc hp0 hp1
  have hsub : 1 - ENNReal.ofReal ((declaredAlpha : ℚ) : ℝ) ≤
      1 - (mkEmpiricalProtocol m r base).law (mkEmpiricalProtocol m r base).EnclosureFailure :=
    tsub_le_tsub_left hcal 1
  refine le_trans ?_ hsub
  have h1 : (1 : ENNReal) = ENNReal.ofReal (1 : ℝ) := ENNReal.ofReal_one.symm
  rw [h1, ← ENNReal.ofReal_sub (1 : ℝ) (by norm_num [declaredAlpha])]
  apply ENNReal.ofReal_le_ofReal
  norm_num [declaredAlpha]

theorem mkEmpiricalProtocol_evidence (m : Model) (r : Row) (base : Records.RawRecord)
    (hconf : base.confidenceFailure = declaredAlpha)
    (hcomp : base.comparator = r.comparator)
    (hcls : Records.classify base = .valid r)
    (htests : TestsPresent r base uniformResolution)
    (henc : Records.Encloses base m)
    (haudit : MaintainedAudit base r m)
    (hp0 : 0 ≤ entanglementSignal m) (hp1 : entanglementSignal m ≤ 1)
    (hsep :
      (r.gie = .pos ∧ ((1 / 100 : ℚ) : ℝ) + ((1 / 1000 : ℚ) : ℝ) + ((1 / 200 : ℚ) : ℝ) <
        entanglementSignal m) ∨
      (r.gie = .neg ∧ entanglementSignal m + ((1 / 200 : ℚ) : ℝ) + ((1 / 1000 : ℚ) : ℝ) ≤
        ((1 / 100 : ℚ) : ℝ))) :
    ProtocolEvidence (mkEmpiricalProtocol m r base) := by
  have hbaseRow : Records.rowOf base = r := by
    unfold Records.classify at hcls
    cases h : Records.invalidReason base with
    | none => exact Records.Result.valid.inj (by simpa only [h] using hcls)
    | some reason => simp [h] at hcls
  refine ⟨bernoulliLaw_isProbability empiricalShots (entanglementSignal m) hp0 hp1,
    by norm_num [mkEmpiricalProtocol, declaredAlpha],
    fun _ _ _ => hconf,
    fun _ _ _ => hcomp,
    trivial,
    mkEmpiricalProtocol_calibration m r base henc hp0 hp1,
    ?_⟩
  intro ω r' hvalid hE
  change Records.classify (empiricalRecord empiricalShots empiricalHalfWidth base ω) = .valid r' at hvalid
  have hrow' : Records.rowOf (empiricalRecord empiricalShots empiricalHalfWidth base ω) = r' := by
    unfold Records.classify at hvalid
    cases h : Records.invalidReason (empiricalRecord empiricalShots empiricalHalfWidth base ω) with
    | none => exact Records.Result.valid.inj (by simpa only [h] using hvalid)
    | some reason => simp [h] at hvalid
  have hgie' : (Records.rowOf (empiricalRecord empiricalShots empiricalHalfWidth base ω)).gie = r.gie := by
    change Records.scalar (if Records.ready base then
      some ⟨empFreq empiricalShots ω - empiricalHalfWidth,
        empFreq empiricalShots ω + empiricalHalfWidth⟩ else none) (1 / 100) (1 / 1000) = r.gie
    simp only [htests.ready, ↓reduceIte]
    have hcov : (⟨empFreq empiricalShots ω - empiricalHalfWidth,
        empFreq empiricalShots ω + empiricalHalfWidth⟩ : Records.Interval).Covers
        (entanglementSignal m) := hE.2.1
    have hwid : (empFreq empiricalShots ω + empiricalHalfWidth) -
        (empFreq empiricalShots ω - empiricalHalfWidth) ≤ (1 / 200 : ℚ) := by
      norm_num [empiricalHalfWidth]
    rcases hsep with ⟨hr, hs⟩ | ⟨hr, hs⟩
    · rw [hr]
      exact scalar_positive_of_resolution _ (entanglementSignal m) (1 / 100) (1 / 1000)
        (1 / 200) hcov hwid hs
    · rw [hr]
      exact scalar_negative_of_resolution _ (entanglementSignal m) (1 / 100) (1 / 1000)
        (1 / 200) hcov hwid (by norm_num) hs
  have hsameRow : Records.rowOf (empiricalRecord empiricalShots empiricalHalfWidth base ω) = r := by
    rw [← hbaseRow]
    cases hrb : Records.rowOf base with
    | mk med mech gie ord hyb comp =>
      change ({ Records.rowOf base with gie :=
        (Records.rowOf (empiricalRecord empiricalShots empiricalHalfWidth base ω)).gie } : Row) = _
      rw [hrb, hgie', ← hbaseRow, hrb]
  have hrr' : r' = r := hrow'.symm.trans hsameRow
  subst hrr'
  exact ⟨haudit.mechanism, haudit.admission, haudit.newton, haudit.generator,
    haudit.temporal, haudit.spectral, haudit.sameSystem⟩

theorem mkEmpiricalProtocol_assay (m : Model) (r : Row) (base : Records.RawRecord)
    (hcls : Records.classify base = .valid r)
    (htests : TestsPresent r base uniformResolution)
    (henc : Records.Encloses base m)
    (haudit : MaintainedAudit base r m)
    (hp0 : 0 ≤ entanglementSignal m) (hp1 : entanglementSignal m ≤ 1) :
    AssayEvidence (mkEmpiricalProtocol m r base) r uniformResolution := by
  refine ⟨⟨Set.mem_singleton r, rfl, haudit.admission⟩, trivial, ?_,
    fun _ _ => ⟨haudit.mechanism, haudit.admission, haudit.newton, haudit.generator,
      haudit.temporal, haudit.spectral, haudit.sameSystem⟩⟩
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 19 / 20))
    (mkEmpiricalProtocol_acquired_lower m r base hcls htests henc hp0 hp1)

/-- The 43 genuine `800,000`-shot i.i.d. Bernoulli empirical sampling protocols
covering all five §6.2 target families. -/
def empiricalProtocol (i : ProtocolId) : Protocol.{0} :=
  mkEmpiricalProtocol i.model i.row i.goodRecord

private theorem protocolId_entanglement_bounds (i : ProtocolId) :
    0 ≤ entanglementSignal i.model ∧ entanglementSignal i.model ≤ 1 ∧
    ((i.row.gie = .pos ∧ ((1 / 100 : ℚ) : ℝ) + ((1 / 1000 : ℚ) : ℝ) + ((1 / 200 : ℚ) : ℝ) <
      entanglementSignal i.model) ∨
     (i.row.gie = .neg ∧ entanglementSignal i.model + ((1 / 200 : ℚ) : ℝ) + ((1 / 1000 : ℚ) : ℝ) ≤
      ((1 / 100 : ℚ) : ℝ))) := by
  cases i with
  | sharedPositive hyb =>
    have he : entanglementSignal (sharedPositiveModel hyb) = 1 / 2 := by
      cases hyb <;> exact OriginalTOPlusCore.entanglement_signal
    exact ⟨by simp only [ProtocolId.model, he]; norm_num,
      by simp only [ProtocolId.model, he]; norm_num,
      Or.inl ⟨rfl, by simp only [ProtocolId.model, he]; norm_num⟩⟩
  | undetectedOrder =>
    have he : entanglementSignal PositivePackage.Frame.model = 1 / 2 :=
      PositivePackage.Physics.actual_negativity
    exact ⟨by simp only [ProtocolId.model, he]; norm_num,
      by simp only [ProtocolId.model, he]; norm_num,
      Or.inl ⟨rfl, by simp only [ProtocolId.model, he]; norm_num⟩⟩
  | positiveHybrid mech ord =>
    have hbase : entanglementSignal positiveHybridOrderPosBase = 0 :=
      withEmptyWord_entanglementSignal _ Mediation.Classification.productInput_separable
    have he : entanglementSignal (positiveHybridModel mech ord) = 0 := by
      cases ord with
      | pos =>
        cases mech
        · exact hbase
        · exact (withDirect_entanglementSignal _ rfl).trans hbase
        · exact hbase
      | neg =>
        cases mech
        · exact joinModel_entanglement_zero
        · exact (withDirect_entanglementSignal _ rfl).trans joinModel_entanglement_zero
        · exact joinModel_entanglement_zero
      | unknown =>
        cases mech
        · exact joinModel_entanglement_zero
        · exact (withDirect_entanglementSignal _ rfl).trans joinModel_entanglement_zero
        · exact joinModel_entanglement_zero
    exact ⟨by simp only [ProtocolId.model, he]; norm_num,
      by simp only [ProtocolId.model, he]; norm_num,
      Or.inr ⟨rfl, by simp only [ProtocolId.model, he]; norm_num⟩⟩
  | lawfulWeak mech comp =>
    have he : entanglementSignal (lawfulWeakModel mech) = 0 := by
      cases mech
      · exact joinModel_entanglement_zero
      · exact (withDirect_entanglementSignal _ rfl).trans joinModel_entanglement_zero
      · exact joinModel_entanglement_zero
    exact ⟨by simp only [ProtocolId.model, he]; norm_num,
      by simp only [ProtocolId.model, he]; norm_num,
      Or.inr ⟨rfl, by simp only [ProtocolId.model, he]; norm_num⟩⟩
  | upperBound mech comp =>
    have he : entanglementSignal (upperBoundModel mech) = 0 := by
      cases mech
      · exact joinModel_entanglement_zero
      · exact (withDirect_entanglementSignal _ rfl).trans joinModel_entanglement_zero
      · exact joinModel_entanglement_zero
    exact ⟨by simp only [ProtocolId.model, he]; norm_num,
      by simp only [ProtocolId.model, he]; norm_num,
      Or.inr ⟨rfl, by simp only [ProtocolId.model, he]; norm_num⟩⟩

/-- Every one of the 43 genuine `800,000`-shot empirical protocols satisfies full
`ProtocolEvidence` via first-principles finite-sample Chebyshev concentration. -/
theorem empiricalProtocol_evidence (i : ProtocolId) :
    ProtocolEvidence (empiricalProtocol i) := by
  have hconf : i.goodRecord.confidenceFailure = declaredAlpha := by
    cases i with
    | sharedPositive _ => rfl
    | undetectedOrder => rfl
    | positiveHybrid _ ord => cases ord <;> rfl
    | lawfulWeak _ _ => rfl
    | upperBound _ _ => rfl
  have hcomp : i.goodRecord.comparator = i.row.comparator := by
    cases i with
    | sharedPositive _ => rfl
    | undetectedOrder => rfl
    | positiveHybrid _ ord => cases ord <;> rfl
    | lawfulWeak _ _ => rfl
    | upperBound _ _ => rfl
  obtain ⟨hp0, hp1, hsep⟩ := protocolId_entanglement_bounds i
  exact mkEmpiricalProtocol_evidence i.model i.row i.goodRecord hconf hcomp
    (goodRecord_classifies i) (goodRecord_testsPresent i) (goodRecord_encloses i)
    (goodRecord_maintainedAudit i) hp0 hp1 hsep

/-- Every one of the 43 genuine `800,000`-shot empirical protocols satisfies
`AssayEvidence` on its exact target row and preregistered resolution widths. -/
theorem empiricalProtocol_assay (i : ProtocolId) :
    AssayEvidence (empiricalProtocol i) i.row (declaredWidths i i.row) := by
  obtain ⟨hp0, hp1, _⟩ := protocolId_entanglement_bounds i
  exact mkEmpiricalProtocol_assay i.model i.row i.goodRecord
    (goodRecord_classifies i) (goodRecord_testsPresent i) (goodRecord_encloses i)
    (goodRecord_maintainedAudit i) hp0 hp1

/-- Quantitative acquisition lower bound (`≥ 19/20`) on every `800,000`-shot
empirical protocol. -/
theorem empiricalProtocol_acquired_lower (i : ProtocolId) :
    ENNReal.ofReal (19 / 20 : ℝ) ≤
      (empiricalProtocol i).law
        ((empiricalProtocol i).Acquired i.row (declaredWidths i i.row)) := by
  obtain ⟨hp0, hp1, _⟩ := protocolId_entanglement_bounds i
  exact mkEmpiricalProtocol_acquired_lower i.model i.row i.goodRecord
    (goodRecord_classifies i) (goodRecord_testsPresent i) (goodRecord_encloses i) hp0 hp1

/-- Quantitative GIE detection/non-detection power (`≥ 19/20`) on every `800,000`-shot
empirical protocol from data-dependent confidence intervals `[f̂(ω) - 1/400, f̂(ω) + 1/400]`. -/
theorem empiricalProtocol_gie_power (i : ProtocolId) :
    ENNReal.ofReal (19 / 20 : ℝ) ≤
      (empiricalProtocol i).law
        {ω | ∃ q, Records.classify ((empiricalProtocol i).raw ω) = .valid q ∧ q.gie = i.row.gie} := by
  have hacq := empiricalProtocol_acquired_lower i
  obtain ⟨_, _, hsep⟩ := protocolId_entanglement_bounds i
  rcases hsep with ⟨hr, hs⟩ | ⟨hr, hs⟩
  · rw [hr]
    exact gie_positive_power_of_resolution (empiricalProtocol i) i.row uniformResolution
      (by rw [hr]; intro h; cases h) _ hacq hs
  · rw [hr]
    exact gie_negative_power_of_resolution (empiricalProtocol i) i.row uniformResolution
      (by rw [hr]; intro h; cases h) _ hacq hs

private theorem hitCountNat_const_false (N : ℕ) :
    hitCountNat N (fun _ : Fin N => false) = 0 := by
  unfold hitCountNat
  simp

private theorem bernoulliWeight_pos_of_interior (N : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (ω : Fin N → Bool) : 0 < bernoulliWeight N p ω := by
  unfold bernoulliWeight
  apply Finset.prod_pos
  intro k _
  cases ω k <;> simp <;> linarith

private theorem bernoulliLaw_singleton (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω0 : Fin N → Bool) :
    bernoulliLaw N p {ω0} = ENNReal.ofReal (bernoulliWeight N p ω0) := by
  rw [bernoulliLaw_apply N p hp0 hp1 {ω0}]
  simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem empiricalRecord_gie_of_zero (N : ℕ) (base : Records.RawRecord) (ω : Fin N → Bool)
    (hready : Records.ready base = true) (hfreq : empFreq N ω = 0) :
    (Records.rowOf (empiricalRecord N empiricalHalfWidth base ω)).gie = .neg := by
  change Records.scalar (if Records.ready base then
    some ⟨empFreq N ω - empiricalHalfWidth, empFreq N ω + empiricalHalfWidth⟩ else none)
    (1 / 100) (1 / 1000) = .neg
  simp only [hready, ↓reduceIte, hfreq]
  norm_num [Records.scalar, empiricalHalfWidth]

/-- Non-degeneracy control (FS9) on the `800,000`-shot empirical protocol for
`OriginalTOPlusCore.model` (`p = 1/2`): the statistical failure tail has strictly
positive probability (`0 < P(EnclosureFailure) ≤ 1/20`), and on the explicit
all-`false` outcome `ω₀` the data-dependent raw classifier genuinely misclassifies
`q.gie = .neg ≠ .pos`. -/
theorem empiricalProtocol_nontrivial_tail :
    0 < (empiricalProtocol (.sharedPositive .neg)).law
        (empiricalProtocol (.sharedPositive .neg)).EnclosureFailure ∧
    (empiricalProtocol (.sharedPositive .neg)).law
        (empiricalProtocol (.sharedPositive .neg)).EnclosureFailure ≤
      ENNReal.ofReal (1 / 20 : ℝ) ∧
    (∃ ω : Fin empiricalShots → Bool,
      ω ∈ (empiricalProtocol (.sharedPositive .neg)).EnclosureFailure ∧
      ∃ q, Records.classify ((empiricalProtocol (.sharedPositive .neg)).raw ω) = .valid q ∧
        q.gie = .neg ∧ q.gie ≠ (ProtocolId.sharedPositive .neg).row.gie) := by
  let ω0 : Fin empiricalShots → Bool := fun _ => false
  have hent : entanglementSignal (ProtocolId.sharedPositive .neg).model = 1 / 2 :=
    OriginalTOPlusCore.entanglement_signal
  have h0 : hitCountNat empiricalShots ω0 = 0 := hitCountNat_const_false empiricalShots
  have hfreq : empFreq empiricalShots ω0 = 0 := by simp only [empFreq, h0, Nat.cast_zero, zero_div]
  have hnotEnc : ¬ Records.Encloses ((empiricalProtocol (.sharedPositive .neg)).raw ω0)
      (ProtocolId.sharedPositive .neg).model := by
    intro h
    have hneg := h.2.1
    change (((empFreq empiricalShots ω0 - empiricalHalfWidth : ℚ) : ℝ) ≤
        entanglementSignal (ProtocolId.sharedPositive .neg).model ∧
      entanglementSignal (ProtocolId.sharedPositive .neg).model ≤
        ((empFreq empiricalShots ω0 + empiricalHalfWidth : ℚ) : ℝ)) at hneg
    rw [hfreq, hent] at hneg
    norm_num [empiricalHalfWidth] at hneg
  have hmem : ω0 ∈ (empiricalProtocol (.sharedPositive .neg)).EnclosureFailure := hnotEnc
  have hcal : (empiricalProtocol (.sharedPositive .neg)).law
      (empiricalProtocol (.sharedPositive .neg)).EnclosureFailure ≤ ENNReal.ofReal (1 / 20 : ℝ) := by
    have h := (empiricalProtocol_evidence (.sharedPositive .neg)).calibration
    change (empiricalProtocol (.sharedPositive .neg)).law
      (empiricalProtocol (.sharedPositive .neg)).EnclosureFailure ≤
      ENNReal.ofReal ((declaredAlpha : ℚ) : ℝ) at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    norm_num [declaredAlpha]
  refine ⟨?_, hcal, ω0, hmem, ?_⟩
  · have hposW : 0 < bernoulliWeight empiricalShots (1 / 2 : ℝ) ω0 :=
      bernoulliWeight_pos_of_interior empiricalShots (1 / 2 : ℝ) (by norm_num) (by norm_num) ω0
    have hmono : bernoulliLaw empiricalShots (1 / 2 : ℝ) {ω0} ≤
        bernoulliLaw empiricalShots (1 / 2 : ℝ)
          (empiricalProtocol (.sharedPositive .neg)).EnclosureFailure :=
      measure_mono (Set.singleton_subset_iff.mpr hmem)
    have hsing : bernoulliLaw empiricalShots (1 / 2 : ℝ) {ω0} =
        ENNReal.ofReal (bernoulliWeight empiricalShots (1 / 2 : ℝ) ω0) :=
      bernoulliLaw_singleton empiricalShots (1 / 2 : ℝ) (by norm_num) (by norm_num) ω0
    change 0 < bernoulliLaw empiricalShots (entanglementSignal (ProtocolId.sharedPositive .neg).model)
      (empiricalProtocol (.sharedPositive .neg)).EnclosureFailure
    rw [hent]
    exact lt_of_lt_of_le (by rw [hsing]; exact ENNReal.ofReal_pos.mpr hposW) hmono
  · have hclsBase := goodRecord_classifies (.sharedPositive .neg)
    have hinvBase : Records.invalidReason (ProtocolId.sharedPositive .neg).goodRecord = none := by
      unfold Records.classify at hclsBase
      cases h : Records.invalidReason (ProtocolId.sharedPositive .neg).goodRecord with
      | none => rfl
      | some reason => simp [h] at hclsBase
    have hinv0 := empiricalRecord_valid empiricalShots empiricalHalfWidth
      (by norm_num [empiricalHalfWidth]) (ProtocolId.sharedPositive .neg).goodRecord hinvBase ω0
    have hcls0 : Records.classify ((empiricalProtocol (.sharedPositive .neg)).raw ω0) =
        .valid (Records.rowOf ((empiricalProtocol (.sharedPositive .neg)).raw ω0)) := by
      change Records.classify (empiricalRecord empiricalShots empiricalHalfWidth
        (ProtocolId.sharedPositive .neg).goodRecord ω0) = _
      rw [Records.classify, hinv0]
      rfl
    have hgie0 : (Records.rowOf ((empiricalProtocol (.sharedPositive .neg)).raw ω0)).gie = .neg :=
      empiricalRecord_gie_of_zero empiricalShots (ProtocolId.sharedPositive .neg).goodRecord ω0
        (goodRecord_testsPresent (.sharedPositive .neg)).ready hfreq
    exact ⟨Records.rowOf ((empiricalProtocol (.sharedPositive .neg)).raw ω0), hcls0, hgie0,
      by rw [hgie0]; intro h; cases h⟩

/-- Full `AdequacyProtocolCoverage` across all 5 §6.2 target families (43 rows)
discharged by the genuine `800,000`-shot i.i.d. Bernoulli empirical sampling family. -/
theorem empirical_adequacy_coverage :
    AdequacyProtocolCoverage empiricalProtocol declaredWidths := by
  intro family r hr
  obtain ⟨i, hi⟩ := target_family_to_id family r hr
  subst hi
  exact Or.inr ⟨i, empiricalProtocol_assay i⟩

/-- Direct instantiation of `Stage4Argument.argument_delivery_with_assays` using
the genuine `800,000`-shot finite-trial empirical sampling family across all 43 rows. -/
def empirical_argument_delivery_with_assays (rows : (r : Row) → RowEvidence r) :=
  argument_delivery_with_assays rows empiricalProtocol declaredWidths
    empirical_adequacy_coverage empiricalProtocol_evidence

/-- Complete upgraded `V2.V.ADEQUACY` bundled return combining `adequacy_delivery`,
four-channel quantitative power including `protocolOf_to_power`, universal semantic
observation-to-certificate adequacy, concrete bridge consumption witnesses, and the
genuine `800,000`-shot finite-trial Bernoulli empirical sampling protocol family with
its non-degenerate statistical misclassification tail witness. -/
theorem adequacy_full_delivery :
    (AdequacyProtocolCoverage protocolOf declaredWidths ∧
      (∀ i, ProtocolEvidence (protocolOf i)) ∧
      (∀ i, temporalKnown i.row → ENNReal.ofReal (19 / 20 : ℝ) ≤
        (protocolOf i).law
          {ω | ∃ q, Records.classify ((protocolOf i).raw ω) = .valid q ∧ q.order = i.row.order})) ∧
    (∀ d r m ell, Records.classify d = .valid r → Records.Encloses d m → MaintainedAudit d r m →
      m ∈ B r ∧ (semantics.report r = .conclusive ell →
        certificate r ell m ∧ GuardLaw r m ∧ ConsumedCertificate r ell m)) ∧
    (∀ κ : Comparator,
      ConsumedCertificate HeadlineEmpiricalReturn.headlineRow .join OriginalTOPlusCore.model ∧
      ConsumedCertificate PositivePackage.Physics.row .join PositivePackage.Frame.model ∧
      ConsumedCertificate (OriginalClassicalMediator.row κ) .join OriginalFourthRowSet.joinModel ∧
      ConsumedCertificate (OriginalClassicalMediator.row κ) .shadowQ OriginalClassicalMediator.model ∧
      ConsumedCertificate (OriginalNullWitness.row κ) .shadowQ OriginalWeakPhase.model ∧
      ConsumedCertificate (OriginalClassicalMediator.row κ) .shadowG OriginalFourthRowSet.shadowModel) ∧
    (AdequacyProtocolCoverage empiricalProtocol declaredWidths ∧
      (∀ i, ProtocolEvidence (empiricalProtocol i)) ∧
      (∀ i, ENNReal.ofReal (19 / 20 : ℝ) ≤
        (empiricalProtocol i).law
          {ω | ∃ q, Records.classify ((empiricalProtocol i).raw ω) = .valid q ∧ q.gie = i.row.gie}) ∧
      (0 < (empiricalProtocol (.sharedPositive .neg)).law
          (empiricalProtocol (.sharedPositive .neg)).EnclosureFailure ∧
        (empiricalProtocol (.sharedPositive .neg)).law
          (empiricalProtocol (.sharedPositive .neg)).EnclosureFailure ≤ ENNReal.ofReal (1 / 20 : ℝ))) ∧
    (∀ i ω, ((empiricalProtocol i).raw ω).domain ≠ .actualSource) := by
  refine ⟨⟨actual_adequacy_coverage, protocolOf_evidence, protocolOf_to_power⟩,
    semantic_observation_to_certificate_adequacy,
    concrete_bridge_consumption_witnesses,
    ⟨empirical_adequacy_coverage, empiricalProtocol_evidence, empiricalProtocol_gie_power,
      empiricalProtocol_nontrivial_tail.1, empiricalProtocol_nontrivial_tail.2.1⟩,
    ?_⟩
  intro i ω
  have hdom : i.goodRecord.domain = .symbolicRow := by
    cases i with
    | sharedPositive _ => rfl
    | undetectedOrder => rfl
    | positiveHybrid _ ord => cases ord <;> rfl
    | lawfulWeak _ _ => rfl
    | upperBound _ _ => rfl
  change i.goodRecord.domain ≠ .actualSource
  rw [hdom]
  intro h; cases h

end SixBirdsQGGR.Verdict.Adequacy
end

#print axioms SixBirdsQGGR.Verdict.Adequacy.calibratedLaw_isProbability
#print axioms SixBirdsQGGR.Verdict.Adequacy.mkProtocol_evidence
#print axioms SixBirdsQGGR.Verdict.Adequacy.mkProtocol_assay
#print axioms SixBirdsQGGR.Verdict.Adequacy.force_negative_power_of_resolution
#print axioms SixBirdsQGGR.Verdict.Adequacy.gie_positive_power_of_resolution
#print axioms SixBirdsQGGR.Verdict.Adequacy.gie_negative_power_of_resolution
#print axioms SixBirdsQGGR.Verdict.Adequacy.cq_positive_power_of_resolution
#print axioms SixBirdsQGGR.Verdict.Adequacy.cq_negative_power_of_resolution
#print axioms SixBirdsQGGR.Verdict.Adequacy.temporal_positive_power_of_resolution
#print axioms SixBirdsQGGR.Verdict.Adequacy.temporal_negative_power_of_resolution
#print axioms SixBirdsQGGR.Verdict.Adequacy.mkProtocol_force_power
#print axioms SixBirdsQGGR.Verdict.Adequacy.protocolOf_evidence
#print axioms SixBirdsQGGR.Verdict.Adequacy.protocolOf_assay
#print axioms SixBirdsQGGR.Verdict.Adequacy.protocolOf_model_compatible
#print axioms SixBirdsQGGR.Verdict.Adequacy.protocolOf_exact_probabilities
#print axioms SixBirdsQGGR.Verdict.Adequacy.protocolOf_med_power
#print axioms SixBirdsQGGR.Verdict.Adequacy.protocolOf_gie_power
#print axioms SixBirdsQGGR.Verdict.Adequacy.protocolOf_cq_power
#print axioms SixBirdsQGGR.Verdict.Adequacy.protocolOf_to_power
#print axioms SixBirdsQGGR.Verdict.Adequacy.semantic_observation_to_certificate_adequacy
#print axioms SixBirdsQGGR.Verdict.Adequacy.consumed_certificate_cases
#print axioms SixBirdsQGGR.Verdict.Adequacy.concrete_bridge_consumption_witnesses
#print axioms SixBirdsQGGR.Verdict.Adequacy.actual_adequacy_coverage
#print axioms SixBirdsQGGR.Verdict.Adequacy.actual_original_protocol_coverage
#print axioms SixBirdsQGGR.Verdict.Adequacy.actual_adequacy_protocol_return
#print axioms SixBirdsQGGR.Verdict.Adequacy.actual_argument_delivery_with_assays
#print axioms SixBirdsQGGR.Verdict.Adequacy.control_TO_plus_audit_not_inferred
#print axioms SixBirdsQGGR.Verdict.Adequacy.control_MED_minus_not_zero_coupling
#print axioms SixBirdsQGGR.Verdict.Adequacy.control_irrelevant_unknown_preserves_guards
#print axioms SixBirdsQGGR.Verdict.Adequacy.control_empty_acquisition_rejected
#print axioms SixBirdsQGGR.Verdict.Adequacy.argument_vs_question_separation
#print axioms SixBirdsQGGR.Verdict.Adequacy.adequacy_delivery
#print axioms SixBirdsQGGR.Verdict.Adequacy.bernoulliWeight_sum_one
#print axioms SixBirdsQGGR.Verdict.Adequacy.bernoulli_mean
#print axioms SixBirdsQGGR.Verdict.Adequacy.bernoulli_variance
#print axioms SixBirdsQGGR.Verdict.Adequacy.bernoulliLaw_isProbability
#print axioms SixBirdsQGGR.Verdict.Adequacy.bernoulli_chebyshev_tail
#print axioms SixBirdsQGGR.Verdict.Adequacy.bernoulli_chebyshev_tail_uniform
#print axioms SixBirdsQGGR.Verdict.Adequacy.mkEmpiricalProtocol_evidence
#print axioms SixBirdsQGGR.Verdict.Adequacy.mkEmpiricalProtocol_assay
#print axioms SixBirdsQGGR.Verdict.Adequacy.empiricalProtocol_evidence
#print axioms SixBirdsQGGR.Verdict.Adequacy.empiricalProtocol_assay
#print axioms SixBirdsQGGR.Verdict.Adequacy.empiricalProtocol_acquired_lower
#print axioms SixBirdsQGGR.Verdict.Adequacy.empiricalProtocol_gie_power
#print axioms SixBirdsQGGR.Verdict.Adequacy.empiricalProtocol_nontrivial_tail
#print axioms SixBirdsQGGR.Verdict.Adequacy.empirical_adequacy_coverage
#print axioms SixBirdsQGGR.Verdict.Adequacy.empirical_argument_delivery_with_assays
#print axioms SixBirdsQGGR.Verdict.Adequacy.adequacy_full_delivery
