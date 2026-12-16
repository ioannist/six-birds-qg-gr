import SixBirdsQGGR.Verdict.Records
import SixBirdsQGGR.Integration.Stage4Assay

/-! Route R3 (`ROUTE-EXT-INTERVENTION-ADEQUACY`), Module 1:
Non-circular extended observation records (`ExtendedRecord`) carrying
independently acquired intervention readings and instrument provenance,
with an explicit forgetful projection `ExtendedRecord.forget` back to
frozen `Verdict.Records.RawRecord`, exact coherence-interval separation
lemmas (1/8 vs 1/4 vs 3/8), and frozen-classifier control lemmas
(fake `.actualSource` domain tag, missing audit, retained unknown coordinate).

Strictly zero circular semantic fields (`isJoin`, `shadowQExcluded`,
`canDephase`, or conclusion-bearing `Prop` fields). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped BigOperators Classical

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Verdict SixBirdsQGGR.Verdict.ConcreteSemantics
open SixBirdsQGGR.Integration.Stage4Argument

/-- Instrument, timing, and calibration provenance metadata (NOT a proof of physical coverage). -/
structure InterventionProvenance where
  instrumentId : String
  timingWindowId : String
  calibrationId : String
  calibrationAlpha : ℚ
  coherenceHalfWidth : ℚ
  calibrated : Bool
  deriving DecidableEq, Repr

/-- Raw experimental preparation command requested of the apparatus.
Compatibility NEVER reads this command tag as a substitute for measured outcomes. -/
inductive PreparationCommand where
  | baselineObserved
  | requestDiagonalControl
  | requestCrossedGrid
  | requestSourceOff
  | requestRecombination
  deriving DecidableEq, Repr

/-- Structured outcome of a preparation attempt.
An unsuccessful attempt (`failed`) records an operational failure, NOT physical impossibility. -/
inductive AttemptStatus where
  | succeeded
  | failed (reason : String)
  deriving DecidableEq, Repr

/-- Independently reconstructed order-control coherence and population enclosures. -/
structure ControlCoherenceReading where
  command : PreparationCommand
  status : AttemptStatus
  reCoherence : Option Records.Interval
  pop0 : Option Records.Interval
  pop1 : Option Records.Interval
  deriving DecidableEq, Repr

/-- Independently acquired crossed-parent interval enclosures on the 2x2 seed grid. -/
structure CrossedParentEnclosure where
  q00 : Option Records.Interval
  q10 : Option Records.Interval
  g00 : Option Records.Interval
  g01 : Option Records.Interval
  etaQ : ℚ
  etaG : ℚ
  deriving DecidableEq, Repr

/-- Independently acquired witness and added-recombination interval enclosures. -/
structure WitnessRecombinationReading where
  matchedParentsReported : Bool
  coherentWitness : Option Records.Interval
  dephasedWitness : Option Records.Interval
  coherentRecombination : Option Records.Interval
  dephasedRecombination : Option Records.Interval
  deriving DecidableEq, Repr

/-- Independently acquired source on/off intervention interval enclosures. -/
structure SourceToggleReading where
  onForce : Option Records.Interval
  offForce : Option Records.Interval
  onBranch0CHSH : Option Records.Interval
  offBranch0CHSH : Option Records.Interval
  deriving DecidableEq, Repr

/-- Extended experimental observation record with explicit forgetful projection
back to the frozen `Records.RawRecord`. Contains only independently acquired
readings and instrument provenance — zero semantic label fields. -/
structure ExtendedRecord where
  base : Records.RawRecord
  provenance : InterventionProvenance
  controlChallenge : Option ControlCoherenceReading
  crossedParents : Option CrossedParentEnclosure
  witnessReading : Option WitnessRecombinationReading
  sourceToggle : Option SourceToggleReading
  extraReadings : List ControlCoherenceReading

/-- Explicit forgetful projection returning the frozen `Records.RawRecord`. -/
def ExtendedRecord.forget (d : ExtendedRecord) : Records.RawRecord := d.base

theorem ExtendedRecord.forget_classify (d : ExtendedRecord) :
    Records.classify d.forget = Records.classify d.base := rfl

/-- Append an additional independently acquired control reading without altering the baseline record. -/
def ExtendedRecord.addReading (d : ExtendedRecord) (c : ControlCoherenceReading) : ExtendedRecord :=
  { d with extraReadings := c :: d.extraReadings }

theorem ExtendedRecord.addReading_forget (d : ExtendedRecord) (c : ControlCoherenceReading) :
    (d.addReading c).forget = d.forget := rfl

/-- Symmetric rational interval centered at `0` (diagonal control coherence `Re ρ_01 = 0`). -/
def diagonalInterval (w : ℚ) : Records.Interval := ⟨-w, w⟩

/-- Symmetric rational interval centered at `1/2` (coherent control coherence `Re ρ_01 = 1/2`). -/
def coherentInterval (w : ℚ) : Records.Interval := ⟨1/2 - w, 1/2 + w⟩

theorem diagonalInterval_wellFormed (w : ℚ) (hw : 0 ≤ w) : (diagonalInterval w).WellFormed := by
  unfold Records.Interval.WellFormed diagonalInterval
  linarith

theorem coherentInterval_wellFormed (w : ℚ) (hw : 0 ≤ w) : (coherentInterval w).WellFormed := by
  unfold Records.Interval.WellFormed coherentInterval
  linarith

theorem diagonalInterval_covers_zero (w : ℚ) (hw : 0 ≤ w) :
    (diagonalInterval w).Covers (0 : ℝ) := by
  unfold Records.Interval.Covers diagonalInterval
  have hw' : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  push_cast
  constructor <;> linarith

theorem coherentInterval_covers_half (w : ℚ) (hw : 0 ≤ w) :
    (coherentInterval w).Covers (1/2 : ℝ) := by
  unfold Records.Interval.Covers coherentInterval
  have hw' : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  push_cast
  constructor <;> linarith

/-- Exact separation threshold: any half-width `w < 1/4` makes the diagonal (`0`)
and coherent (`1/2`) coherence intervals strictly disjoint. -/
theorem diagonal_coherent_disjoint (w : ℚ) (hw : w < 1/4) :
    ∀ x : ℝ, ¬ ((diagonalInterval w).Covers x ∧ (coherentInterval w).Covers x) := by
  intro x ⟨hd, hc⟩
  unfold Records.Interval.Covers diagonalInterval at hd
  unfold Records.Interval.Covers coherentInterval at hc
  have hw' : (w : ℝ) < (1/4 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hw
  push_cast at hd hc
  linarith [hd.2, hc.1]

/-- Sharpness at `w = 1/4`: the two intervals touch at `1/4` (not disjoint). -/
theorem diagonal_coherent_touch_quarter :
    (diagonalInterval (1/4)).Covers (1/4 : ℝ) ∧ (coherentInterval (1/4)).Covers (1/4 : ℝ) := by
  unfold Records.Interval.Covers diagonalInterval coherentInterval
  norm_num

/-- Overlap at `w = 3/8`: both intervals cover `1/4` (not disjoint). -/
theorem diagonal_coherent_overlap_three_eighths :
    (diagonalInterval (3/8)).Covers (1/4 : ℝ) ∧ (coherentInterval (3/8)).Covers (1/4 : ℝ) := by
  unfold Records.Interval.Covers diagonalInterval coherentInterval
  norm_num

/-- Any interval with upper endpoint `< 1/2` excludes `1/2`. -/
theorem interval_excludes_half_of_hi_lt (i : Records.Interval) (hhi : i.hi < 1/2) :
    ¬ i.Covers (1/2 : ℝ) := by
  intro hc
  have hhi' : (i.hi : ℝ) < (1/2 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hhi
  linarith [hc.2]

/-- Changing the provenance domain tag (e.g., to fake `.actualSource`) has zero effect on
the frozen classifier `Records.classify` or on physical enclosure `Records.Encloses`. -/
theorem classify_domain_invariant (d : Records.RawRecord) (dom : Records.RecordDomain) :
    Records.classify { d with domain := dom } = Records.classify d := rfl

theorem encloses_domain_invariant (d : Records.RawRecord) (dom : Records.RecordDomain) (m : Model) :
    Records.Encloses { d with domain := dom } m ↔ Records.Encloses d m := Iff.rfl

/-- Missing mechanism audit (`⟨none, none, none⟩`) forces `.unresolved` mechanism. -/
theorem missing_mechanism_audit_unresolved (d : Records.RawRecord)
    (hm : d.mechanismEvidence = ⟨none, none, none⟩) :
    (Records.rowOf d).mechanism = .unresolved := by
  simp [Records.rowOf, hm, Records.mechanism]

/-- Missing error-model validation (`errorModel = .unvalidated`) forces `ready = false`
and collapses all four observable coordinates to `.unknown`. -/
theorem unvalidated_errorModel_unknown (d : Records.RawRecord)
    (hu : d.errorModel = .unvalidated) :
    Records.ready d = false ∧
    (Records.rowOf d).med = .unknown ∧
    (Records.rowOf d).gie = .unknown ∧
    (Records.rowOf d).order = .unknown ∧
    (Records.rowOf d).hybrid = .unknown := by
  have hr : Records.ready d = false := by simp [Records.ready, hu]
  have htr : Records.temporalReady d = false := by simp [Records.temporalReady, hr]
  refine ⟨hr, ?_, ?_, ?_, ?_⟩ <;> simp [Records.rowOf, hr, htr, Records.scalar, Records.temporal]

/-- Retained unknown coordinate control: omitting `spectrum` leaves `.hybrid = .unknown`
while preserving validity and all other coordinates. -/
theorem omitted_spectrum_retains_unknown (d : Records.RawRecord)
    (hvalid : Records.invalidReason d = none)
    (hspec : d.spectrum = none) :
    Records.classify d = .valid (Records.rowOf d) ∧ (Records.rowOf d).hybrid = .unknown := by
  refine ⟨by simp [Records.classify, hvalid], ?_⟩
  simp [Records.rowOf, hspec, Records.scalar]

end SixBirdsQGGR.Completion.Ext
