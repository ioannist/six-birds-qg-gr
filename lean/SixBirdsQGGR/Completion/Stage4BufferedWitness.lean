import SixBirdsQGGR.Completion.TransportHeadline
import SixBirdsQGGR.Completion.CheckedAssayCoverage
import SixBirdsQGGR.Completion.PrimaryReasons
import SixBirdsQGGR.Verdict.RowTransports

/-! Same-model observation-to-verdict theorem across all 45 headline rows
`H(r) ≡ r.mechanism = .seqAGBG ∧ r.gie = .pos ∧ r.order = .pos`.

The exact transported buffered headline witness
`headlineWitness r = resetForce (delayed Positive.candidate) u_r s_r`
simultaneously satisfies `Gravity.Buffered`, both semantic admission regimes
(`B r` and `Earned.audited`), `ShadowGPredicate`, and full `Assay.Eligible`.
Without invoking the over-specialized `Assay.Separated` interface, the general
resolution inequalities prove that every acquired raw record decodes literally
to the idempotent normalized row `normalizeHeadline r` with
`headlineWitness (normalizeHeadline r) = headlineWitness r`, preserving
same-model compatibility and unconditional `.shadowG` certificate consumption. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Stage4
open Verdict Verdict.ConcreteSemantics Integration.Stage4Argument
open RowTransports

def Headline (r : Row) : Prop :=
  r.mechanism = .seqAGBG ∧ r.gie = .pos ∧ r.order = .pos

instance headlineDecidable (r : Row) : Decidable (Headline r) := by
  unfold Headline
  infer_instance

def normalizeHeadline (r : Row) : Row :=
  { r with
    med := if r.med = .neg then .neg else .pos
    hybrid := if r.hybrid = .pos then .pos else .neg }

def headlineForceUnit (r : Row) : ℝ :=
  if r.med = .neg then 100 else 1

def headlineSpectral (r : Row) : SpectralSource :=
  if r.hybrid = .pos then OriginalNoiseAlternative.Noise.spectral else OriginalNullWitness.spectral

def headlineWitness (r : Row) : Model :=
  resetForce (Gravity.delayed Positive.candidate) (headlineForceUnit r) (headlineSpectral r)

private theorem delayed_candidate_witness :
    Gravity.Buffered (Gravity.delayed Positive.candidate) ∧
    Gravity.delayed Positive.candidate ∈ B (OriginalDisjointControl.row .gpt) ∧
    ShadowGPredicate (Gravity.delayed Positive.candidate) := by
  obtain ⟨hb, hm, hsg, _⟩ := Gravity.buffered_headline.1 .gpt
  exact ⟨hb, hm, hsg⟩

def bufferedHeadlineShadowG : Membership (OriginalDisjointControl.row .gpt) .shadowG :=
  .supported (Gravity.delayed Positive.candidate)
    delayed_candidate_witness.2.1 delayed_candidate_witness.2.2

def bufferedAllRowsEvidence (r : Row) : RowEvidence r :=
  Instances.allRowsEvidence bufferedHeadlineShadowG r

theorem normalizeHeadline_idempotent (r : Row) :
    normalizeHeadline (normalizeHeadline r) = normalizeHeadline r := by
  rcases r with ⟨med, mech, gie, ord, hyb, comp⟩
  cases med <;> cases hyb <;> rfl

theorem normalizeHeadline_headline (r : Row) (hr : Headline r) :
    Headline (normalizeHeadline r) :=
  hr

theorem headlineWitness_normalize (r : Row) :
    headlineWitness (normalizeHeadline r) = headlineWitness r := by
  rcases r with ⟨med, mech, gie, ord, hyb, comp⟩
  cases med <;> cases hyb <;> rfl

theorem headline_row_counts :
    (allRows.filter fun r => decide (Headline r)).length = 45 ∧
    ((allRows.filter fun r => decide (Headline r)).map normalizeHeadline).eraseDups.length = 20 := by
  decide +kernel

private theorem headlineForceUnit_pos (r : Row) : 0 < headlineForceUnit r := by
  unfold headlineForceUnit
  split_ifs <;> norm_num

private theorem headlineWitness_eq_delayed (r : Row) :
    headlineWitness r =
      Gravity.delayed (resetForce Positive.candidate (headlineForceUnit r) (headlineSpectral r)) :=
  rfl

theorem headlineWitness_buffered (r : Row) :
    Gravity.Buffered (headlineWitness r) := by
  rw [headlineWitness_eq_delayed]
  have hs : Gravity.UnitSource
      (resetForce Positive.candidate (headlineForceUnit r) (headlineSpectral r)).force :=
    ⟨resetForce_newton (headlineForceUnit r) (headlineForceUnit_pos r), rfl, rfl, rfl⟩
  exact Gravity.buffered_implementation _ hs Positive.timing_law Positive.temporal_attachment

theorem headlineWitness_in_B (r : Row) (hr : Headline r) :
    headlineWitness r ∈ B r := by
  have hm := resetForce_compatible (OriginalDisjointControl.row .gpt)
    (Gravity.delayed Positive.candidate) delayed_candidate_witness.2.1
    r.med r.hybrid r.comparator
  have hrow : { OriginalDisjointControl.row .gpt with
      med := r.med, hybrid := r.hybrid, comparator := r.comparator } = r := by
    cases r
    simp only [OriginalDisjointControl.row] at *
    rcases hr with ⟨rfl, rfl, rfl⟩
    rfl
  exact hrow ▸ hm

theorem headlineWitness_audited (r : Row) (hr : Headline r) :
    Earned.audited.Compatible r (headlineWitness r) := by
  refine (Earned.passes r (headlineWitness r)).mpr ⟨headlineWitness_in_B r hr, ?_, ?_⟩
  · exact Positive.matter_sep
  · intro hd
    rw [hr.1] at hd
    cases hd

theorem headlineWitness_shadowG (r : Row) :
    ShadowGPredicate (headlineWitness r) :=
  resetForce_shadowG (Gravity.delayed Positive.candidate)
    (headlineForceUnit r) (headlineSpectral r) delayed_candidate_witness.2.2

private theorem headlineSpectral_shape (c : Tri) :
    Assay.Pulse.Shape (if c = .pos then OriginalNoiseAlternative.Noise.spectral
      else OriginalNullWitness.spectral) := by
  split_ifs
  · refine ⟨fun _ v => OriginalNoiseAlternative.Noise.seed v, ?_, ?_, ?_⟩
    · change Measurable (fun x : ℝ × ℝ => 2 * x.2 - 1)
      fun_prop
    · intro _ _ v hv
      unfold OriginalNoiseAlternative.Noise.seed
      exact abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · intro u v t
      simp only [OriginalNoiseAlternative.Noise.spectral, one_mul]
  · refine ⟨fun _ _ => 0, measurable_const, ?_, ?_⟩
    · intro _ _ _ _
      norm_num
    · intro u v t
      simp [OriginalNullWitness.spectral]

private theorem headlineWitness_entanglement (r : Row) :
    (527 / 5000 : ℝ) ≤ entanglementSignal (headlineWitness r) := by
  change (527 / 5000 : ℝ) ≤ entanglementSignal (Gravity.delayed Positive.candidate)
  exact (Gravity.buffered_headline.1 .gpt).2.2.2.2.2.2.2.1

private theorem headlineWitness_bell (r : Row) (z : Fin 2) :
    bellMass (headlineWitness r) (headlineWitness r).point z = 1 / 2 ∧
    bellScore (headlineWitness r) (headlineWitness r).point z =
      Positive.sign z * (2 * Real.sqrt 2) := by
  change bellMass (Gravity.delayed Positive.candidate) (Gravity.delayed Positive.candidate).point z =
      1 / 2 ∧
    bellScore (Gravity.delayed Positive.candidate) (Gravity.delayed Positive.candidate).point z =
      Positive.sign z * (2 * Real.sqrt 2)
  exact (Gravity.buffered_headline.1 .gpt).2.2.2.2.2.2.2.2.2 z

theorem headlineWitness_eligible (r : Row) (hr : Headline r) :
    Assay.Eligible r (headlineWitness r) := by
  have hb := headlineWitness_in_B r hr
  have ha := headlineWitness_audited r hr
  have hspec : SpectralLaw (headlineWitness r).spectral ∧ HybridCouplingLaw (headlineWitness r) := by
    change SpectralLaw (headlineSpectral r) ∧
      HybridCouplingLaw (resetForce (Gravity.delayed Positive.candidate)
        (headlineForceUnit r) (headlineSpectral r))
    unfold headlineSpectral
    split_ifs
    · exact ⟨OriginalNoiseAlternative.Noise.actual_spectral_law, rfl, rfl, trivial⟩
    · exact ⟨OriginalNullWitness.actual_spectral_law, rfl, rfl, trivial⟩
  have hrange : forceSignal (headlineWitness r) ≤ 1 := by
    change forceSignal (resetForce (Gravity.delayed Positive.candidate)
      (headlineForceUnit r) (headlineSpectral r)) ≤ 1
    rw [resetForce_forceSignal]
    unfold headlineForceUnit
    split_ifs <;> norm_num
  have hgap : Parity.Gap (headlineWitness r) := by
    intro z
    rw [(headlineWitness_bell r z).1]
    exact Or.inr (by norm_num)
  exact {
    admission := hb.1
    inspection := ((Earned.passes r (headlineWitness r)).mp ha).2
    sequential := fun _ => rfl
    newton := hb.2.1.2.1
    generator := hb.2.1.2.2.1
    zych := (headlineWitness_buffered r).legal
    xUniform := fun _ => rfl
    yUniform := fun _ => rfl
    same := Positive.temporal_attachment
    spectrum := hspec.1
    coupled := hspec.2
    range := hrange
    response := headlineSpectral_shape r.hybrid
    gap := hgap
  }

theorem headlineWitness_sharp_acquisition (r : Row) (hr : Headline r) :
    ProtocolEvidence (Assay.protocol r (headlineWitness r)) ∧
    AssayEvidence (Assay.protocol r (headlineWitness r)) r Adequacy.uniformResolution ∧
    (Assay.protocol r (headlineWitness r)).law
      (Assay.protocol r (headlineWitness r)).EnclosureFailure ≤ ENNReal.ofReal (11 / 400) ∧
    ENNReal.ofReal (389 / 400) ≤
      (Assay.protocol r (headlineWitness r)).law
        ((Assay.protocol r (headlineWitness r)).Acquired r Adequacy.uniformResolution) ∧
    ENNReal.ofReal (19 / 20) ≤
      (Assay.protocol r (headlineWitness r)).law
        ((Assay.protocol r (headlineWitness r)).Acquired r Adequacy.uniformResolution) := by
  have hel := headlineWitness_eligible r hr
  obtain ⟨hp, ha, h19⟩ := Assay.acquisition r (headlineWitness r) hel
  obtain ⟨_, hfail⟩ := Assay.measured r (headlineWitness r) hel
  let p := Assay.protocol r (headlineWitness r)
  letI : MeasurableSpace p.Outcome := p.measurable
  haveI : IsProbabilityMeasure p.law := hp.probability
  have he : p.Acquired r Adequacy.uniformResolution = p.EnclosureFailureᶜ := by
    apply Set.ext
    intro ω
    constructor
    · exact fun hω hn => hn hω.2.2
    · intro hω
      exact ⟨⟨Records.rowOf (p.raw ω), Assay.valid r (headlineWitness r) ω⟩,
        Assay.present r (headlineWitness r) hel ω, not_not.mp hω⟩
  have h389 : ENNReal.ofReal (389 / 400) ≤ p.law (p.Acquired r Adequacy.uniformResolution) := by
    rw [he, prob_compl_eq_one_sub hp.measurableFailure]
    refine le_trans ?_ (tsub_le_tsub_left hfail 1)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub (1 : ℝ) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact ⟨hp, ha, hfail, h389, h19⟩

theorem headlineWitness_decode_eq (r : Row) (hr : Headline r) (ω : Assay.Data)
    (hω : ω ∈ (Assay.protocol r (headlineWitness r)).Acquired r Adequacy.uniformResolution) :
    Records.classify ((Assay.protocol r (headlineWitness r)).raw ω) =
      .valid (normalizeHeadline r) := by
  have hel := headlineWitness_eligible r hr
  have hvalid := Assay.valid r (headlineWitness r) ω
  obtain ⟨_, _, henc⟩ := hω
  let d := (Assay.protocol r (headlineWitness r)).raw ω
  have hrow : Records.rowOf d = normalizeHeadline r := by
    cases r with
    | mk med mech gie ord hyb comp =>
      rcases hr with ⟨rfl, rfl, rfl⟩
      have hmed : (Records.rowOf d).med = if med = .neg then .neg else .pos := by
        have hcov : (Assay.Potential.interval ω.1.1).Covers
            (forceSignal (headlineWitness ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩)) := henc.1
        have hwid : (Assay.Potential.interval ω.1.1).hi - (Assay.Potential.interval ω.1.1).lo ≤
            (1 / 100 : ℚ) := (Assay.Potential.valid ω.1.1).2
        have hfs : forceSignal (headlineWitness ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩) =
            1 / headlineForceUnit ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩ :=
          resetForce_forceSignal _ _ _
        change Records.scalar (some (Assay.Potential.interval ω.1.1)) (1 / 40) (1 / 1000) = _
        by_cases hmn : med = .neg
        · simp only [hmn, if_true]
          apply scalar_negative_of_resolution (Assay.Potential.interval ω.1.1)
            (forceSignal (headlineWitness ⟨.neg, .seqAGBG, .pos, .pos, hyb, comp⟩))
            (1 / 40) (1 / 1000) (1 / 100) (by simpa [hmn] using hcov) hwid (by norm_num)
          rw [hmn] at hfs
          rw [hfs]
          simp only [headlineForceUnit, if_true]
          norm_num
        · simp only [hmn, if_false]
          apply scalar_positive_of_resolution (Assay.Potential.interval ω.1.1)
            (forceSignal (headlineWitness ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩))
            (1 / 40) (1 / 1000) (1 / 100) hcov hwid
          rw [hfs]
          simp only [headlineForceUnit, hmn, if_false]
          norm_num
      have hmech : (Records.rowOf d).mechanism = .seqAGBG :=
        (Assay.inspection ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩
          (headlineWitness ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩) hel ω).2
      have hgie : (Records.rowOf d).gie = .pos := by
        have hcov : (Tomography.interval ω.2.1).Covers
            (entanglementSignal (headlineWitness ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩)) :=
          henc.2.1
        have hwid : (Tomography.interval ω.2.1).hi - (Tomography.interval ω.2.1).lo ≤ (1 / 200 : ℚ) :=
          (Tomography.rounded_valid (Tomography.estimate (fun i => Tomography.frequency (ω.2.1 i)))).2.le
        have hneg := headlineWitness_entanglement ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩
        change Records.scalar (some (Tomography.interval ω.2.1)) (1 / 100) (1 / 1000) = .pos
        apply scalar_positive_of_resolution (Tomography.interval ω.2.1)
          (entanglementSignal (headlineWitness ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩))
          (1 / 100) (1 / 1000) (1 / 200) hcov hwid
        norm_num at hneg ⊢
        linarith
      have hord : (Records.rowOf d).order = .pos := by
        let t := Parity.estimate true ω.2.2
        have hcov0 := henc.2.2.1 0
        have hrb0 := (Parity.report_bounds true ω.2.2 0).2
        have hmw : ((t 0).mass.hi : ℝ) - ((t 0).mass.lo : ℝ) ≤ ((1 / 10 : ℚ) : ℝ) := by
          exact_mod_cast hrb0.1
        have hsw : ((t 0).absCHSH.hi : ℝ) - ((t 0).absCHSH.lo : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
          exact_mod_cast hrb0.2 rfl
        have hb0 := headlineWitness_bell ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩ 0
        have hmLoR : ((1 / 100 : ℚ) : ℝ) ≤ ((t 0).mass.lo : ℝ) := by
          have hc : (1 / 2 : ℝ) ≤ ((t 0).mass.hi : ℝ) := by
            have h1 : bellMass (headlineWitness ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩)
                (headlineWitness ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩).point 0 ≤
                ((t 0).mass.hi : ℝ) := hcov0.1.2
            rw [hb0.1] at h1
            exact h1
          norm_num at hmw ⊢
          linarith
        have hsLoR : ((2 + 1 / 100 : ℚ) : ℝ) < ((t 0).absCHSH.lo : ℝ) := by
          have hc : |Positive.sign 0 * (2 * Real.sqrt 2)| ≤ ((t 0).absCHSH.hi : ℝ) := by
            have h2 : |bellScore (headlineWitness ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩)
                (headlineWitness ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩).point 0| ≤
                ((t 0).absCHSH.hi : ℝ) := hcov0.2.2
            rw [hb0.2] at h2
            exact h2
          have habs : |Positive.sign 0 * (2 * Real.sqrt 2)| = 2 * Real.sqrt 2 := by
            simp only [Positive.sign, if_true, one_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)]
          rw [habs] at hc
          have hsq : (251 / 100 : ℝ) < 2 * Real.sqrt 2 := by
            nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num at hsw ⊢
          linarith
        have hpos : Records.temporalPositive t :=
          ⟨0, by exact_mod_cast hmLoR, by exact_mod_cast hsLoR⟩
        change Records.temporal true (some t) = .pos
        simp [Records.temporal, hpos]
      have hhyb : (Records.rowOf d).hybrid = if hyb = .pos then .pos else .neg := by
        have hcov : (Assay.Pulse.interval ω.1.2).Covers
            (predictedPSD (headlineWitness ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩).spectral
              HybridSpectralTest.testedFrequency) := henc.2.2.2
        have hwid : (Assay.Pulse.interval ω.1.2).hi - (Assay.Pulse.interval ω.1.2).lo ≤
            (1 / (10 : ℚ) ^ 47) := (Assay.Pulse.valid ω.1.2).2
        change Records.scalar (some (Assay.Pulse.interval ω.1.2))
          (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) = _
        by_cases hhp : hyb = .pos
        · simp only [hhp, if_true]
          apply scalar_positive_of_resolution (Assay.Pulse.interval ω.1.2)
            (predictedPSD (headlineWitness ⟨med, .seqAGBG, .pos, .pos, .pos, comp⟩).spectral
              HybridSpectralTest.testedFrequency)
            (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) (1 / (10 : ℚ) ^ 47)
            (by simpa [hhp] using hcov) hwid
          change ((1 / (10 : ℚ) ^ 46 : ℚ) : ℝ) + ((1 / (10 : ℚ) ^ 48 : ℚ) : ℝ) +
              ((1 / (10 : ℚ) ^ 47 : ℚ) : ℝ) <
            predictedPSD OriginalNoiseAlternative.Noise.spectral HybridSpectralTest.testedFrequency
          rw [OriginalNoiseAlternative.Noise.tested_signal]
          norm_num
        · simp only [hhp, if_false]
          apply scalar_negative_of_resolution (Assay.Pulse.interval ω.1.2)
            (predictedPSD (headlineWitness ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩).spectral
              HybridSpectralTest.testedFrequency)
            (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) (1 / (10 : ℚ) ^ 47)
            hcov hwid (by norm_num)
          have hsp : (headlineWitness ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩).spectral =
              OriginalNullWitness.spectral := by
            change headlineSpectral ⟨med, .seqAGBG, .pos, .pos, hyb, comp⟩ = _
            simp only [headlineSpectral, hhp, if_false]
          rw [hsp, OriginalNullWitness.spectral_signal_zero]
          norm_num
      have hcomp : (Records.rowOf d).comparator = comp := rfl
      cases hq : Records.rowOf d with
      | mk qm qa qg qo qh qc =>
        rw [hq] at hmed hmech hgie hord hhyb hcomp
        dsimp only at hmed hmech hgie hord hhyb hcomp
        subst hmed hmech hgie hord hhyb hcomp
        rfl
  rw [hvalid, hrow]

theorem headline_primary_reasons (r : Row) (hr : Headline r) :
    semantics.report r = .undetermined .unclassifiedModel ∧
    Earned.audited.report r = .undetermined .unclassifiedModel := by
  obtain ⟨hhist, hadd⟩ := Reasons.ordered_census.1 r
  rcases hr with ⟨hmech, hgie, hord⟩
  rw [hhist, hadd, hmech, hgie, hord]
  simp

theorem buffered_headline_assay :
    ((allRows.filter fun r => decide (Headline r)).length = 45 ∧
     ((allRows.filter fun r => decide (Headline r)).map normalizeHeadline).eraseDups.length = 20) ∧
    ∀ r : Row, Headline r →
      normalizeHeadline (normalizeHeadline r) = normalizeHeadline r ∧
      headlineWitness (normalizeHeadline r) = headlineWitness r ∧
      Gravity.Buffered (headlineWitness r) ∧
      headlineWitness r ∈ B r ∧
      Earned.audited.Compatible r (headlineWitness r) ∧
      ShadowGPredicate (headlineWitness r) ∧
      Assay.Eligible r (headlineWitness r) ∧
      ProtocolEvidence (Assay.protocol r (headlineWitness r)) ∧
      AssayEvidence (Assay.protocol r (headlineWitness r)) r Adequacy.uniformResolution ∧
      (Assay.protocol r (headlineWitness r)).law
        (Assay.protocol r (headlineWitness r)).EnclosureFailure ≤ ENNReal.ofReal (11 / 400) ∧
      ENNReal.ofReal (389 / 400) ≤
        (Assay.protocol r (headlineWitness r)).law
          ((Assay.protocol r (headlineWitness r)).Acquired r Adequacy.uniformResolution) ∧
      ENNReal.ofReal (19 / 20) ≤
        (Assay.protocol r (headlineWitness r)).law
          ((Assay.protocol r (headlineWitness r)).Acquired r Adequacy.uniformResolution) ∧
      ∀ ω ∈ (Assay.protocol r (headlineWitness r)).Acquired r Adequacy.uniformResolution,
        Records.classify ((Assay.protocol r (headlineWitness r)).raw ω) =
          .valid (normalizeHeadline r) ∧
        (normalizeHeadline r).comparator = r.comparator ∧
        (normalizeHeadline r).mechanism = r.mechanism ∧
        (r.med ≠ .unknown → (normalizeHeadline r).med = r.med) ∧
        (r.gie ≠ .unknown → (normalizeHeadline r).gie = r.gie) ∧
        (r.order ≠ .unknown → (normalizeHeadline r).order = r.order) ∧
        (r.hybrid ≠ .unknown → (normalizeHeadline r).hybrid = r.hybrid) ∧
        MaintainedAudit ((Assay.protocol r (headlineWitness r)).raw ω) r (headlineWitness r) ∧
        MaintainedAudit ((Assay.protocol r (headlineWitness r)).raw ω)
          (normalizeHeadline r) (headlineWitness r) ∧
        headlineWitness r ∈ B (normalizeHeadline r) ∧
        Earned.audited.Compatible (normalizeHeadline r) (headlineWitness r) ∧
        certificate (normalizeHeadline r) .shadowG (headlineWitness r) ∧
        ConsumedCertificate (normalizeHeadline r) .shadowG (headlineWitness r) ∧
        semantics.report (normalizeHeadline r) = .undetermined .unclassifiedModel ∧
        Earned.audited.report (normalizeHeadline r) = .undetermined .unclassifiedModel ∧
        ((Assay.protocol r (headlineWitness r)).raw ω).domain = .symbolicRow := by
  refine ⟨headline_row_counts, fun r hr => ?_⟩
  obtain ⟨hp, ha, hfail, h389, h19⟩ := headlineWitness_sharp_acquisition r hr
  have hel := headlineWitness_eligible r hr
  refine ⟨normalizeHeadline_idempotent r, headlineWitness_normalize r,
    headlineWitness_buffered r, headlineWitness_in_B r hr, headlineWitness_audited r hr,
    headlineWitness_shadowG r, hel, hp, ha, hfail, h389, h19, fun ω hω => ?_⟩
  have hdec := headlineWitness_decode_eq r hr ω hω
  have hnh := normalizeHeadline_headline r hr
  have hnorm_eq := headlineWitness_normalize r
  have hB_q : headlineWitness r ∈ B (normalizeHeadline r) := by
    rw [← hnorm_eq]
    exact headlineWitness_in_B (normalizeHeadline r) hnh
  have hAud_q : Earned.audited.Compatible (normalizeHeadline r) (headlineWitness r) := by
    rw [← hnorm_eq]
    exact headlineWitness_audited (normalizeHeadline r) hnh
  have hcert_q : certificate (normalizeHeadline r) .shadowG (headlineWitness r) :=
    headlineWitness_shadowG r
  have hcons_q : ConsumedCertificate (normalizeHeadline r) .shadowG (headlineWitness r) :=
    consumed_certificate (normalizeHeadline r) .shadowG (headlineWitness r) hcert_q
  obtain ⟨hrep_s, hrep_a⟩ := headline_primary_reasons (normalizeHeadline r) hnh
  have hmed_rec : r.med ≠ .unknown → (normalizeHeadline r).med = r.med := by
    cases h : r.med <;> simp [normalizeHeadline, h]
  have hhyb_rec : r.hybrid ≠ .unknown → (normalizeHeadline r).hybrid = r.hybrid := by
    cases h : r.hybrid <;> simp [normalizeHeadline, h]
  exact ⟨hdec, rfl, rfl, hmed_rec, fun _ => rfl, fun _ => rfl, hhyb_rec,
    Assay.maintained r (headlineWitness r) hel ω r,
    Assay.maintained r (headlineWitness r) hel ω (normalizeHeadline r),
    hB_q, hAud_q, hcert_q, hcons_q, hrep_s, hrep_a, rfl⟩

#print axioms buffered_headline_assay

end SixBirdsQGGR.Completion.Stage4
