import SixBirdsQGGR.Integration.Stage4Argument

/-! A sufficient registration-to-adequacy contract. The original raw map,
complete trial probability law, source model and fixed classifier stay
visible. Acquisition has positive probability and is independent of the
decoded signs, the target row's realization and the verdict. -/

noncomputable section
set_option autoImplicit false

namespace SixBirdsQGGR.Integration.Stage4Argument

open MeasureTheory Verdict Verdict.ConcreteSemantics
universe u

/-- Preregistered maximum widths in the original readout units. -/
structure Resolution where
  force : ℚ
  negativity : ℚ
  mass : ℚ
  absCHSH : ℚ
  spectrum : ℚ

def Measures (data : Option Records.Interval) (width : ℚ) : Prop :=
  ∃ i : Records.Interval, data = some i ∧ i.hi - i.lo ≤ width

/-- An inference row asks only for tests it consumes. The original classifier
can still return unknown inside a dead band. TO uses both branch masses
and scores. A named mechanism must have its own recorded audit. -/
structure TestsPresent (r : Row) (d : Records.RawRecord) (width : Resolution) : Prop where
  ready : Records.ready d = true
  force : r.med ≠ .unknown → Measures d.force width.force
  negativity : r.gie ≠ .unknown → Measures d.negativity width.negativity
  temporal : temporalKnown r → Records.temporalReady d = true ∧
    ∃ t : Records.Temporal, d.branches = some t ∧
      ∀ z, ((t z).mass.hi - (t z).mass.lo ≤ width.mass) ∧
        ((t z).absCHSH.hi - (t z).absCHSH.lo ≤ width.absCHSH)
  spectrum : hybridKnown r → Measures d.spectrum width.spectrum
  mechanism : r.mechanism ≠ .unresolved → Records.mechanism d.mechanismEvidence = r.mechanism

/-- The acquisition event measures precision and enclosure of the declared
tests on the same raw record. Invalid or unacquired outcomes stay in
the carrier and law. -/
def Protocol.Acquired (p : Protocol.{u}) (r : Row) (width : Resolution) : Set p.Outcome :=
  {ω | (∃ q, Records.classify (p.raw ω) = .valid q) ∧
    TestsPresent r (p.raw ω) width ∧ Records.Encloses (p.raw ω) p.model}

/-- The positive probability and maintained laws are independent physical
inputs. The maintained-law audit is indexed by the intended inference row
and exact source, so an unknown decoded outcome cannot erase that audit. -/
structure AssayEvidence (p : Protocol.{u}) (r : Row) (width : Resolution) : Prop where
  registration : p.RegisteredFor r
  measurable : @MeasurableSet p.Outcome p.measurable (p.Acquired r width)
  positive : 0 < p.law (p.Acquired r width)
  maintained : ∀ ω ∈ p.Acquired r width, MaintainedAudit (p.raw ω) r p.model

/-- The error/width trade-off for the actual admitted scalar classifier. -/
theorem scalar_positive_of_resolution (i : Records.Interval) (x : ℝ)
    (cut error width : ℚ) (covers : i.Covers x) (precision : i.hi - i.lo ≤ width)
    (gap : (cut : ℝ) + (error : ℝ) + (width : ℝ) < x) :
    Records.scalar (some i) cut error = .pos := by
  have precision' : (i.hi : ℝ) - (i.lo : ℝ) ≤ (width : ℝ) := by exact_mod_cast precision
  have lower : (cut : ℝ) + (error : ℝ) < (i.lo : ℝ) := by linarith [covers.2]
  have lower' : cut + error < i.lo := by exact_mod_cast lower
  simp [Records.scalar, lower']

theorem scalar_negative_of_resolution (i : Records.Interval) (x : ℝ)
    (cut error width : ℚ) (covers : i.Covers x) (precision : i.hi - i.lo ≤ width)
    (nonnegativeError : 0 ≤ error)
    (gap : x + (width : ℝ) + (error : ℝ) ≤ (cut : ℝ)) :
    Records.scalar (some i) cut error = .neg := by
  have precision' : (i.hi : ℝ) - (i.lo : ℝ) ≤ (width : ℝ) := by exact_mod_cast precision
  have upper : (i.hi : ℝ) + (error : ℝ) ≤ (cut : ℝ) := by linarith [covers.1]
  have upper' : i.hi + error ≤ cut := by exact_mod_cast upper
  have notLower : ¬ cut + error < i.lo := by
    have ordered : (i.lo : ℝ) ≤ (i.hi : ℝ) := covers.1.trans covers.2
    have ordered' : i.lo ≤ i.hi := by exact_mod_cast ordered
    linarith
  simp [Records.scalar, notLower, upper']

/-- Illustrates quantitative consumption for the original MED discriminator.
The numerical acquisition bound and the same-source signal margin enter as
separate premises. A qualitative `AssayEvidence.positive` supplies neither. -/
theorem force_positive_power_of_resolution (p : Protocol.{u}) (r : Row)
    (width : Resolution) (forceTest : r.med ≠ .unknown) (power : ENNReal)
    (probability : power ≤ p.law (p.Acquired r width))
    (separation : ((1/40 : ℚ) : ℝ) + ((1/1000 : ℚ) : ℝ) + (width.force : ℝ) <
      forceSignal p.model) :
    power ≤ p.law {ω | ∃ q, Records.classify (p.raw ω) = .valid q ∧ q.med = .pos} := by
  refine probability.trans (measure_mono ?_)
  intro ω h
  obtain ⟨⟨q, decoded⟩, tests, enclosed⟩ := h
  obtain ⟨i, measured, bounded⟩ := tests.force forceTest
  have covers : i.Covers (forceSignal p.model) := by
    have hforce := enclosed.1
    rw [measured] at hforce
    exact hforce
  have detected := scalar_positive_of_resolution i (forceSignal p.model) (1/40) (1/1000)
    width.force covers bounded separation
  have flagged : (Records.rowOf (p.raw ω)).med = .pos := by
    change Records.scalar (if Records.ready (p.raw ω) then (p.raw ω).force else none)
      (1/40) (1/1000) = .pos
    simp only [tests.ready, if_true, measured]
    exact detected
  have attached : Records.rowOf (p.raw ω) = q := by
    unfold Records.classify at decoded
    cases h : Records.invalidReason (p.raw ω) with
    | none => exact Records.Result.valid.inj (by simpa only [h] using decoded)
    | some reason => simp [h] at decoded
  exact ⟨q, decoded, attached ▸ flagged⟩

theorem assay_rejects_empty_acquisition (p : Protocol.{u}) (r : Row)
    (width : Resolution) (empty : ∀ ω, ω ∉ p.Acquired r width) :
    ¬ AssayEvidence p r width := by
  intro assay
  have zeroSet : p.Acquired r width = ∅ := Set.eq_empty_iff_forall_notMem.mpr empty
  have positive := assay.positive
  rw [zeroSet, measure_empty] at positive
  exact (lt_irrefl 0) positive

/-- Applying the existing valid-outcome theorem to the acquired sample
returns the maintained intended-row laws and the actual *decoded* row.
No comparison between the requested and decoded signs is assumed. -/
theorem assay_return (p : Protocol.{u}) (r : Row) (width : Resolution)
    (assay : AssayEvidence p r width) (evidence : ProtocolEvidence p)
    (ω : p.Outcome) (acquired : ω ∈ p.Acquired r width) :
    MaintainedAudit (p.raw ω) r p.model ∧
    ∃ q, Records.classify (p.raw ω) = .valid q ∧ p.model ∈ B q ∧
      ∀ ell, semantics.report q = .conclusive ell →
        certificate q ell p.model ∧ GuardLaw q p.model ∧ ConsumedCertificate q ell p.model := by
  have maintained := assay.maintained ω acquired
  obtain ⟨⟨q, decoded⟩, _, enclosed⟩ := acquired
  have h := (protocol_return p evidence).2 ω q decoded (fun hf => hf enclosed)
  exact ⟨maintained, q, decoded, h.1, h.2.2⟩

def AdequacyProtocolCoverage {I : Type u} (protocols : I → Protocol.{u})
    (declaredWidths : I → Row → Resolution) : Prop :=
  ∀ (family : TargetFamily) (r : Row), family.Contains r →
    (∀ m : Model, m ∉ B r) ∨ ∃ i, AssayEvidence (protocols i) r (declaredWidths i r)

theorem AdequacyProtocolCoverage.registered {I : Type u} {protocols : I → Protocol.{u}}
    {declaredWidths : I → Row → Resolution}
    (h : AdequacyProtocolCoverage protocols declaredWidths) : OriginalProtocolCoverage protocols := by
  intro family r hr
  rcases h family r hr with empty | ⟨i, assay⟩
  · exact Or.inl empty
  · exact Or.inr ⟨i, assay.registration⟩

theorem adequacy_protocol_return {I : Type u} {protocols : I → Protocol.{u}}
    {declaredWidths : I → Row → Resolution}
    (coverage : AdequacyProtocolCoverage protocols declaredWidths)
    (audits : ∀ i, ProtocolEvidence (protocols i))
    (family : TargetFamily) (r : Row) (scope : family.Contains r) :
    (∀ m : Model, m ∉ B r) ∨ ∃ i, AssayEvidence (protocols i) r (declaredWidths i r) ∧
      ∀ ω ∈ (protocols i).Acquired r (declaredWidths i r),
        MaintainedAudit ((protocols i).raw ω) r (protocols i).model ∧
        ∃ q, Records.classify ((protocols i).raw ω) = .valid q ∧ (protocols i).model ∈ B q ∧
          ∀ ell, semantics.report q = .conclusive ell →
            certificate q ell (protocols i).model ∧ GuardLaw q (protocols i).model ∧
              ConsumedCertificate q ell (protocols i).model := by
  rcases coverage family r scope with empty | ⟨i, assay⟩
  · exact Or.inl empty
  · exact Or.inr ⟨i, assay, assay_return _ _ _ assay (audits i)⟩

/-- The established argument is retained. Each claimed assay also returns its
same-source maintained laws and exact classifier-to-certificate implication. -/
def argument_delivery_with_assays
    (rows : (r : Row) → RowEvidence r)
    {I : Type u} (protocols : I → Protocol.{u})
    (declaredWidths : I → Row → Resolution)
    (coverage : AdequacyProtocolCoverage protocols declaredWidths)
    (audits : ∀ i, ProtocolEvidence (protocols i)) :=
  And.intro (argument_delivery rows protocols coverage.registered audits)
    (adequacy_protocol_return coverage audits)

end SixBirdsQGGR.Integration.Stage4Argument
end

#print axioms SixBirdsQGGR.Integration.Stage4Argument.scalar_positive_of_resolution
#print axioms SixBirdsQGGR.Integration.Stage4Argument.scalar_negative_of_resolution
#print axioms SixBirdsQGGR.Integration.Stage4Argument.force_positive_power_of_resolution
#print axioms SixBirdsQGGR.Integration.Stage4Argument.assay_rejects_empty_acquisition
#print axioms SixBirdsQGGR.Integration.Stage4Argument.assay_return
#print axioms SixBirdsQGGR.Integration.Stage4Argument.adequacy_protocol_return
#print axioms SixBirdsQGGR.Integration.Stage4Argument.argument_delivery_with_assays
