import SixBirdsQGGR.Verdict.CoherentJournal.CoherentJournalMediatedZero
import SixBirdsQGGR.Verdict.OriginalCoverage
import SixBirdsQGGR.Verdict.OriginalShadowGControl

/-! Ordered report and raw-record coverage for the same fixed-source named
journal. The hypotheses are the existing named spectral source inputs. -/
noncomputable section
set_option autoImplicit false

namespace SixBirdsQGGR.Verdict.CoherentJournal
open Process Mediation ConcreteSemantics

section
variable (target : {v : Qubit → ℂ // Normalized v}) (spectral : SpectralSource)
  (temporal : TemporalSource) (p : HybridSpectralTest.EnvironmentalParameters) (sourceMass : ℝ)

local notation "HModel" => hybridModel target spectral temporal p sourceMass

theorem named_hybrid_lawful_compatible
    (hnamed : spectral.source = .environmental p) (hPlanck : 0 < p.mp)
    (hmB : 0 < sourceMass) (hspectral : SpectralLaw spectral)
    (hPSD : HybridSpectralTest.psdThreshold + HybridSpectralTest.relativeMargin *
      HybridSpectralTest.psdThreshold < namedPSD spectral HybridSpectralTest.testedFrequency) :
    LawfulCompatible hybridRow HModel := by
  have hm := conditional_hybrid_compatibility target spectral temporal p sourceMass
    hnamed hPlanck hmB hspectral hPSD
  have hshadow : ShadowQPredicate HModel :=
    (mixed_control_journal_shadow_predicates target (HModel).force spectral temporal).1
  exact ⟨hm, hshadow.2.1⟩

private theorem not_foreclosed_of_journal (hlaw : LawfulCompatible hybridRow HModel) :
    ¬ ForeclosurePredicate hybridRow := by
  intro hfore
  exact hfore.2 HModel (journal_within_refinement _ _ _ _ _) hlaw

include target temporal in
/-- The named positive-force row reaches the ordered unclassified branch. -/
theorem conditional_named_hybrid_report_unclassified
    (hnamed : spectral.source = .environmental p) (hPlanck : 0 < p.mp)
    (hmB : 0 < sourceMass) (hspectral : SpectralLaw spectral)
    (hPSD : HybridSpectralTest.psdThreshold + HybridSpectralTest.relativeMargin *
      HybridSpectralTest.psdThreshold < namedPSD spectral HybridSpectralTest.testedFrequency) :
    semantics.report hybridRow = .undetermined .unclassifiedModel := by
  have hlaw := named_hybrid_lawful_compatible target spectral temporal p sourceMass
    hnamed hPlanck hmB hspectral hPSD
  exact OriginalCoverage.positive_force_report_of_not_foreclosed hybridRow rfl ⟨HModel, hlaw.1⟩
    (not_foreclosed_of_journal target spectral temporal p sourceMass hlaw)

/-- Full represented mediator access fails the literal GPT atomic-frame
test, as witnessed by two noncommuting matrix units. -/
theorem named_hybrid_not_GPT : ¬ classicality .gpt HModel := by
  rintro ⟨⟨k, P, hP⟩, _⟩
  let X : CMatrix (Fin 16) (Fin 16) := Matrix.single 0 1 1
  let Z : CMatrix (Fin 16) (Fin 16) := Matrix.single 1 0 1
  have hXZ := OriginalShadowGControl.atomic_access_commutes HModel k P hP X Z
    (by change X ∈ (⊤ : StarSubalgebra ℂ (CMatrix (Fin 16) (Fin 16))); exact StarSubalgebra.mem_top)
    (by change Z ∈ (⊤ : StarSubalgebra ℂ (CMatrix (Fin 16) (Fin 16))); exact StarSubalgebra.mem_top)
  have he := congrArg (fun M : CMatrix (Fin 16) (Fin 16) => M 0 0) hXZ
  norm_num [X, Z, Matrix.single_mul_single_same, Matrix.single_apply] at he

/-- The exact finite raw-record envelope does not restore a uniform
positive gap after restricting to lawful candidates failing the GPT test. -/
theorem conditional_named_hybrid_record_no_uniform_gap
    (hnamed : spectral.source = .environmental p) (hPlanck : 0 < p.mp)
    (hmB : 0 < sourceMass) (hspectral : SpectralLaw spectral)
    (hPSD : HybridSpectralTest.psdThreshold + HybridSpectralTest.relativeMargin *
      HybridSpectralTest.psdThreshold < namedPSD spectral HybridSpectralTest.testedFrequency)
    (d : Records.RawRecord) (he : Records.Encloses d HModel)
    (ha : Records.MechanismCovers d.mechanismEvidence HModel)
    (upper : ℝ) (hu : 0 ≤ upper) :
    ¬∃ gap : ℝ, 0 < gap ∧ ∀ m : Model,
      refinementFamily.Within m → LawfulCompatible hybridRow m → ¬ classicality .gpt m →
      Records.Encloses d m → Records.MechanismCovers d.mechanismEvidence m →
      upper + gap ≤ entanglementSignal m := by
  rintro ⟨gap, hg, hall⟩
  have hlaw := named_hybrid_lawful_compatible target spectral temporal p sourceMass
    hnamed hPlanck hmB hspectral hPSD
  obtain ⟨_, hw, hzero⟩ := named_hybrid_mediated_zero target spectral temporal p sourceMass
    hnamed hPlanck hmB hspectral hPSD
  have hgap := hall HModel hw hlaw
    (named_hybrid_not_GPT target spectral temporal p sourceMass) he ha
  rw [hzero] at hgap
  exact (not_le_of_gt (add_pos_of_nonneg_of_pos hu hg)) hgap

/-- An enclosing original raw record still admits an uncovered model on the
same source, physical point and mechanism audit. -/
theorem conditional_named_hybrid_same_record_unclassified
    (hnamed : spectral.source = .environmental p) (hPlanck : 0 < p.mp)
    (hmB : 0 < sourceMass) (hspectral : SpectralLaw spectral)
    (hPSD : HybridSpectralTest.psdThreshold + HybridSpectralTest.relativeMargin *
      HybridSpectralTest.psdThreshold < namedPSD spectral HybridSpectralTest.testedFrequency)
    (d : Records.RawRecord) (he : Records.Encloses d HModel)
    (ha : Records.MechanismCovers d.mechanismEvidence HModel) :
    ∃ n ∈ B hybridRow, Records.Encloses d n ∧ Records.MechanismCovers d.mechanismEvidence n ∧
      ∀ ell, ¬ certificate hybridRow ell n := by
  have hlaw := named_hybrid_lawful_compatible target spectral temporal p sourceMass
    hnamed hPlanck hmB hspectral hPSD
  exact OriginalCoverage.same_record_has_unclassified d hybridRow HModel hlaw.1
    (not_foreclosed_of_journal target spectral temporal p sourceMass hlaw) he ha

end

#print axioms named_hybrid_lawful_compatible
#print axioms conditional_named_hybrid_report_unclassified
#print axioms named_hybrid_not_GPT
#print axioms conditional_named_hybrid_record_no_uniform_gap
#print axioms conditional_named_hybrid_same_record_unclassified
end SixBirdsQGGR.Verdict.CoherentJournal
