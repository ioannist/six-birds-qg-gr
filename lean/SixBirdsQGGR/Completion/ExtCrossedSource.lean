import SixBirdsQGGR.Completion.ExtCrossedSeeds
import SixBirdsQGGR.Completion.Stage4BufferedReturn

/-! Route R2 (`ROUTE-EXT-CROSSED-APPARATUS`), Module 2:
Buffered physical source, timing window, on/off response, clock echo, and
coherence restoration on `crossedModel = Gravity.delayed OriginalTOPlusCore.model`
via `Gravity.buffered_return`; dual-semantics compatibility in both `B crossedRow`
and `Earned.audited`; restricted-domain compatibility of `fixed crossedModel`;
and coexistence on `crossedRow = (+, seqAGBG, +, +, -, gpt)` with the adversarial
48-level buffered `.shadowG` model `Stage4.headlineWitness crossedRow`. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Packages SixBirdsQGGR.Process SixBirdsQGGR.Mediation
open SixBirdsQGGR.Verdict SixBirdsQGGR.Verdict.ConcreteSemantics
open SixBirdsQGGR.Completion

/-- Public unit-source certificate for `OriginalTOPlusCore.model.force`. -/
theorem crossedModel_unitSource : Gravity.UnitSource OriginalTOPlusCore.model.force :=
  ⟨PositivePackage.Physics.actual_newton, rfl, rfl, rfl⟩

/-- Compatibility of `OriginalTOPlusCore.model` on the fully determined negative-hybrid
row `crossedRow = (+, seqAGBG, +, +, -, gpt)`, proved directly from public spectral
declarations (without referencing any private helper). -/
theorem base_in_B_crossedRow : OriginalTOPlusCore.model ∈ B crossedRow := by
  obtain ⟨hadm, ⟨hstr, hnewt, hgen, htemp, _⟩, hf, hgie, hord, _⟩ :=
    OriginalTOPlusCore.actual_compatible
  refine ⟨hadm, ⟨hstr, hnewt, hgen, htemp, ?_⟩, hf, hgie, hord, ?_⟩
  · intro _
    exact ⟨OriginalNullWitness.actual_spectral_law, PositivePackage.Physics.actual_hybrid_coupling⟩
  · change predictedPSD OriginalNullWitness.spectral HybridSpectralTest.testedFrequency +
        HybridSpectralTest.relativeMargin * HybridSpectralTest.psdThreshold ≤
      HybridSpectralTest.psdThreshold
    rw [OriginalNullWitness.spectral_signal_zero]
    norm_num [HybridSpectralTest.relativeMargin, HybridSpectralTest.psdThreshold]
    nlinarith [sq_nonneg HybridSpectralTest.strainSensitivity]

/-- Full buffered source return on `crossedModel` at `crossedRow`. -/
theorem crossedModel_buffered_return :
    Gravity.Buffered crossedModel ∧
    crossedModel ∈ B crossedRow ∧
    (∀ ell : Label, certificate crossedRow ell crossedModel ↔
      certificate crossedRow ell OriginalTOPlusCore.model) ∧
    forceSignal crossedModel = 1 ∧
    entanglementSignal crossedModel = 1/2 ∧
    (∀ z : Fin 2,
      bellMass crossedModel crossedModel.point z = 1/2 ∧
      bellScore crossedModel crossedModel.point z = if z = 0 then -2 * Real.sqrt 2 else 0) := by
  obtain ⟨hbuf, hB, hcert, hF, hE, hBell⟩ :=
    Gravity.buffered_return crossedRow OriginalTOPlusCore.model base_in_B_crossedRow
      crossedModel_unitSource OriginalTOPlusCore.actual_zych_law
      OriginalTOPlusCore.actual_shared_temporal
  refine ⟨hbuf, hB, hcert, hF.trans OriginalTOPlusCore.force_signal,
    hE.trans OriginalTOPlusCore.entanglement_signal, fun z => ?_⟩
  exact ⟨(hBell z).1.trans (OriginalTOPlusCore.actual_bell_mass z),
    (hBell z).2.trans (OriginalTOPlusCore.actual_bell_score z)⟩

theorem crossedModel_buffered : Gravity.Buffered crossedModel :=
  crossedModel_buffered_return.1

theorem crossedModel_in_B : crossedModel ∈ B crossedRow :=
  crossedModel_buffered_return.2.1

theorem crossedModel_audited : Earned.audited.Compatible crossedRow crossedModel := by
  refine (Earned.passes crossedRow crossedModel).mpr ⟨crossedModel_in_B, ?_, ?_⟩
  · exact Classification.productInput_separable
  · intro hd
    cases hd

theorem crossedModel_join : JoinPredicate crossedModel :=
  (crossedModel_buffered_return.2.2.1 .join).mpr OriginalTOPlusCore.JoinReturn.actual_JoinPredicate

/-- The coherent-only restriction `fixed crossedModel` remains compatible with
both `B crossedRow` and `Earned.audited` at the observed point, even though it
fails `CanDephase` and every non-foreclosure certificate. -/
theorem fixed_crossedModel_compatible :
    Assay.Capability.fixed crossedModel ∈ B crossedRow ∧
    Earned.audited.Compatible crossedRow (Assay.Capability.fixed crossedModel) := by
  obtain ⟨hadm, hsrc, hobs⟩ := crossedModel_in_B
  have hB : Assay.Capability.fixed crossedModel ∈ B crossedRow :=
    ⟨Assay.Capability.fixed_admitted crossedRow crossedModel hadm, hsrc, hobs⟩
  have hAud : Earned.audited.Compatible crossedRow (Assay.Capability.fixed crossedModel) := by
    refine (Earned.passes crossedRow (Assay.Capability.fixed crossedModel)).mpr ⟨hB, ?_, ?_⟩
    · exact Classification.productInput_separable
    · intro hd
      cases hd
  exact ⟨hB, hAud⟩

theorem crossedRow_headline : Stage4.Headline crossedRow :=
  ⟨rfl, rfl, rfl⟩

theorem crossedRow_not_foreclosure : ¬ ForeclosurePredicate crossedRow := by
  intro hf
  have hd := (Instances.foreclosure_iff_direct crossedRow).mp hf
  cases hd

/-- Adversarial coexistence on `crossedRow = (+, seqAGBG, +, +, -, gpt)`:
both the single buffered crossed JOIN apparatus `crossedModel` and the
adversarial 48-level buffered `.shadowG` model `Stage4.headlineWitness crossedRow`
are simultaneously compatible in `B crossedRow` and `Earned.audited`, witnessing
both `Label.join ∈ V crossedRow` and `Label.shadowG ∈ V crossedRow`. -/
theorem crossedRow_coexistence :
    Gravity.Buffered (Stage4.headlineWitness crossedRow) ∧
    Stage4.headlineWitness crossedRow ∈ B crossedRow ∧
    Earned.audited.Compatible crossedRow (Stage4.headlineWitness crossedRow) ∧
    ShadowGPredicate (Stage4.headlineWitness crossedRow) ∧
    Label.join ∈ V crossedRow ∧
    Label.shadowG ∈ V crossedRow ∧
    ¬ ForeclosurePredicate crossedRow := by
  have hbuf := Stage4.headlineWitness_buffered crossedRow
  have hB := Stage4.headlineWitness_in_B crossedRow crossedRow_headline
  have hAud := Stage4.headlineWitness_audited crossedRow crossedRow_headline
  have hSG := Stage4.headlineWitness_shadowG crossedRow
  exact ⟨hbuf, hB, hAud, hSG,
    ⟨crossedModel, crossedModel_in_B, crossedModel_join⟩,
    ⟨Stage4.headlineWitness crossedRow, hB, hSG⟩,
    crossedRow_not_foreclosure⟩

end SixBirdsQGGR.Completion.Ext
