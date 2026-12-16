import SixBirdsQGGR.Completion.ExtInterventionAdequacy

/-! Route R3 (`ROUTE-EXT-INTERVENTION-ADEQUACY`), Module 4 (registered return):
Explicitly consumes `SixBirdsQGGR.Integration.Stage4Argument.assay_return`,
`SixBirdsQGGR.Completion.Ext.intervention_adequacy`,
`SixBirdsQGGR.Completion.Ext.crossed_apparatus_return`, and
`SixBirdsQGGR.Completion.Ext.robust_parent_return` to establish the tightly
bounded pair-specific resolution on `preregisteredPair = {crossedModel, fixedCrossedModel}`
at the fully determined non-direct row `crossedRow = (+, seqAGBG, +, +, -, gpt)`,
the opposite unclassified-model residual on `fixedCrossedModel`, the third-model
and non-circularity fences, and the baseline-1/2 to exact/(1-α) information-theoretic upgrade. -/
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

/-- Preregistered two-model comparison family `{crossedModel, fixedCrossedModel}`
sharing the exact baseline Stage-4 measurement law. -/
def preregisteredPair : Set Model := { m | m = crossedModel ∨ m = fixedCrossedModel }

/-- Exact row recovery from `Assay.metadata` and `Assay.signs` on the fully determined
non-direct row `crossedRow = (+, seqAGBG, +, +, -, gpt)`. -/
theorem crossedRow_exact_recovery (q : Row)
    (hcomp : q.comparator = crossedRow.comparator)
    (hmech : q.mechanism = crossedRow.mechanism)
    (hrec : Assay.Recovered crossedRow q) : q = crossedRow := by
  cases q with
  | mk med mech gie ord hyb comp =>
    have hmed : med = .pos := hrec.1 (by decide)
    have hgie : gie = .pos := hrec.2.1 (by decide)
    have hord : ord = .pos := hrec.2.2.1 (by decide)
    have hhyb : hyb = .neg := hrec.2.2.2 (by decide)
    dsimp only [crossedRow] at hcomp hmech
    subst hmed hgie hord hhyb hcomp hmech
    rfl

/-- Complete R3 downstream return proposition (0 universe parameters). -/
def InterventionReturn : Prop :=
  -- 1. Registered Stage-4 assay acquisition & identical baseline law on `{crossedModel, fixedCrossedModel}`
  (Assay.Eligible crossedRow crossedModel ∧
   Assay.Eligible crossedRow fixedCrossedModel ∧
   Assay.law crossedModel = Assay.law fixedCrossedModel ∧
   (Assay.protocol crossedRow crossedModel).raw = (Assay.protocol crossedRow fixedCrossedModel).raw ∧
   (∀ f : Measure Assay.Data → ℝ,
     1/2 ≤ max (1 - f (Assay.law crossedModel)) (f (Assay.law fixedCrossedModel))) ∧
   ENNReal.ofReal (19/20) ≤
     (Assay.protocol crossedRow crossedModel).law
       ((Assay.protocol crossedRow crossedModel).Acquired crossedRow Adequacy.uniformResolution)) ∧
  -- 2. Instantiation of `Stage4Argument.assay_return` on every acquired outcome,
  --    pair-specific JOIN resolution via calibrated diagonal-preparation + crossed intervention,
  --    opposite unclassified-model residual on `fixedCrossedModel`, and third-model fence
  (∀ ω ∈ (Assay.protocol crossedRow crossedModel).Acquired crossedRow Adequacy.uniformResolution,
    let rawω := (Assay.protocol crossedRow crossedModel).raw ω
    let extω := fullInterventionRecord rawω (1/8)
    -- (a) Stage-4 assay return for both models with exact recovery of `crossedRow`
    MaintainedAudit rawω crossedRow crossedModel ∧
    MaintainedAudit rawω crossedRow fixedCrossedModel ∧
    Records.classify rawω = .valid crossedRow ∧
    crossedModel ∈ B crossedRow ∧
    fixedCrossedModel ∈ B crossedRow ∧
    Earned.audited.Compatible crossedRow crossedModel ∧
    Earned.audited.Compatible crossedRow fixedCrossedModel ∧
    Records.Encloses rawω fixedCrossedModel ∧
    -- (b) Forgetful projection & pair-specific resolution on `preregisteredPair`
    extω.forget = rawω ∧
    (∀ m ∈ preregisteredPair, m ∈ Bplus crossedRow extω ↔ m = crossedModel) ∧
    FamilySupportsLabel crossedRow (Bplus crossedRow extω ∩ preregisteredPair) .join ∧
    (∀ m ∈ Bplus crossedRow extω, ¬ ShadowQPredicate m ∧ ¬ ShadowGPredicate m) ∧
    -- (c) Tightly bounded full apparatus properties from R2 & R1
    Gravity.Buffered crossedModel ∧
    JoinPredicate crossedModel ∧
    ¬ ShadowQPredicate crossedModel ∧
    ¬ ShadowGPredicate crossedModel ∧
    ¬ ForeclosurePredicate crossedRow ∧
    -- (d) Opposite unclassified-model residual on non-direct `crossedRow`
    ((∀ ell : Label, ¬ certificate crossedRow ell fixedCrossedModel) ∧
     FamilyUnclassified crossedRow {fixedCrossedModel} ∧
     ¬ semantics.Covered crossedRow) ∧
    -- (e) Honest fence: third compatible model survives extended diagonal challenge
    (thirdModel ∈ Bplus crossedRow (diagonalChallengeRecord rawω (1/8)) ∧
     thirdModel ≠ crossedModel ∧ thirdModel ≠ fixedCrossedModel)) ∧
  -- 3. Quantitative information-theoretic upgrade: baseline minimax 1/2 -> exact 0 / calibrated <= α
  ((augmentedLawFull 0 diagRegionᶜ = 0 ∧
    augmentedLawFixed 0 diagRegion = 0 ∧
    max ((augmentedLawFull 0).real diagRegionᶜ) ((augmentedLawFixed 0).real diagRegion) = 0) ∧
   (∀ α : ℝ, 0 ≤ α → α ≤ 1 →
     augmentedLawFull α diagRegionᶜ ≤ ENNReal.ofReal α ∧
     augmentedLawFixed α diagRegion ≤ ENNReal.ofReal α ∧
     max ((augmentedLawFull α).real diagRegionᶜ) ((augmentedLawFixed α).real diagRegion) ≤ α) ∧
   max ((augmentedLawFull (1/20)).real diagRegionᶜ)
     ((augmentedLawFixed (1/20)).real diagRegion) ≤ (1/20 : ℝ)) ∧
  -- 4. Exact non-circularity & semantic-distinction fences
  ((∀ r S, FamilyEmpty S → ¬ FamilyUnclassified r S) ∧
   (∀ r S ell, FamilyEmpty S → ¬ FamilySupportsLabel r S ell) ∧
   (∀ r S ell, FamilyUnclassified r S → ¬ FamilySupportsLabel r S ell) ∧
   (ControlReadingCompatible silentOldStateReading crossedModel ∧
    ControlReadingCompatible silentOldStateReading fixedCrossedModel) ∧
   (∀ m : Model, ControlReadingCompatible failedAttemptReading m) ∧
   (∀ (d : Records.RawRecord) (dom : Records.RecordDomain) (m : Model),
     Records.classify { d with domain := dom } = Records.classify d ∧
     (Records.Encloses { d with domain := dom } m ↔ Records.Encloses d m)) ∧
   (∀ base : Records.RawRecord, FamilyEmpty (Bplus crossedRow (emptyFamilyRecord base))) ∧
   (∀ r d c, Bplus r (d.addReading c) ⊆ Bplus r d))

/-- Registered R3 return theorem (0 universe parameters), explicitly consuming
`SixBirdsQGGR.Integration.Stage4Argument.assay_return`,
`SixBirdsQGGR.Completion.Ext.intervention_adequacy`,
`SixBirdsQGGR.Completion.Ext.crossed_apparatus_return`, and
`SixBirdsQGGR.Completion.Ext.robust_parent_return`. -/
theorem intervention_return : InterventionReturn := by
  have hAdeq : InterventionAdequacy := intervention_adequacy
  have hR2 : CrossedApparatusReturn := crossed_apparatus_return
  have hR1 : RobustParentReturn := robust_parent_return
  rcases hR2 with ⟨hBuf, hJoin, _, _, hNoSQ, hNoSG, _, _, ⟨_, _, hNotFor, _⟩,
    ⟨_, _, _, _, _, hFixNoJoin, hFixNoSQ, hFixNoSG⟩⟩
  have hElig : Assay.Eligible crossedRow crossedModel := hAdeq.2.2.2.1.1.2.2.2.2.1
  have hEligFix : Assay.Eligible crossedRow fixedCrossedModel := hAdeq.2.2.2.1.1.2.2.2.2.2.1
  have hSep : Assay.Separated crossedRow crossedModel := hAdeq.2.2.2.1.1.2.2.2.2.2.2.1
  obtain ⟨hProt, hAssay, hBound⟩ := Assay.joint_acquisition.1 crossedRow crossedModel hElig
  obtain ⟨hProtFix, hAssayFix, _⟩ := Assay.joint_acquisition.1 crossedRow fixedCrossedModel hEligFix
  refine ⟨⟨hElig, hEligFix, hAdeq.2.2.2.1.1.1, hAdeq.2.2.2.1.1.2.1,
      hAdeq.2.2.2.1.1.2.2.2.2.2.2.2.1, hBound⟩, ?_, ?_, ?_⟩
  · intro ω hω
    -- Explicit consumption of the frozen consumer `Stage4Argument.assay_return` on BOTH models
    obtain ⟨hMaint, q, hDec, hB, _⟩ :=
      SixBirdsQGGR.Integration.Stage4Argument.assay_return
        (Assay.protocol crossedRow crossedModel) crossedRow Adequacy.uniformResolution
        hAssay hProt ω hω
    have hωFix : ω ∈ (Assay.protocol crossedRow fixedCrossedModel).Acquired crossedRow Adequacy.uniformResolution := hω
    obtain ⟨hMaintFix, qFix, hDecFix, hBFix, _⟩ :=
      SixBirdsQGGR.Integration.Stage4Argument.assay_return
        (Assay.protocol crossedRow fixedCrossedModel) crossedRow Adequacy.uniformResolution
        hAssayFix hProtFix ω hωFix
    have hqEq : qFix = q :=
      Records.valid_row_unique _ qFix q hDecFix hDec
    rw [hqEq] at hBFix
    obtain ⟨hComp, hMech⟩ := Assay.metadata crossedRow crossedModel hElig ω q hDec
    obtain ⟨_, hTests, hEnc⟩ := hω
    have hRec := Assay.signs crossedRow crossedModel hSep _ hTests hEnc q hDec
    have hqRow : q = crossedRow := crossedRow_exact_recovery q hComp hMech hRec
    subst hqRow
    have hAud : Earned.audited.Compatible crossedRow crossedModel :=
      (Earned.passes crossedRow crossedModel).mpr ⟨hB, hElig.inspection⟩
    have hAudFix : Earned.audited.Compatible crossedRow fixedCrossedModel :=
      (Earned.passes crossedRow fixedCrossedModel).mpr ⟨hBFix, hEligFix.inspection⟩
    have hEncFix : Records.Encloses ((Assay.protocol crossedRow crossedModel).raw ω) fixedCrossedModel := hEnc
    obtain ⟨hInPlus, _, hNotFixPlus, hNoShad, hThirdPlus, hTne1, hTne2⟩ :=
      hAdeq.2.2.2.1.2.2.1 ((Assay.protocol crossedRow crossedModel).raw ω) hEnc
    have hPairIff : ∀ m ∈ preregisteredPair,
        m ∈ Bplus crossedRow (fullInterventionRecord ((Assay.protocol crossedRow crossedModel).raw ω) (1/8)) ↔
          m = crossedModel := by
      intro m hm
      constructor
      · intro hmPlus
        rcases hm with rfl | rfl
        · rfl
        · exact (hNotFixPlus hmPlus).elim
      · intro hmeq
        subst hmeq
        exact hInPlus
    have hSuppJoin : FamilySupportsLabel crossedRow
        (Bplus crossedRow (fullInterventionRecord ((Assay.protocol crossedRow crossedModel).raw ω) (1/8)) ∩
          preregisteredPair) .join := by
      refine ⟨⟨crossedModel, hInPlus, Or.inl rfl⟩, ?_⟩
      intro m ⟨hmPlus, hmPair⟩
      have hmeq : m = crossedModel := (hPairIff m hmPair).mp hmPlus
      subst hmeq
      exact hJoin
    -- Residual unclassified model via R1 `robust_parent_return`
    have hFixRes := hR1.2.2.2.2.2.2.2.2.2.2.1 crossedRow fixedCrossedModel hBFix
      hFixNoJoin hFixNoSQ hFixNoSG hNotFor
    exact ⟨hMaint, hMaintFix, hDec, hB, hBFix, hAud, hAudFix, hEncFix,
      rfl, hPairIff, hSuppJoin, hNoShad,
      hBuf, hJoin, hNoSQ, hNoSG, hNotFor,
      ⟨hFixRes.1, hAdeq.2.2.2.2.2.2.2.2.2.2.2, hFixRes.2.1⟩,
      hThirdPlus, hTne1, hTne2⟩
  · exact ⟨hAdeq.2.2.2.1.2.2.2.1, hAdeq.2.2.2.1.2.2.2.2,
      (hAdeq.2.2.2.1.2.2.2.2 (1/20) (by norm_num) (by norm_num)).2.2⟩
  · exact ⟨hAdeq.2.2.1.1, hAdeq.2.2.1.2.1, hAdeq.2.2.1.2.2,
      hAdeq.2.2.2.2.1, hAdeq.2.2.2.2.2.1, hAdeq.2.2.2.2.2.2.1,
      hAdeq.2.2.2.2.2.2.2.2.2.2.1, hAdeq.1.2.2⟩

end SixBirdsQGGR.Completion.Ext
