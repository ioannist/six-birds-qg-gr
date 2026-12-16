import SixBirdsQGGR.Completion.ExtCrossedFuture
import SixBirdsQGGR.Completion.ExtRobustReturn

/-! Route R2 (`ROUTE-EXT-CROSSED-APPARATUS`), Module 4 (downstream return):
Consumes `crossed_apparatus`, `Packages.siblings_iff_opposite_splits`, and R1's
`robust_parent_return` to establish on the single buffered crossed apparatus
`crossedModel = Gravity.delayed OriginalTOPlusCore.model` at
`crossedRow = (+, seqAGBG, +, +, -, gpt)`:
- `Gravity.Buffered crossedModel`, `JoinPredicate crossedModel`,
- `SiblingReadouts (quantum crossedModel) (geometry crossedModel)` via `siblings_iff_opposite_splits`,
- `StrictObservable` (`-1/16` vs `31/16`, gap `2`, separate cost ledgers `65537/131072` & `20481/32768`),
- exact AND quantitative finite-error R1 exclusions of both `ShadowQPredicate` and `ShadowGPredicate`,
- registered common-source (`force = 1, negativity = 1/2, bellMass = 1/2, bellScore = -2√2`)
  and added recombination (`1` vs `1/2`, explicit `contextCount = 0`) contrasts,
- dual-semantics compatibility (`B crossedRow`, `Earned.audited`), `¬ ForeclosurePredicate crossedRow`,
  and coexistence with the adversarial 48-level buffered `.shadowG` model on `crossedRow`, plus
- non-vacuous cross-leakage and restricted-domain falsifiers. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Packages SixBirdsQGGR.Process SixBirdsQGGR.Mediation
open SixBirdsQGGR.Verdict SixBirdsQGGR.Verdict.ConcreteSemantics
open SixBirdsQGGR.Operational SixBirdsQGGR.Operational.Experiments.Physical
open SixBirdsQGGR.Completion

/-- Exact real-part discrepancy on the crossed grid's sector-0 weight: `|1/3 - 2/3| = 1/3`. -/
theorem crossedModel_grid_weight_re_gap :
    absDiscrepancy
      ((geometry crossedModel (gridPoint false false)).2.1 0).re
      ((geometry crossedModel (gridPoint false true)).2.1 0).re = (1/3 : ℝ) := by
  rw [gridPoint_sectorWeight, gridPoint_sectorWeight]
  simp only [absDiscrepancy, ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_re]
  norm_num

/-- Exact real-part discrepancy on the crossed grid's `(0,0)` conditional-comb entry: `|1 - 0| = 1`. -/
theorem crossedModel_grid_target_re_gap :
    absDiscrepancy
      ((quantum crossedModel (gridPoint false false)).2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0)).re
      ((quantum crossedModel (gridPoint true false)).2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0)).re = 1 := by
  rw [absDiscrepancy, gridPoint_target_contrast.1, gridPoint_target_contrast.2]
  norm_num

/-- Complete R2 downstream return proposition on `crossedModel` and `crossedRow`. -/
def CrossedApparatusReturn : Prop :=
  -- 1. Core single-model scientific classification on `crossedModel`
  Gravity.Buffered crossedModel ∧
  JoinPredicate crossedModel ∧
  SiblingReadouts (quantum crossedModel) (geometry crossedModel) ∧
  StrictObservable (quantum crossedModel) (geometry crossedModel)
    (assayValue crossedModel crossedAssay) ∧
  ¬ ShadowQPredicate crossedModel ∧
  ¬ ShadowGPredicate crossedModel ∧
  -- 2. Quantitative R1 modulus-bounded shadow exclusions on `crossedModel`'s crossed grid
  ((∀ (dQ : QValue → QValue → ℝ) (ω : ℝ → ℝ) (ηQ ηG : ℝ),
      DiscrepancyLaw dQ → Monotone ω → 0 ≤ ηQ → 0 ≤ ηG →
      2 * ηG + ω (2 * ηQ) < (1/3 : ℝ) →
      ¬ ShadowQWithModulus crossedModel dQ
          (fun g1 g2 => absDiscrepancy (g1.2.1 0).re (g2.2.1 0).re) ω) ∧
   (∀ (dG : GValue crossedModel → GValue crossedModel → ℝ) (ω : ℝ → ℝ) (ηG ηQ : ℝ),
      DiscrepancyLaw dG → Monotone ω → 0 ≤ ηG → 0 ≤ ηQ →
      2 * ηQ + ω (2 * ηG) < 1 →
      ¬ ShadowGWithModulus crossedModel dG
          (fun q1 q2 => absDiscrepancy
            (q1.2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0)).re
            (q2.2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0)).re) ω)) ∧
  -- 3. Registered strict witness values, separate cost ledgers, common-source & recombination contrasts
  ((assayValue crossedModel crossedAssay coherentPoint = -(1/16 : ℝ) ∧
    assayValue crossedModel crossedAssay classicalPoint = 31/16 ∧
    assayValue crossedModel crossedAssay classicalPoint -
      assayValue crossedModel crossedAssay coherentPoint = 2 ∧
    assayCost crossedModel crossedAssay = 65537 ∧
    crossedModel.capacity = 131072 ∧
    (∀ s : Experiments.Schedule,
      Nominal.Join.Funded.candidate.cost s = 20481 ∧
      Nominal.Join.Funded.candidate.allowance s = 32768 ∧
      Nominal.Join.Funded.candidate.BudgetPaid)) ∧
   (forceSignal crossedModel = 1 ∧
    entanglementSignal crossedModel = 1/2 ∧
    (∀ z : Fin 2,
      bellMass crossedModel crossedModel.point z = 1/2 ∧
      bellScore crossedModel crossedModel.point z = if z = 0 then -2 * Real.sqrt 2 else 0)) ∧
   (addedRecombinationReadout coherentPoint = 1 ∧
    addedRecombinationReadout classicalPoint = 1/2 ∧
    addedRecombinationReadout coherentPoint - addedRecombinationReadout classicalPoint = 1/2 ∧
    crossedModel.contextCount = 0 ∧
    (∀ (T : InstrumentTrees.Protocol),
      InstrumentBranchObservability.NonRecombining T →
      ∀ m : InstrumentTrees.Leaves T,
        Experiments.coherentPublic.future T m =
          Experiments.classicalPublic.future T m))) ∧
  -- 4. Dual-semantics compatibility, non-direct foreclosure exclusion, and adversarial coexistence on `crossedRow`
  (crossedModel ∈ B crossedRow ∧
   Earned.audited.Compatible crossedRow crossedModel ∧
   ¬ ForeclosurePredicate crossedRow ∧
   Gravity.Buffered (Stage4.headlineWitness crossedRow) ∧
   Stage4.headlineWitness crossedRow ∈ B crossedRow ∧
   Earned.audited.Compatible crossedRow (Stage4.headlineWitness crossedRow) ∧
   ShadowGPredicate (Stage4.headlineWitness crossedRow) ∧
   Label.join ∈ V crossedRow ∧
   Label.shadowG ∈ V crossedRow) ∧
  -- 5. Non-vacuous intervention-sensitivity & restricted-domain falsifiers
  ((∀ m : Model,
      ((∃ (a : QuantumSeed m) (b b' : GeometrySeed m) (u u' : Unit),
          quantum m ((sourcePlan m).prepare a b u) ≠ quantum m ((sourcePlan m).prepare a b' u')) ∨
       (∃ (a a' : QuantumSeed m) (b : GeometrySeed m) (u u' : Unit),
          geometry m ((sourcePlan m).prepare a b u) ≠ geometry m ((sourcePlan m).prepare a' b u'))) →
      ¬ (sourcePlan m).Independent (quantum m) (geometry m) ∧ ¬ JoinPredicate m) ∧
   (¬ leakyGSourcePlan.Independent (quantum crossedModel) (geometry crossedModel) ∧
    ¬ ({ OriginalTOPlusCore.JoinReturn.strictData with sources := leakyGSourcePlan } :
        StrictData crossedModel).Certificate ∧
    ¬ leakyQSourcePlan.Independent (quantum crossedModel) (geometry crossedModel) ∧
    ¬ ({ OriginalTOPlusCore.JoinReturn.strictData with sources := leakyQSourcePlan } :
        StrictData crossedModel).Certificate) ∧
   (Assay.Capability.fixed crossedModel ∈ B crossedRow ∧
    Earned.audited.Compatible crossedRow (Assay.Capability.fixed crossedModel) ∧
    ¬ Assay.Capability.CanDephase (Assay.Capability.fixed crossedModel) ∧
    ¬ JoinPredicate (Assay.Capability.fixed crossedModel) ∧
    ¬ ShadowQPredicate (Assay.Capability.fixed crossedModel) ∧
    ¬ ShadowGPredicate (Assay.Capability.fixed crossedModel)))

/-- Registered R2 return theorem (0 universe parameters), explicitly consuming
`crossed_apparatus`, `Packages.siblings_iff_opposite_splits`, and R1 `robust_parent_return`. -/
theorem crossed_apparatus_return : CrossedApparatusReturn := by
  have hApp : CrossedApparatus := crossed_apparatus
  have hR1 : RobustParentReturn := robust_parent_return
  have hGrid := hApp.1.2.2.1
  have hSplits := opposite_splits_of_crossedGrid hGrid
  have hSib : SiblingReadouts (quantum crossedModel) (geometry crossedModel) :=
    (siblings_iff_opposite_splits (quantum crossedModel) (geometry crossedModel)).mpr hSplits
  have hNoSQ : ¬ ShadowQPredicate crossedModel := hR1.1 crossedModel hSplits.1
  have hNoSG : ¬ ShadowGPredicate crossedModel := hR1.2.1 crossedModel hSplits.2
  have hNoisySQ := hR1.2.2.2.2.1
  have hNoisySG := hR1.2.2.2.2.2.1
  refine ⟨hApp.2.2.2.1.1, hApp.2.2.2.1.2.2.2.2.2.2.1, hSib, hApp.2.1.2.2.1,
    hNoSQ, hNoSG, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro dQ ω ηQ ηG hdQ hω hηQ hηG hlt
      let dG : GValue crossedModel → GValue crossedModel → ℝ :=
        fun g1 g2 => absDiscrepancy (g1.2.1 0).re (g2.2.1 0).re
      have hdG : DiscrepancyLaw dG :=
        ⟨fun u => absDiscrepancy_law.1 _,
         fun u v => absDiscrepancy_law.2.1 _ _,
         fun u v => absDiscrepancy_law.2.2.1 _ _,
         fun u v w => absDiscrepancy_law.2.2.2 _ _ _⟩
      apply hNoisySQ crossedModel dQ dG ω hdQ hdG hω
      refine ⟨gridPoint false false, gridPoint false true,
        quantum crossedModel (gridPoint false false), quantum crossedModel (gridPoint false true),
        geometry crossedModel (gridPoint false false), geometry crossedModel (gridPoint false true),
        ηQ, ηG, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdQ.1]; exact hηQ
      · rw [hdQ.1]; exact hηQ
      · rw [hdG.1]; exact hηG
      · rw [hdG.1]; exact hηG
      · rw [hGrid.1, hdQ.1, zero_add]
        change 2 * ηG + ω (2 * ηQ) <
          absDiscrepancy ((geometry crossedModel (gridPoint false false)).2.1 0).re
            ((geometry crossedModel (gridPoint false true)).2.1 0).re
        rw [crossedModel_grid_weight_re_gap]
        exact hlt
    · intro dG ω ηG ηQ hdG hω hηG hηQ hlt
      let dQ : QValue → QValue → ℝ :=
        fun q1 q2 => absDiscrepancy
          (q1.2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0)).re
          (q2.2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0)).re
      have hdQ : DiscrepancyLaw dQ :=
        ⟨fun u => absDiscrepancy_law.1 _,
         fun u v => absDiscrepancy_law.2.1 _ _,
         fun u v => absDiscrepancy_law.2.2.1 _ _,
         fun u v w => absDiscrepancy_law.2.2.2 _ _ _⟩
      apply hNoisySG crossedModel dG dQ ω hdG hdQ hω
      refine ⟨gridPoint false false, gridPoint true false,
        geometry crossedModel (gridPoint false false), geometry crossedModel (gridPoint true false),
        quantum crossedModel (gridPoint false false), quantum crossedModel (gridPoint true false),
        ηG, ηQ, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdG.1]; exact hηG
      · rw [hdG.1]; exact hηG
      · rw [hdQ.1]; exact hηQ
      · rw [hdQ.1]; exact hηQ
      · rw [hGrid.2.2.1, hdG.1, zero_add]
        change 2 * ηQ + ω (2 * ηG) <
          absDiscrepancy
            ((quantum crossedModel (gridPoint false false)).2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0)).re
            ((quantum crossedModel (gridPoint true false)).2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0)).re
        rw [crossedModel_grid_target_re_gap]
        exact hlt
  · refine ⟨⟨hApp.2.1.2.1.1, hApp.2.1.2.1.2.1, hApp.2.1.2.1.2.2,
        hApp.2.1.2.2.2.1.1, hApp.2.1.2.2.2.1.2.1,
        fun s => ⟨(hApp.2.1.2.2.2.2 s).1, (hApp.2.1.2.2.2.2 s).2.2.1, (hApp.2.1.2.2.2.2 s).2.2.2⟩⟩,
      ⟨hApp.2.2.2.1.2.1, hApp.2.2.2.1.2.2.1, hApp.2.2.2.1.2.2.2.1⟩,
      ⟨hApp.2.2.1.2.2.2.2.1, hApp.2.2.1.2.2.2.2.2.1, hApp.2.2.1.2.2.2.2.2.2.1,
        hApp.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1, hApp.2.2.1.2.2.2.2.2.2.2.2.2.1⟩⟩
  · obtain ⟨hbufH, hBH, hAudH, hSGH, hVjoin, hVsg, hNotFor⟩ := crossedRow_coexistence
    exact ⟨hApp.2.2.2.1.2.2.2.2.1, hApp.2.2.2.1.2.2.2.2.2.1, hNotFor,
      hbufH, hBH, hAudH, hSGH, hVjoin, hVsg⟩
  · have hFixLab := hApp.2.2.2.2.2.2.2.2.2.2.1
    have hNoSQFix : ¬ ShadowQPredicate (Assay.Capability.fixed crossedModel) := by
      intro hsq
      have hc := (hFixLab crossedRow .shadowQ).mp hsq
      cases hc.1
    have hNoSGFix : ¬ ShadowGPredicate (Assay.Capability.fixed crossedModel) := by
      intro hsg
      have hc := (hFixLab crossedRow .shadowG).mp hsg
      cases hc.1
    exact ⟨hApp.2.2.2.2.1,
      ⟨hApp.2.2.2.2.2.1.2.1, hApp.2.2.2.2.2.1.2.2,
        hApp.2.2.2.2.2.2.1.2.1, hApp.2.2.2.2.2.2.1.2.2⟩,
      ⟨hApp.2.2.2.2.2.2.2.1, hApp.2.2.2.2.2.2.2.2.1, hApp.2.2.2.2.2.2.2.2.2.1,
        hApp.2.2.2.2.2.2.2.2.2.2.2, hNoSQFix, hNoSGFix⟩⟩

end SixBirdsQGGR.Completion.Ext
