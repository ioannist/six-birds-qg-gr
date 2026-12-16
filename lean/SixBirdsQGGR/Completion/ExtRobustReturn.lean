import SixBirdsQGGR.Completion.ExtShadowExclusion
import SixBirdsQGGR.Process.Parents
import SixBirdsQGGR.Verdict.SemanticParentControls
import SixBirdsQGGR.Verdict.NamedComparison
import SixBirdsQGGR.Verdict.WeakPhaseRecordReturn
import SixBirdsQGGR.Verdict.Instances
import SixBirdsQGGR.Verdict.OriginalCoverage

/-! Route R1 downstream return `RobustParentReturn`: applies exact and
finite-error modulus-bounded parent exclusions to `ConcreteSemantics` shadows,
continuations, physical split controls (`Process.Parents`, `NamedComparison`,
`SemanticParentControls`), weak-phase / foreclosure controls, and the
conditional unclassified-model residual theorem. -/
noncomputable section
set_option autoImplicit false

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Packages SixBirdsQGGR.Process SixBirdsQGGR.Mediation
open SixBirdsQGGR.Verdict SixBirdsQGGR.Verdict.ConcreteSemantics

/-- Helper: concrete `NamedComparison.model` Hilbert state from a nominal matrix. -/
def namedHilbertState (n : Parents.Nominal) : State NamedComparison.model :=
  NamedComparison.dataState (Parents.sourceData n)

theorem namedHilbertState_source (n : Parents.Nominal) :
    (Parents.sourceData n).point = n :=
  Subtype.ext (Parents.sourceData_matrix n).symm

theorem namedHilbert_equal_quantum :
    quantum NamedComparison.model (namedHilbertState Parents.weightThird) =
      quantum NamedComparison.model (namedHilbertState Parents.weightTwoThirds) := by
  rw [namedHilbertState, namedHilbertState, NamedComparison.data_quantum,
    NamedComparison.data_quantum, namedHilbertState_source, namedHilbertState_source,
    Parents.weight_split_equal_quantum]

theorem namedHilbert_different_geometry :
    geometry NamedComparison.model (namedHilbertState Parents.weightThird) ≠
      geometry NamedComparison.model (namedHilbertState Parents.weightTwoThirds) := by
  intro h
  rw [namedHilbertState, namedHilbertState, NamedComparison.data_geometry,
    NamedComparison.data_geometry, namedHilbertState_source, namedHilbertState_source] at h
  exact Parents.weight_split_different_geometry (congrArg (fun x => x.2.1) h)

/-- Exact quantitative gap on `Process.Parents` sector-0 weight: `|1/3 - 2/3| = 1/3`. -/
theorem parents_weight_gap :
    absDiscrepancy (Parents.qG Parents.weightThird 0).re
      (Parents.qG Parents.weightTwoThirds 0).re = (1/3 : ℝ) := by
  have h1 : Parents.qG Parents.weightThird 0 = ((1/3 : ℝ) : ℂ) := by
    simp [Parents.weightThird, Parents.qG_point, Parents.weightedData, Parents.diagonalMix_diag]
  have h2 : Parents.qG Parents.weightTwoThirds 0 = ((2/3 : ℝ) : ℂ) := by
    simp [Parents.weightTwoThirds, Parents.qG_point, Parents.weightedData, Parents.diagonalMix_diag]
  rw [absDiscrepancy, h1, h2]
  norm_num

/-- Exact quantitative gap on `FairClassicalMediator` off-diagonal coherence: `|0 - 1/4| = 1/4`. -/
theorem fair_mediator_coherence_gap :
    absDiscrepancy
      (SemanticParentControls.FairClassicalMediator.quantumParent
        SemanticParentControls.FairClassicalMediator.zeroInput (0, 0) (1, 0)).re
      (SemanticParentControls.FairClassicalMediator.quantumParent
        SemanticParentControls.FairClassicalMediator.plusInput (0, 0) (1, 0)).re = (1/4 : ℝ) := by
  rw [absDiscrepancy, SemanticParentControls.FairClassicalMediator.zero_offdiagonal,
    SemanticParentControls.FairClassicalMediator.plus_offdiagonal]
  norm_num

/-- Conditional unclassified-model residual theorem on any row `r` and compatible model `m`
failing all four label predicates. -/
theorem unclassified_model_residual (r : Row) (m : Model)
    (hm : m ∈ B r)
    (hJ : ¬ JoinPredicate m)
    (hSQ : ¬ ShadowQPredicate m)
    (hSG : ¬ ShadowGPredicate m)
    (hF : ¬ ForeclosurePredicate r) :
    (∀ ell : Label, ¬ certificate r ell m) ∧
    ¬ semantics.Covered r ∧
    (¬ semantics.NullCompatible r → semantics.report r = .undetermined .unclassifiedModel) := by
  have hfail : ∀ ell : Label, ¬ certificate r ell m := by
    intro ell
    cases ell
    · exact hJ
    · exact hSQ
    · exact hSG
    · exact hF
  have hnotcov : ¬ semantics.Covered r := by
    intro hcov
    obtain ⟨ell, hell⟩ := hcov m hm
    exact hfail ell hell
  refine ⟨hfail, hnotcov, ?_⟩
  intro hnotNull
  exact (semantics.report_eq_iff r (.undetermined .unclassifiedModel)).mpr
    ⟨⟨m, hm⟩, hnotNull, hnotcov⟩

/-- Complete R1 return proposition binding exact/noisy parent exclusions to
`ConcreteSemantics`, physical controls, weak-phase/foreclosure controls, and
the unclassified-model residual theorem. -/
def RobustParentReturn : Prop :=
  -- 1. Exact semantic shadow exclusions
  (∀ m : Model, SplitPair (quantum m) (geometry m) → ¬ ShadowQPredicate m) ∧
  (∀ m : Model, SplitPair (geometry m) (quantum m) → ¬ ShadowGPredicate m) ∧
  -- 2. Exact continuation exclusions through `DynamicsThroughQ` and `DynamicsThroughG`
  (∀ (m : Model) (u : List (Fin m.core.primitiveCount)) (v : List (Fin m.contextCount)),
    SplitPair (quantum m) (futurePair m u v) → ¬ DynamicsThroughQ m ∧ ¬ ShadowQPredicate m) ∧
  (∀ (m : Model) (u : List (Fin m.core.primitiveCount)) (v : List (Fin m.contextCount)),
    SplitPair (geometry m) (futurePair m u v) → ¬ DynamicsThroughG m ∧ ¬ ShadowGPredicate m) ∧
  -- 3. Finite-error modulus-bounded semantic shadow and continuation exclusions
  (∀ (m : Model) (dQ : QValue → QValue → ℝ) (dG : GValue m → GValue m → ℝ) (ω : ℝ → ℝ),
    DiscrepancyLaw dQ → DiscrepancyLaw dG → Monotone ω →
    (∃ (x y : State m) (qxHat qyHat : QValue) (gxHat gyHat : GValue m) (ηQ ηG : ℝ),
      dQ (quantum m x) qxHat ≤ ηQ ∧ dQ (quantum m y) qyHat ≤ ηQ ∧
      dG (geometry m x) gxHat ≤ ηG ∧ dG (geometry m y) gyHat ≤ ηG ∧
      2 * ηG + ω (dQ qxHat qyHat + 2 * ηQ) < dG gxHat gyHat) →
    ¬ ShadowQWithModulus m dQ dG ω) ∧
  (∀ (m : Model) (dG : GValue m → GValue m → ℝ) (dQ : QValue → QValue → ℝ) (ω : ℝ → ℝ),
    DiscrepancyLaw dG → DiscrepancyLaw dQ → Monotone ω →
    (∃ (x y : State m) (gxHat gyHat : GValue m) (qxHat qyHat : QValue) (ηG ηQ : ℝ),
      dG (geometry m x) gxHat ≤ ηG ∧ dG (geometry m y) gyHat ≤ ηG ∧
      dQ (quantum m x) qxHat ≤ ηQ ∧ dQ (quantum m y) qyHat ≤ ηQ ∧
      2 * ηQ + ω (dG gxHat gyHat + 2 * ηG) < dQ qxHat qyHat) →
    ¬ ShadowGWithModulus m dG dQ ω) ∧
  (∀ (m : Model) (u : List (Fin m.core.primitiveCount)) (v : List (Fin m.contextCount))
    (dQ : QValue → QValue → ℝ)
    (dOut : (QValue × GValue m) → (QValue × GValue m) → ℝ) (ω : ℝ → ℝ),
    DiscrepancyLaw dQ → DiscrepancyLaw dOut → Monotone ω →
    (∃ (x y : State m) (qxHat qyHat : QValue) (fxHat fyHat : QValue × GValue m) (ηQ ηOut : ℝ),
      dQ (quantum m x) qxHat ≤ ηQ ∧ dQ (quantum m y) qyHat ≤ ηQ ∧
      dOut (futurePair m u v x) fxHat ≤ ηOut ∧ dOut (futurePair m u v y) fyHat ≤ ηOut ∧
      2 * ηOut + ω (dQ qxHat qyHat + 2 * ηQ) < dOut fxHat fyHat) →
    ¬ DynamicsThroughQWithModulus m u v dQ dOut ω) ∧
  (∀ (m : Model) (u : List (Fin m.core.primitiveCount)) (v : List (Fin m.contextCount))
    (dG : GValue m → GValue m → ℝ)
    (dOut : (QValue × GValue m) → (QValue × GValue m) → ℝ) (ω : ℝ → ℝ),
    DiscrepancyLaw dG → DiscrepancyLaw dOut → Monotone ω →
    (∃ (x y : State m) (gxHat gyHat : GValue m) (fxHat fyHat : QValue × GValue m) (ηG ηOut : ℝ),
      dG (geometry m x) gxHat ≤ ηG ∧ dG (geometry m y) gyHat ≤ ηG ∧
      dOut (futurePair m u v x) fxHat ≤ ηOut ∧ dOut (futurePair m u v y) fyHat ≤ ηOut ∧
      2 * ηOut + ω (dG gxHat gyHat + 2 * ηG) < dOut fxHat fyHat) →
    ¬ DynamicsThroughGWithModulus m u v dG dOut ω) ∧
  -- 4. Concrete physical split controls (`Process.Parents`, `NamedComparison`, `SemanticParentControls`)
  (SiblingReadouts Parents.qQ Parents.qG ∧
   (∀ (dQ : (Qubit → CMatrix Wire Wire) → (Qubit → CMatrix Wire Wire) → ℝ)
      (ω : ℝ → ℝ) (ηA ηB : ℝ),
      DiscrepancyLaw dQ → Monotone ω → 0 ≤ ηA → 0 ≤ ηB →
      2 * ηB + ω (2 * ηA) < (1/3 : ℝ) →
      ¬ FactorsWithModulus Parents.qQ (fun W => (Parents.qG W 0).re) dQ absDiscrepancy ω) ∧
   (Function.Injective (Subtype.val : Parents.Nominal → CMatrix Wire Wire) ∧
    (∀ n : Parents.Nominal, ProjectorValid n.val) ∧
    ¬ FactorsOnImage Parents.qQ Parents.qG) ∧
   (SplitPair (quantum NamedComparison.model) (geometry NamedComparison.model) ∧
    ¬ ShadowQPredicate NamedComparison.model ∧
    (∀ r : Row, ¬ certificate r .shadowQ NamedComparison.model)) ∧
   ((∀ ρ : Density SemanticParentControls.FairClassicalMediator.AB,
      NativeClassicalWire.CQ (SemanticParentControls.FairClassicalMediator.jointState ρ).matrix ∧
      Matrix.trace (SemanticParentControls.FairClassicalMediator.jointState ρ).matrix = 1) ∧
    ¬ FactorsOnImage SemanticParentControls.FairClassicalMediator.geometryParent
      SemanticParentControls.FairClassicalMediator.quantumParent) ∧
   (∀ (dG : (SemanticParentControls.FairClassicalMediator.Bit → ℝ) →
            (SemanticParentControls.FairClassicalMediator.Bit → ℝ) → ℝ)
      (ω : ℝ → ℝ) (ηA ηB : ℝ),
      DiscrepancyLaw dG → Monotone ω → 0 ≤ ηA → 0 ≤ ηB →
      2 * ηB + ω (2 * ηA) < (1/4 : ℝ) →
      ¬ FactorsWithModulus SemanticParentControls.FairClassicalMediator.geometryParent
          (fun ρ => (SemanticParentControls.FairClassicalMediator.quantumParent ρ (0, 0) (1, 0)).re)
          dG absDiscrepancy ω)) ∧
  -- 5. Weak-phase record and foreclosure controls (`WeakPhaseRecordReturn`, `Instances.foreclosure_iff_direct`)
  ((∀ κ : Comparator,
      (∃ m, refinementFamily.Within m ∧
        WeakPhaseRecordReturn.RecordLawful (OriginalNegativeMediationRecord.commonRecord κ)
          (OriginalNullWitness.row κ) m ∧
        GuardLaw (OriginalNullWitness.row κ) m ∧ 0 < m.force.coupling ∧
        certificate (OriginalNullWitness.row κ) .shadowQ m) ∧
      ¬ refinementFamily.NoLawfulRefinement
        (WeakPhaseRecordReturn.RecordLawful (OriginalNegativeMediationRecord.commonRecord κ)
          (OriginalNullWitness.row κ)) ∧
      (Records.classify (OriginalNegativeMediationRecord.commonRecord κ) =
        .valid (OriginalNullWitness.row κ) ∧
       semantics.report (OriginalNullWitness.row κ) = .undetermined .noContact) ∧
      ¬ ShadowGPredicate OriginalWeakPhase.model) ∧
   (∀ r : Row, ForeclosurePredicate r ↔ r.mechanism = .direct) ∧
   (∀ r : Row, r.mechanism ≠ .direct → ¬ ForeclosurePredicate r)) ∧
  -- 6. Conditional unclassified-model residual theorem and non-direct row instantiation
  ((∀ (r : Row) (m : Model),
      m ∈ B r →
      ¬ JoinPredicate m → ¬ ShadowQPredicate m → ¬ ShadowGPredicate m → ¬ ForeclosurePredicate r →
      (∀ ell : Label, ¬ certificate r ell m) ∧
      ¬ semantics.Covered r ∧
      (¬ semantics.NullCompatible r → semantics.report r = .undetermined .unclassifiedModel)) ∧
   (∀ r : Row, r.mechanism ≠ .direct → ¬ semantics.Covered r))

/-- Registered R1 return theorem (0 universe parameters), explicitly consuming
`robust_parent_exclusion` and `Packages.not_factorsOnImage_iff_split`. -/
theorem robust_parent_return : RobustParentReturn := by
  have hTarget : RobustParentExclusion := robust_parent_exclusion
  have hNoisy := hTarget.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hs hSQ
    exact (not_factorsOnImage_iff_split (quantum m) (geometry m)).mpr hs hSQ.1
  · intro m hs hSG
    exact (not_factorsOnImage_iff_split (geometry m) (quantum m)).mpr hs hSG.1
  · intro m u v hs
    exact not_dynamicsThroughQ_of_split m u v hs
  · intro m u v hs
    exact not_dynamicsThroughG_of_split m u v hs
  · intro m dQ dG ω hdQ hdG hω hWit hMod
    exact hNoisy (State m) QValue (GValue m) (quantum m) (geometry m) dQ dG ω hdQ hdG hω hWit hMod.2
  · intro m dG dQ ω hdG hdQ hω hWit hMod
    exact hNoisy (State m) (GValue m) QValue (geometry m) (quantum m) dG dQ ω hdG hdQ hω hWit hMod.2
  · intro m u v dQ dOut ω hdQ hdOut hω hWit hMod
    exact hNoisy (State m) QValue (QValue × GValue m) (quantum m) (futurePair m u v) dQ dOut ω
      hdQ hdOut hω hWit hMod.2
  · intro m u v dG dOut ω hdG hdOut hω hWit hMod
    exact hNoisy (State m) (GValue m) (QValue × GValue m) (geometry m) (futurePair m u v) dG dOut ω
      hdG hdOut hω hWit hMod.2
  · refine ⟨Parents.nominal_parent_siblings, ?_,
      SemanticParentControls.hilbert_representation_not_parent_descent, ?_,
      SemanticParentControls.FairClassicalMediator.classical_mediator_not_parent_descent, ?_⟩
    · intro dQ ω ηA ηB hdQ hω hηA hηB hlt
      apply hNoisy Parents.Nominal (Qubit → CMatrix Wire Wire) ℝ
        Parents.qQ (fun W => (Parents.qG W 0).re) dQ absDiscrepancy ω hdQ absDiscrepancy_law hω
      refine ⟨Parents.weightThird, Parents.weightTwoThirds,
        Parents.qQ Parents.weightThird, Parents.qQ Parents.weightTwoThirds,
        (Parents.qG Parents.weightThird 0).re, (Parents.qG Parents.weightTwoThirds 0).re,
        ηA, ηB, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdQ.1]; exact hηA
      · rw [hdQ.1]; exact hηA
      · rw [absDiscrepancy_law.1]; exact hηB
      · rw [absDiscrepancy_law.1]; exact hηB
      · rw [Parents.weight_split_equal_quantum, hdQ.1, zero_add, parents_weight_gap]
        exact hlt
    · have hSplit : SplitPair (quantum NamedComparison.model) (geometry NamedComparison.model) :=
        ⟨namedHilbertState Parents.weightThird, namedHilbertState Parents.weightTwoThirds,
          namedHilbert_equal_quantum, namedHilbert_different_geometry⟩
      have hNoSQ : ¬ ShadowQPredicate NamedComparison.model :=
        fun h => (not_factorsOnImage_iff_split _ _).mpr hSplit h.1
      exact ⟨hSplit, hNoSQ, fun _ h => hNoSQ h⟩
    · intro dG ω ηA ηB hdG hω hηA hηB hlt
      apply hNoisy (Density SemanticParentControls.FairClassicalMediator.AB)
        (SemanticParentControls.FairClassicalMediator.Bit → ℝ) ℝ
        SemanticParentControls.FairClassicalMediator.geometryParent
        (fun ρ => (SemanticParentControls.FairClassicalMediator.quantumParent ρ (0, 0) (1, 0)).re)
        dG absDiscrepancy ω hdG absDiscrepancy_law hω
      refine ⟨SemanticParentControls.FairClassicalMediator.zeroInput,
        SemanticParentControls.FairClassicalMediator.plusInput,
        SemanticParentControls.FairClassicalMediator.geometryParent
          SemanticParentControls.FairClassicalMediator.zeroInput,
        SemanticParentControls.FairClassicalMediator.geometryParent
          SemanticParentControls.FairClassicalMediator.plusInput,
        (SemanticParentControls.FairClassicalMediator.quantumParent
          SemanticParentControls.FairClassicalMediator.zeroInput (0, 0) (1, 0)).re,
        (SemanticParentControls.FairClassicalMediator.quantumParent
          SemanticParentControls.FairClassicalMediator.plusInput (0, 0) (1, 0)).re,
        ηA, ηB, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdG.1]; exact hηA
      · rw [hdG.1]; exact hηA
      · rw [absDiscrepancy_law.1]; exact hηB
      · rw [absDiscrepancy_law.1]; exact hηB
      · rw [SemanticParentControls.FairClassicalMediator.original_same_geometry,
          hdG.1, zero_add, fair_mediator_coherence_gap]
        exact hlt
  · refine ⟨?_, Instances.foreclosure_iff_direct, ?_⟩
    · intro κ
      have hamb := WeakPhaseRecordReturn.common_record_exact_ambiguity κ
      exact ⟨WeakPhaseRecordReturn.weak_record_support κ,
        WeakPhaseRecordReturn.common_record_foreclosure_refuted κ,
        ⟨hamb.1, hamb.2.2.2.2⟩,
        WeakPhaseRecordReturn.actual_not_shadowG⟩
    · intro r hne hf
      exact hne ((Instances.foreclosure_iff_direct r).mp hf)
  · refine ⟨unclassified_model_residual, ?_⟩
    intro r hne hcov
    exact hne ((Instances.covered_iff_direct r).mp hcov)

end SixBirdsQGGR.Completion.Ext
