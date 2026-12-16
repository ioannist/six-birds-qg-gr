import SixBirdsQGGR.Completion.ExtCrossedSource
import SixBirdsQGGR.Process.RecombinationReadout
import SixBirdsQGGR.Operational.ExperimentFuture

/-! Route R2 (`ROUTE-EXT-CROSSED-APPARATUS`), Module 3:
Strict witness pair (`-1/16` vs `31/16`, gap `2`, separate adopted-query and
compiled local-protocol cost ledgers), exact matrix bridge to `WitnessModel`
and `Operational.Experiments.PublicState`, explicit added recombination future
readout (`1` vs `1/2`, with explicit `contextCount = 0` honesty clause and
non-recombining / nominal non-closure controls), and the registered R2 target
`CrossedApparatus` / `crossed_apparatus`. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Packages SixBirdsQGGR.Process SixBirdsQGGR.Mediation
open SixBirdsQGGR.Verdict SixBirdsQGGR.Verdict.ConcreteSemantics
open SixBirdsQGGR.Operational SixBirdsQGGR.Operational.Experiments.Physical
open SixBirdsQGGR.Completion

/-- Coherent witness point on `crossedModel`. -/
def coherentPoint : State crossedModel := OriginalTOPlusCore.JoinReturn.coherent

/-- Dephased classical witness point on `crossedModel`. -/
def classicalPoint : State crossedModel := OriginalTOPlusCore.JoinReturn.classical

theorem delayed_allowed (m : Model) (p : FrozenCarrier.Preparation m.core) :
    allowed (Gravity.delayed m) p ↔ allowed m p := by
  unfold allowed allowedMediator Gravity.delayed
  cases m.core.background <;> rfl

/-- Polymorphic transport of a state and assay across `Gravity.delayed` on an abstract model `m`,
avoiding any reduction of concrete menu lists. -/
def delayedState (m : Model) (j : State m) : State (Gravity.delayed m) :=
  ⟨j.val, by
    obtain ⟨p, hp⟩ := j.property
    exact ⟨⟨p.val, (delayed_allowed m p.val).mpr p.property⟩, hp⟩⟩

theorem delayed_quantum (m : Model) (j : State m) :
    quantum (Gravity.delayed m) (delayedState m j) = quantum m j := rfl

theorem delayed_geometry (m : Model) (j : State m) :
    geometry (Gravity.delayed m) (delayedState m j) = geometry m j := by
  unfold geometry geometryObject Gravity.delayed delayedState
  cases m.core.background <;> rfl

def delayedAssay (m : Model) (a : Assay m) : Assay (Gravity.delayed m) := ⟨a.entries⟩

theorem delayedAssay_value (m : Model) (a : Assay m) (j : State m) :
    assayValue (Gravity.delayed m) (delayedAssay m a) (delayedState m j) =
      assayValue m a j := by
  unfold assayValue delayedAssay
  congr 1
  apply List.map_congr_left
  intro p _
  congr 1
  change queryValue (Gravity.delayed m) (m.menu.get p.1) (delayedState m j) =
    queryValue m (m.menu.get p.1) j
  cases m.menu.get p.1 <;> rfl

theorem delayedAssay_cost (m : Model) (a : Assay m) :
    assayCost (Gravity.delayed m) (delayedAssay m a) = assayCost m a := by
  unfold assayCost delayedAssay
  congr 1
  congr 1
  apply List.map_congr_left
  intro p _
  change queryCost (Gravity.delayed m) (m.menu.get p.1) = queryCost m (m.menu.get p.1)
  cases m.menu.get p.1 <;> rfl

theorem delayed_strictObservable (m : Model) (a : Assay m)
    (h : StrictObservable (quantum m) (geometry m) (assayValue m a)) :
    StrictObservable (quantum (Gravity.delayed m)) (geometry (Gravity.delayed m))
      (assayValue (Gravity.delayed m) (delayedAssay m a)) := by
  rcases (strict_iff_pair_split _ _ _).mp h with ⟨j, k, hp, hne⟩
  apply (strict_iff_pair_split _ _ _).mpr
  refine ⟨delayedState m j, delayedState m k, ?_, ?_⟩
  · unfold pair at hp ⊢
    rw [delayed_quantum, delayed_quantum, delayed_geometry, delayed_geometry]
    exact hp
  · rw [delayedAssay_value, delayedAssay_value]
    exact hne

/-- Adopted apparatus assay on `crossedModel`. -/
def crossedAssay : Assay crossedModel :=
  delayedAssay OriginalTOPlusCore.model OriginalTOPlusCore.assay

theorem crossedAssay_value (j : State crossedModel) :
    assayValue crossedModel crossedAssay j =
      assayValue OriginalTOPlusCore.model OriginalTOPlusCore.assay j :=
  delayedAssay_value OriginalTOPlusCore.model OriginalTOPlusCore.assay j

theorem crossedAssay_cost :
    assayCost crossedModel crossedAssay =
      assayCost OriginalTOPlusCore.model OriginalTOPlusCore.assay :=
  delayedAssay_cost OriginalTOPlusCore.model OriginalTOPlusCore.assay

/-- Exact matrix bridge: `coherentPoint.val.2 = WitnessModel.coherent`. -/
theorem coherentPoint_process : coherentPoint.val.2 = WitnessModel.coherent := by
  change (PositivePackage.Product.fromProduct
    (Classification.productInput, WitnessModel.referenceData.point)).val.2 = WitnessModel.coherent
  rw [PositivePackage.Product.fromProduct_process]
  exact WitnessModel.reference_matrix

/-- Exact matrix bridge: `classicalPoint.val.2 = WitnessModel.classical`. -/
theorem classicalPoint_process : classicalPoint.val.2 = WitnessModel.classical := by
  change (PositivePackage.Product.fromProduct
    (Classification.productInput, WitnessModel.dephasedData.point)).val.2 = WitnessModel.classical
  rw [PositivePackage.Product.fromProduct_process]
  exact WitnessModel.dephased_matrix

theorem coherentPoint_nominal_process :
    (Nominal.positiveRepresent (OriginalTOPlusCore.JoinReturn.nominalOf coherentPoint)).val =
      WitnessModel.coherent :=
  (OriginalTOPlusCore.JoinReturn.nominalOf_process coherentPoint).trans coherentPoint_process

theorem classicalPoint_nominal_process :
    (Nominal.positiveRepresent (OriginalTOPlusCore.JoinReturn.nominalOf classicalPoint)).val =
      WitnessModel.classical :=
  (OriginalTOPlusCore.JoinReturn.nominalOf_process classicalPoint).trans classicalPoint_process

/-- Explicitly added control-qubit Hadamard recombination readout on `State crossedModel`.
Because `crossedModel.contextCount = 0`, this continuation is an explicitly added
intervention interface rather than an existing nonempty `futureObject` context word. -/
def addedRecombinationReadout (j : State crossedModel) : ℝ :=
  (Process.bornFinal Process.identityChoi
    Process.identityChoi (Process.sectorEffect 0)
    (Recombination.update j.val.2)).re

theorem coherent_added_recombination : addedRecombinationReadout coherentPoint = 1 := by
  unfold addedRecombinationReadout
  rw [coherentPoint_process, Recombination.coherent_future_one]
  rfl

theorem classical_added_recombination : addedRecombinationReadout classicalPoint = 1/2 := by
  unfold addedRecombinationReadout
  rw [classicalPoint_process, Recombination.classical_future_half]
  norm_num

theorem added_recombination_matches_public :
    addedRecombinationReadout coherentPoint =
      Experiments.recombinationReadout Experiments.coherentPublic ∧
    addedRecombinationReadout classicalPoint =
      Experiments.recombinationReadout Experiments.classicalPublic := by
  rw [coherent_added_recombination, classical_added_recombination,
    Experiments.coherent_recombination, Experiments.classical_recombination]
  exact ⟨rfl, rfl⟩

theorem crossedModel_strict_values :
    assayValue crossedModel crossedAssay coherentPoint = -(1/16 : ℝ) ∧
    assayValue crossedModel crossedAssay classicalPoint = 31/16 ∧
    assayValue crossedModel crossedAssay classicalPoint -
      assayValue crossedModel crossedAssay coherentPoint = 2 := by
  have h1 : assayValue crossedModel crossedAssay coherentPoint = -(1/16 : ℝ) :=
    (crossedAssay_value coherentPoint).trans OriginalTOPlusCore.JoinReturn.actual_strict_values.1
  have h2 : assayValue crossedModel crossedAssay classicalPoint = 31/16 :=
    (crossedAssay_value classicalPoint).trans OriginalTOPlusCore.JoinReturn.actual_strict_values.2
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

theorem crossedModel_strict_observable :
    StrictObservable (quantum crossedModel) (geometry crossedModel)
      (assayValue crossedModel crossedAssay) :=
  delayed_strictObservable OriginalTOPlusCore.model OriginalTOPlusCore.assay
    OriginalTOPlusCore.actual_strict_observable

theorem crossedModel_cost_ledgers :
    (assayCost crossedModel crossedAssay = 65537 ∧
     crossedModel.capacity = 131072 ∧
     assayCost crossedModel crossedAssay ≤ crossedModel.capacity) ∧
    (∀ s : Experiments.Schedule,
      Nominal.Join.Funded.candidate.cost s = 20481 ∧
      Nominal.Join.Funded.candidate.paid s = 20481 ∧
      Nominal.Join.Funded.candidate.allowance s = 32768 ∧
      Nominal.Join.Funded.candidate.BudgetPaid) := by
  refine ⟨⟨?_, rfl, ?_⟩, OriginalTOPlusCore.JoinReturn.inherited_compiled_assay_payment⟩
  · rw [crossedAssay_cost]; exact OriginalTOPlusCore.actual_assay_cost
  · rw [crossedAssay_cost]; exact OriginalTOPlusCore.actual_budget

/-- Complete five-part R2 target proposition on the single buffered crossed
apparatus `crossedModel = Gravity.delayed OriginalTOPlusCore.model`. -/
def CrossedApparatus : Prop :=
  -- A. Generic crossed-rectangle law + calibrated 2x2 crossed seed grid on `crossedModel`
  ((∀ (J A B P Q Z : Type) (s : SourcePlan J A B P Q Z) (qA : J → A) (qB : J → B),
      s.Independent qA qB → SplitPair qA qB → SplitPair qB qA →
      ∃ (a0 a1 : P) (b0 b1 : Q) (z : Z),
        CrossedGrid qA qB
          (s.prepare a0 b0 z) (s.prepare a0 b1 z)
          (s.prepare a1 b0 z) (s.prepare a1 b1 z)) ∧
   (sourcePlan crossedModel).Independent (quantum crossedModel) (geometry crossedModel) ∧
   CrossedGrid (quantum crossedModel) (geometry crossedModel)
     (gridPoint false false) (gridPoint false true)
     (gridPoint true false) (gridPoint true true) ∧
   (geometry crossedModel (gridPoint false false)).2.1 0 = ((1/3 : ℝ) : ℂ) ∧
   (geometry crossedModel (gridPoint false true)).2.1 0 = ((2/3 : ℝ) : ℂ) ∧
   |((geometry crossedModel (gridPoint false false)).2.1 0).re -
     ((geometry crossedModel (gridPoint false true)).2.1 0).re| = (1/3 : ℝ) ∧
   (quantum crossedModel (gridPoint false false)).2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0) = 1 ∧
   (quantum crossedModel (gridPoint true false)).2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0) = 0) ∧
  -- B. Strict witness pair (`-1/16` vs `31/16`, gap `2`) + separate cost ledgers
  ((quantum crossedModel coherentPoint = quantum crossedModel classicalPoint ∧
    geometry crossedModel coherentPoint = geometry crossedModel classicalPoint ∧
    comparison crossedModel coherentPoint = comparison crossedModel classicalPoint ∧
    schedule crossedModel coherentPoint = schedule crossedModel classicalPoint) ∧
   (assayValue crossedModel crossedAssay coherentPoint = -(1/16 : ℝ) ∧
    assayValue crossedModel crossedAssay classicalPoint = 31/16 ∧
    assayValue crossedModel crossedAssay classicalPoint -
      assayValue crossedModel crossedAssay coherentPoint = 2) ∧
   StrictObservable (quantum crossedModel) (geometry crossedModel)
     (assayValue crossedModel crossedAssay) ∧
   (assayCost crossedModel crossedAssay = 65537 ∧
    crossedModel.capacity = 131072 ∧
    assayCost crossedModel crossedAssay ≤ crossedModel.capacity) ∧
   (∀ s : Experiments.Schedule,
      Nominal.Join.Funded.candidate.cost s = 20481 ∧
      Nominal.Join.Funded.candidate.paid s = 20481 ∧
      Nominal.Join.Funded.candidate.allowance s = 32768 ∧
      Nominal.Join.Funded.candidate.BudgetPaid)) ∧
  -- C. Exact matrix bridge + added recombination readout (`1` vs `1/2`) + `contextCount = 0` honesty
  (coherentPoint.val.2 = WitnessModel.coherent ∧
   classicalPoint.val.2 = WitnessModel.classical ∧
   (Nominal.positiveRepresent (OriginalTOPlusCore.JoinReturn.nominalOf coherentPoint)).val =
     WitnessModel.coherent ∧
   (Nominal.positiveRepresent (OriginalTOPlusCore.JoinReturn.nominalOf classicalPoint)).val =
     WitnessModel.classical ∧
   addedRecombinationReadout coherentPoint = 1 ∧
   addedRecombinationReadout classicalPoint = 1/2 ∧
   addedRecombinationReadout coherentPoint - addedRecombinationReadout classicalPoint = 1/2 ∧
   addedRecombinationReadout coherentPoint =
     Experiments.recombinationReadout Experiments.coherentPublic ∧
   addedRecombinationReadout classicalPoint =
     Experiments.recombinationReadout Experiments.classicalPublic ∧
   (∀ (T : InstrumentTrees.Protocol),
      InstrumentBranchObservability.NonRecombining T →
      ∀ m : InstrumentTrees.Leaves T,
        Experiments.coherentPublic.future T m =
          Experiments.classicalPublic.future T m) ∧
   (¬ ∃ (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit),
      Recombination.update WitnessModel.coherent = switch ψ ρ) ∧
   crossedModel.contextCount = 0 ∧
   (∀ v : List (Fin crossedModel.contextCount), v = [])) ∧
  -- D. Common buffered physical source, signals, dual compatibility & adversarial coexistence
  (Gravity.Buffered crossedModel ∧
   forceSignal crossedModel = 1 ∧
   entanglementSignal crossedModel = 1/2 ∧
   (∀ z : Fin 2,
     bellMass crossedModel crossedModel.point z = 1/2 ∧
     bellScore crossedModel crossedModel.point z = if z = 0 then -2 * Real.sqrt 2 else 0) ∧
   crossedModel ∈ B crossedRow ∧
   Earned.audited.Compatible crossedRow crossedModel ∧
   JoinPredicate crossedModel ∧
   Gravity.Buffered (Stage4.headlineWitness crossedRow) ∧
   Stage4.headlineWitness crossedRow ∈ B crossedRow ∧
   Earned.audited.Compatible crossedRow (Stage4.headlineWitness crossedRow) ∧
   ShadowGPredicate (Stage4.headlineWitness crossedRow)) ∧
  -- E. Non-vacuous intervention-sensitivity falsifiers (generic cross-leakage, concrete leaky plans, fixed restriction)
  ((∀ m : Model,
      ((∃ (a : QuantumSeed m) (b b' : GeometrySeed m) (u u' : Unit),
          quantum m ((sourcePlan m).prepare a b u) ≠ quantum m ((sourcePlan m).prepare a b' u')) ∨
       (∃ (a a' : QuantumSeed m) (b : GeometrySeed m) (u u' : Unit),
          geometry m ((sourcePlan m).prepare a b u) ≠ geometry m ((sourcePlan m).prepare a' b u'))) →
      ¬ (sourcePlan m).Independent (quantum m) (geometry m) ∧ ¬ JoinPredicate m) ∧
   (geometry crossedModel (leakyGSourcePlan.prepare seedQ0 seedG0 ()) ≠
      geometry crossedModel (leakyGSourcePlan.prepare seedQ1 seedG0 ()) ∧
    ¬ leakyGSourcePlan.Independent (quantum crossedModel) (geometry crossedModel) ∧
    ¬ ({ OriginalTOPlusCore.JoinReturn.strictData with sources := leakyGSourcePlan } :
        StrictData crossedModel).Certificate) ∧
   (quantum crossedModel (leakyQSourcePlan.prepare seedQ0 seedG0 ()) ≠
      quantum crossedModel (leakyQSourcePlan.prepare seedQ0 seedG1 ()) ∧
    ¬ leakyQSourcePlan.Independent (quantum crossedModel) (geometry crossedModel) ∧
    ¬ ({ OriginalTOPlusCore.JoinReturn.strictData with sources := leakyQSourcePlan } :
        StrictData crossedModel).Certificate) ∧
   (Assay.Capability.fixed crossedModel ∈ B crossedRow ∧
    Earned.audited.Compatible crossedRow (Assay.Capability.fixed crossedModel) ∧
    ¬ Assay.Capability.CanDephase (Assay.Capability.fixed crossedModel) ∧
    (∀ (q : Row) (ell : Label),
      certificate q ell (Assay.Capability.fixed crossedModel) ↔
        ell = .foreclosure ∧ q.mechanism = .direct) ∧
    ¬ JoinPredicate (Assay.Capability.fixed crossedModel)))

/-- Registered R2 target theorem (0 universe parameters). -/
theorem crossed_apparatus : CrossedApparatus := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun J A B P Q Z s qA qB => crossedGrid_of_independent_splits s qA qB,
      crossedModel_source_independence, crossedModel_grid, ?_, ?_,
      gridPoint_weight_gap, gridPoint_target_contrast.1, gridPoint_target_contrast.2⟩
    · simpa using gridPoint_sectorWeight false false 0
    · simpa using gridPoint_sectorWeight false true 0
  · refine ⟨⟨?_, ?_, ?_, ?_⟩,
      crossedModel_strict_values,
      crossedModel_strict_observable,
      crossedModel_cost_ledgers.1,
      crossedModel_cost_ledgers.2⟩
    · rw [crossedModel_quantum, crossedModel_quantum]
      exact OriginalTOPlusCore.JoinReturn.strict_same_parents.1
    · rw [crossedModel_geometry, crossedModel_geometry]
      exact OriginalTOPlusCore.JoinReturn.strict_same_parents.2
    · rw [crossedModel_comparison, crossedModel_comparison]
      exact OriginalTOPlusCore.JoinReturn.strict_same_comparison
    · unfold schedule
      rfl
  · refine ⟨coherentPoint_process, classicalPoint_process,
      coherentPoint_nominal_process, classicalPoint_nominal_process,
      coherent_added_recombination, classical_added_recombination, ?_,
      added_recombination_matches_public.1, added_recombination_matches_public.2,
      fun T hT m => Experiments.PublicState.nonrecombining_future
        Experiments.coherentPublic Experiments.classicalPublic
        Experiments.public_same_current T hT m,
      Recombination.nominal_family_not_closed,
      crossedModel_contextCount, crossedModel_context_nil⟩
    rw [coherent_added_recombination, classical_added_recombination]
    norm_num
  · obtain ⟨hbuf, hB, _, hF, hE, hBell⟩ := crossedModel_buffered_return
    obtain ⟨hbufH, hBH, hAudH, hSGH, _, _, _⟩ := crossedRow_coexistence
    exact ⟨hbuf, hF, hE, hBell, hB, crossedModel_audited, crossedModel_join,
      hbufH, hBH, hAudH, hSGH⟩
  · exact ⟨not_joinPredicate_of_cross_leakage,
      leakyGSourcePlan_breaks_independence,
      leakyQSourcePlan_breaks_independence,
      ⟨fixed_crossedModel_compatible.1, fixed_crossedModel_compatible.2,
        fixed_crossedModel_obstruction.1, fixed_crossedModel_obstruction.2.1,
        fixed_crossedModel_obstruction.2.2⟩⟩

end SixBirdsQGGR.Completion.Ext
