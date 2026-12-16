import SixBirdsQGGR.Completion.ExtFrameMaps
import SixBirdsQGGR.Process.RetainedEscapes
import SixBirdsQGGR.Completion.CheckedFieldControl

/-! Route R4 (`ROUTE-EXT-OPERATIONAL-FRAME-TRANSFER`), Module 3:
- Concrete Return B (Causal-Order Non-Transfer): honest separation between the
  Oreshkov chronological adapter (which preserves original words and future
  reports in `ExtFrameProcess`) and the two genuine causal-order non-transfer
  controls in `Process.RetainedEscapes`:
  1. Dropped-trust controller (`reference_calibration_failure`, `dropTrust_constructed_facts`,
     physical target readout `1` vs advertised `0` while passive/runtime output agrees);
  2. Dephased / drop-RS escape (`dropRS_constructed_facts`, `dropRS_exact_failures`,
     passive agreement on `qQ`, `qG`, `dephase` with future difference `1/2` and
     witness contrast `2`).
- Concrete Return C (Comparator Non-Transfer): applies `CheckedField.Control`
  and `CheckedField.qft_control` to prove the exact same-model counterexample
  `∃ m, classicality .qft m ∧ ¬ classicality .gpt m` preserving its entanglement
  margin (`1/100 + 1/1000 < 1/8 ≤ entanglementSignal m`) and actual field output,
  explicitly refuting the universal comparator implication. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Packages SixBirdsQGGR.Process SixBirdsQGGR.Mediation
open SixBirdsQGGR.Verdict SixBirdsQGGR.Verdict.ConcreteSemantics
open SixBirdsQGGR.Operational SixBirdsQGGR.Operational.Experiments
open SixBirdsQGGR.Process.CausalCompletion
open SixBirdsQGGR.Process.CausalCompletion.EscapeAssembly
open SixBirdsQGGR.Completion

/-- Concrete Return B1: dropped-trust controller calibration failure at an actual
reachable probability-one flip invocation (target readout `1` vs advertised `0`),
despite matching the runtime negative witness `-1/16` and all native word outputs. -/
theorem causal_order_dropped_trust_control :
    DescriptorDevice.callA (DescriptorDevice.prepare referenceSource true)
        DescriptorDevice.flipInstrument () =
      some (1, DescriptorDevice.afterA referenceSource true
        (DescriptorDevice.flipInstrument.operation ())) ∧
    (DescriptorDevice.afterA referenceSource true
      (DescriptorDevice.flipInstrument.operation ())).finalState.matrix ≠
        DescriptorDevice.advertisedFlipOutput ∧
    Matrix.trace (DescriptorDevice.targetZero *
      (DescriptorDevice.afterA referenceSource true
        (DescriptorDevice.flipInstrument.operation ())).finalState.matrix) = 1 ∧
    Matrix.trace (DescriptorDevice.targetZero * DescriptorDevice.advertisedFlipOutput) = 0 ∧
    runtimeStatistic = -(1/16 : ℝ) ∧
    (∀ (P Q : List Operational.TrustedLab.Symbol)
      (w : Operational.TrustedLab.Outcomes P) (v : Operational.TrustedLab.Outcomes Q)
      (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T),
      executeActualTree ProcessEscapes.dropFO P Q w v T l =
        Operational.Experiments.output (ProcessEscapes.model ProcessEscapes.dropFO P Q T) w v l) :=
  ⟨reference_calibration_failure.1,
   reference_calibration_failure.2,
   DescriptorDevice.actual_flip_target_readout referenceSource,
   DescriptorDevice.advertised_flip_target_readout,
   runtime_negative_witness,
   reference_runtime_all_words⟩

/-- Concrete Return B2: dephased / drop-RS escape control — passive agreement on
initial `Nominal.quantum`, `Nominal.geometry`, and `dephase`, with exact future
recombination discrepancy `1/2` and calibrated witness separation `-1/16` vs `31/16` (gap `2`). -/
theorem causal_order_dropRS_control :
    (∃ (p : Qubit → ℝ) (c : Qubit → Comb.Branch),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ Comb.mixture p c = ProcessEscapes.dropRS.seed) ∧
    Physical.Nominal.quantum (Physical.Nominal.prepare ProcessEscapes.dropRS) =
      Physical.Nominal.quantum (Physical.Nominal.prepare ProcessEscapes.dropFO) ∧
    Physical.Nominal.geometry (Physical.Nominal.prepare ProcessEscapes.dropRS) =
      Physical.Nominal.geometry (Physical.Nominal.prepare ProcessEscapes.dropFO) ∧
    dephase ProcessEscapes.dropRS.seed = dephase ProcessEscapes.dropFO.seed ∧
    (Operational.Experiments.probability
        (ProcessEscapes.model ProcessEscapes.dropFO [] [] InstrumentBranchObservability.hTree)
        () () InstrumentBranchObservability.hLeaf (sectorEffect 0) -
     Operational.Experiments.probability
        (ProcessEscapes.model ProcessEscapes.dropRS [] [] InstrumentBranchObservability.hTree)
        () () InstrumentBranchObservability.hLeaf (sectorEffect 0) = 1/2) ∧
    Physical.CalibratedWitness.statistic
      (Physical.state (Physical.initialPublic ProcessEscapes.dropFO)) = -(1/16 : ℝ) ∧
    Physical.CalibratedWitness.statistic
      (Physical.state (Physical.initialPublic ProcessEscapes.dropRS)) = 31/16 ∧
    (Physical.CalibratedWitness.statistic
        (Physical.state (Physical.initialPublic ProcessEscapes.dropRS)) -
     Physical.CalibratedWitness.statistic
        (Physical.state (Physical.initialPublic ProcessEscapes.dropFO)) = 2) := by
  refine ⟨dropRS_constructed_facts.1,
    dropRS_constructed_facts.2.1,
    dropRS_constructed_facts.2.2.1,
    dropRS_constructed_facts.2.2.2.1,
    dropRS_exact_failures.1,
    dropRS_exact_failures.2.1,
    dropRS_exact_failures.2.2,
    ?_⟩
  rw [dropRS_exact_failures.2.1, dropRS_exact_failures.2.2]
  norm_num

/-- Concrete Return C: same-model QFT-vs-GPT comparator non-transfer, preserving
the full `CheckedField.Control` witness, entanglement margin (`1/100 + 1/1000 < 1/8`),
and actual field output, and refuting universal `classicality .qft → classicality .gpt`. -/
theorem comparator_qft_not_gpt_control :
    CheckedField.Control ∧
    (1/8 : ℝ) ≤ entanglementSignal CheckedField.model ∧
    (∃ m : Model,
      m ∈ B CheckedField.row ∧
      classicality .qft m ∧
      ¬ classicality .gpt m ∧
      (1/100 : ℝ) + 1/1000 < entanglementSignal m ∧
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
        Mediation.D2ActualAdapters.QFT.quantumOutput Mediation.D2ActualAdapters.QFT.actual) ∧
    (¬ ∀ m : Model, classicality .qft m → classicality .gpt m) ∧
    (¬ ∀ (r : Row) (m : Model), m ∈ B r → classicality .qft m → classicality .gpt m) := by
  have hc : CheckedField.Control := CheckedField.qft_control
  refine ⟨hc, CheckedField.signal_bound,
    ⟨CheckedField.model, hc.1, hc.2.1, hc.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.2, hc.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ?_, ?_⟩
  · intro hall
    exact hc.2.2.1 (hall CheckedField.model hc.2.1)
  · intro hall
    exact hc.2.2.1 (hall CheckedField.row CheckedField.model hc.1 hc.2.1)

end SixBirdsQGGR.Completion.Ext
