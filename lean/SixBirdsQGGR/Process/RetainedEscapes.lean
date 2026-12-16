import SixBirdsQGGR.Process.EscapeGuardedRuntimeNative
import SixBirdsQGGR.Process.DescriptorCalibrationFailure
import SixBirdsQGGR.Process.EscapeNativeGap
import SixBirdsQGGR.Process.OriginalTrilemma

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.CausalCompletion.EscapeAssembly
open Operational Operational.Experiments Operational.TrustedLab Operational.History.Output
open DescriptorDevice

/-- Explicit fixed source of the actual guarded negative-reference controller. -/
def referenceSource : DescriptorDevice.Source := sourceOfPreparation ProcessEscapes.dropFO

theorem reference_selector_half : orderWeight referenceSource true = 1/2 := by
  have hc : ProcessEscapes.dropFO.control = WitnessModel.control := Preparation.of_density_control _ _ _
  change (ProcessEscapes.dropFO.control.matrix 0 0).re = 1/2
  rw [hc,WitnessModel.control_entry]
  norm_num

theorem controller_finite_coordinates :
    Function.Injective coordinates ∧ FiniteDimensional ℝ Ambient ∧
    Function.Injective responseCoordinates ∧ FiniteDimensional ℝ ResponseAmbient :=
  ⟨coordinates_injective,ambient_finite_dimensional,responseCoordinates_injective,response_ambient_finite⟩

/-- Explicit lost trust at an actual reachable, probability-one declared flip
invocation. The actual target output and advertised quantum output disagree. -/
theorem reference_calibration_failure :
    callA (prepare referenceSource true) flipInstrument () =
      some (1,afterA referenceSource true (flipInstrument.operation ())) ∧
    (afterA referenceSource true (flipInstrument.operation ())).finalState.matrix ≠ advertisedFlipOutput :=
  ⟨actual_flip_call referenceSource,actual_flip_not_calibrated referenceSource⟩

theorem reference_runtime_all_words (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
    (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T) :
    executeActualTree ProcessEscapes.dropFO P Q w v T l =
      output (ProcessEscapes.model ProcessEscapes.dropFO P Q T) w v l :=
  executeActual_every_native (ProcessEscapes.model ProcessEscapes.dropFO P Q T) w v l

/-- Actual two-call runtime assay, with all public witness outcomes retained. -/
def runtimeAssay (r : ProductFrame.Settings) (a b f : Qubit) : ℝ :=
  (Matrix.trace (LocalFrame.finalEffect r.2.2 f * executeWords ProcessEscapes.dropFO
    [.tomography r.1] [.tomography r.2.1] (a,()) (b,()))).re

theorem runtimeAssay_return (r : ProductFrame.Settings) (a b f : Qubit) :
    runtimeAssay r a b f = (MeasurementReturn.probability r a b f WitnessModel.coherent).re := by
  rw [runtimeAssay,executeWords_process,← process_output_pairing,ProcessEscapes.dropFO_seed]
  rw [singleton_choi,singleton_choi,tomography_choi,tomography_choi]
  rfl

def runtimeStatistic : ℝ := ∑ r : ProductFrame.Settings, ∑ a : Qubit, ∑ b : Qubit, ∑ f : Qubit,
  WitnessMeasurement.outcomeWeight r a b f * runtimeAssay r a b f

theorem runtime_negative_witness : runtimeStatistic = -(1/16 : ℝ) := by
  have h := congrArg Complex.re WitnessMeasurement.represented_values.1
  have hn : (-(1/16 : ℂ)).re = -(1/16 : ℝ) := by norm_num
  rw [hn] at h
  simpa only [runtimeStatistic,runtimeAssay_return,WitnessMeasurement.measured,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h

/-- One source/prefix state returns every new q-probe setting after every
abstract final prefix. Those probes invoke fresh legal slots, not used memory. -/
theorem reference_all_future_q (u : List InstrumentBranchObservability.Letter)
    (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) (r : LocalFrame.Setting) (o : Qubit) :
    responseObservation (responseLetters (publicResponse (Physical.initialPublic ProcessEscapes.dropFO)) u)
      P Q w v r o =
    Physical.observe (ProtocolTransport.finalWord (Physical.initialPublic ProcessEscapes.dropFO) u) P Q w v r o :=
  responseLetters_observe (Physical.initialPublic ProcessEscapes.dropFO) u P Q w v r o

theorem reference_response_matrix :
    responseMatrix (publicResponse (Physical.initialPublic ProcessEscapes.dropFO)) = WitnessModel.coherent := by
  rw [publicResponse_matrix,Physical.initial_public_raw,ProcessEscapes.dropFO_seed]

/-- Original F-final word coverage is derived by its actual letter extractor;
all actual native experiments are also covered with their complete schedules. -/
theorem actual_alphabet_coverage (d : ProtocolTransport.Draft)
    (u : List ProtocolTransport.InvocationLetter) (h : ProtocolTransport.FFinal u) :
    ∃ x : ProtocolTransport.PhaseState,
      ProtocolTransport.run (.drafting d) (u.map ProtocolTransport.InvocationLetter.action) = some x :=
  ProtocolTransport.ffinal_compile_total d u h

/-- The trusted native process escape uses the actual quantum CP meanings.
The controller's equal output table does not transfer trust to that controller. -/
theorem native_process_full_CP_meaning (p : Preparation) (a b : LocalOperation.History Qubit Qubit) :
    Operational.History.Output.family p.data p.target a.operator b.operator =
      processOutput a.signature.val b.signature.val p.seed :=
  ProcessEscapes.native_full_CP_return p a b

theorem trusted_lab_memory {E : Type} [Fintype E] [DecidableEq E] :
    AssignedPorts.LabLocalTrusted (Equiv.refl (Qubit × E)) (Equiv.refl (Qubit × E))
      (AssignedPorts.physicalLift (Equiv.refl _) (Equiv.refl _)) ∧
    SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Locality.LocalToDomain
      (LocalOperation.History.signature (I:=Qubit) (O:=Qubit))
      (fun h => (AssignedPorts.physicalLift (Equiv.refl (Qubit × E)) (Equiv.refl (Qubit × E)) h).output) ∧
    AssignedPorts.CalibratedRealizers (Equiv.refl (Qubit × E)) (Equiv.refl (Qubit × E))
      (AssignedPorts.physicalLift (Equiv.refl _) (Equiv.refl _)) :=
  ProcessEscapes.canonical_LL

theorem dropFO_constructed_process :
    ProcessEscapes.dropFO.seed = WitnessModel.coherent ∧
    ¬ CausalCone ProcessEscapes.dropFO.seed ∧
    (∀ (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
      (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T),
      processOutput (wordChoi P w) (wordChoi Q v)
        (InstrumentTrees.branch T l ProcessEscapes.dropFO.seed) =
          output (ProcessEscapes.model ProcessEscapes.dropFO P Q T) w v l) := by
  refine ⟨ProcessEscapes.dropFO_seed,ProcessEscapes.dropFO_not_FO,?_⟩
  intro P Q w v T l
  exact ProcessEscapes.model_full_output ProcessEscapes.dropFO P Q T l w v

/-- Actual primitive quantum combs, with their standard slot meaning, return
all original initial native word outputs of the dephased preparation. -/
theorem dropRS_primitive_native (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q) :
    processOutput (wordChoi P w) (wordChoi Q v)
      (Comb.mixture ProcessEscapes.selector ProcessEscapes.orderBranch) =
        Operational.History.Output.word ProcessEscapes.dropRS.data ProcessEscapes.dropRS.target P Q w v := by
  rw [ProcessEscapes.classical_primitive_return,← ProcessEscapes.dropRS_seed]
  exact process_output_word ProcessEscapes.dropRS.data ProcessEscapes.dropRS.target P Q w v

/-- Exact retained predicates for the dephased escape: per-run primitive FO,
initial native q_Q/q_G only, and failure of the future/reference experiment. -/
theorem dropRS_constructed_facts :
    (∃ (p : Qubit → ℝ) (c : Qubit → Comb.Branch),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ Comb.mixture p c = ProcessEscapes.dropRS.seed) ∧
    Physical.Nominal.quantum (Physical.Nominal.prepare ProcessEscapes.dropRS) =
      Physical.Nominal.quantum (Physical.Nominal.prepare ProcessEscapes.dropFO) ∧
    Physical.Nominal.geometry (Physical.Nominal.prepare ProcessEscapes.dropRS) =
      Physical.Nominal.geometry (Physical.Nominal.prepare ProcessEscapes.dropFO) ∧
    dephase ProcessEscapes.dropRS.seed = dephase ProcessEscapes.dropFO.seed ∧
    (¬ OrderedAB ProcessEscapes.dropRS.seed) ∧ (¬ OrderedBA ProcessEscapes.dropRS.seed) := by
  refine ⟨?_,ProcessEscapes.prepared_initial_quantum,ProcessEscapes.prepared_initial_geometry,?_,?_,?_⟩
  · refine ⟨ProcessEscapes.selector,ProcessEscapes.orderBranch,ProcessEscapes.selector_nonnegative,
      ProcessEscapes.selector_total,?_⟩
    rw [ProcessEscapes.dropRS_seed,ProcessEscapes.classical_primitive_return]
  · rw [ProcessEscapes.dropRS_seed,ProcessEscapes.dropFO_seed]
    exact WitnessModel.equal_dephasing.symm
  · rw [ProcessEscapes.dropRS_seed]
    exact ProcessEscapes.classical_not_orderedAB
  · rw [ProcessEscapes.dropRS_seed]
    exact ProcessEscapes.classical_not_orderedBA

theorem dropRS_exact_failures :
    probability (ProcessEscapes.model ProcessEscapes.dropFO [] [] InstrumentBranchObservability.hTree) () ()
      InstrumentBranchObservability.hLeaf (sectorEffect 0) -
    probability (ProcessEscapes.model ProcessEscapes.dropRS [] [] InstrumentBranchObservability.hTree) () ()
      InstrumentBranchObservability.hLeaf (sectorEffect 0) = 1/2 ∧
    Physical.CalibratedWitness.statistic (Physical.state (Physical.initialPublic ProcessEscapes.dropFO)) = -(1/16 : ℝ) ∧
    Physical.CalibratedWitness.statistic (Physical.state (Physical.initialPublic ProcessEscapes.dropRS)) = 31/16 :=
  ⟨ProcessEscapes.prepared_native_future_gap,ProcessEscapes.prepared_witness_values⟩

/-- Concrete drop-trust endpoint: actual FO coin and single-use controller,
full native runtime return, full future-q response, negative witness and an
actual failed calibration. No assumed RS/FO/LL field constructs this result. -/
theorem dropTrust_constructed_facts :
    orderWeight referenceSource true = 1/2 ∧
    (∀ (ab : Bool) (P Q : List Symbol),
      (∑ w : Outcomes P, ∑ v : Outcomes Q,
        (Matrix.trace (orderedOutput referenceSource ab (wordInstrument P) (wordInstrument Q) w v)).re) =
          orderWeight referenceSource ab) ∧
    (∀ (s : Memory) (P : List Symbol) (w : Outcomes P) (q : ℝ) (t : Memory),
      callA s (wordInstrument P) w = some (q,t) →
      ∀ (Q : List Symbol) (v : Outcomes Q), callA t (wordInstrument Q) v = none) ∧
    (∀ (s : Memory) (P : List Symbol) (w : Outcomes P) (q : ℝ) (t : Memory),
      callB s (wordInstrument P) w = some (q,t) →
      ∀ (Q : List Symbol) (v : Outcomes Q), callB t (wordInstrument Q) v = none) ∧
    (afterA referenceSource true (flipInstrument.operation ())).finalState.matrix ≠ advertisedFlipOutput ∧
    runtimeStatistic = -(1/16 : ℝ) ∧
    (∀ (P Q : List Symbol) (w : Outcomes P) (v : Outcomes Q)
      (T : InstrumentTrees.Protocol) (l : InstrumentTrees.Leaves T),
      executeActualTree ProcessEscapes.dropFO P Q w v T l =
        output (ProcessEscapes.model ProcessEscapes.dropFO P Q T) w v l) ∧
    (∀ (u : List InstrumentBranchObservability.Letter) (P Q : List Symbol)
      (w : Outcomes P) (v : Outcomes Q) (r : LocalFrame.Setting) (o : Qubit),
      responseObservation (responseLetters (publicResponse (Physical.initialPublic ProcessEscapes.dropFO)) u) P Q w v r o =
        Physical.observe (ProtocolTransport.finalWord (Physical.initialPublic ProcessEscapes.dropFO) u) P Q w v r o) :=
  ⟨reference_selector_half,
    fun ab P Q => actual_order_marginal referenceSource ab (wordInstrument P) (wordInstrument Q),
    execute_once_A,execute_once_B,actual_flip_not_calibrated referenceSource,runtime_negative_witness,
    reference_runtime_all_words,reference_all_future_q⟩

end SixBirdsQGGR.Process.CausalCompletion.EscapeAssembly
