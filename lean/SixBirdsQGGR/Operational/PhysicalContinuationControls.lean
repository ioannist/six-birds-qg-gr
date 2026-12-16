import SixBirdsQGGR.Operational.PhysicalContinuation

/-! Controls and descended readouts on the physical continuation quotient.
Identity insertion erases raw scheduling distinctions; coherent and dephased
states remain physically distinct despite equal present dephasing/schedule.
This does not identify the declared parent maps of every original L3 carrier. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments.Physical
open Process InstrumentTrees Packages

def initialPublic (p : Preparation) : PublicState := ⟨initial p,()⟩
def identityPublic (p : Preparation) : PublicState := ⟨identityInserted p,⟨(0 : Fin 1),()⟩⟩

theorem initial_public_raw (p : Preparation) : (initialPublic p).raw = p.seed := branch_stop _ _

theorem identity_public_raw (p : Preparation) : (identityPublic p).raw = p.seed := by
  change InstrumentTrees.branch (.step (oneReport identityChannel) (fun _ => .stop)) ⟨(0 : Fin 1),()⟩ p.seed = _
  rw [branch_step,branch_stop]
  ext i j
  simp [FinalOperations.Instrument.branch,oneReport,identityChannel,KrausChannel.ofIsometry,
    FinalOperations.apply,krausMap,FinalOperations.block]

theorem identity_equivalent (p : Preparation) : Equivalent (initialPublic p) (identityPublic p) := by
  apply (equivalent_iff_raw _ _).mpr
  rw [initial_public_raw,identity_public_raw]

theorem identity_state_eq (p : Preparation) : state (initialPublic p) = state (identityPublic p) :=
  (state_eq_iff _ _).mpr (identity_equivalent p)

theorem raw_schedule_not_physical_factor (p : Preparation) :
    ¬ FactorsOnImage state PublicState.schedule := by
  apply (not_factorsOnImage_iff_split _ _).mpr
  exact ⟨initialPublic p,identityPublic p,identity_state_eq p,identity_different_schedule p⟩

def currentMatrix (s : State) : CMatrix Wire Wire := dephase (matrix s)
def witness (s : State) : ℝ := (WitnessModel.readout (matrix s)).re
def futureReadout (s : State) : ℝ :=
  (bornFinal identityChoi identityChoi (sectorEffect 0)
    (branch InstrumentBranchObservability.hTree InstrumentBranchObservability.hLeaf (matrix s))).re

theorem current_state (x : PublicState) : currentMatrix (state x) = x.current := rfl
theorem witness_state (x : PublicState) : witness (state x) = (WitnessModel.readout x.raw).re := rfl
theorem future_readout_state (x : PublicState) : futureReadout (state x) = recombinationReadout x := rfl

theorem physical_coherent_witness : witness (state coherentPublic) = -(1/16 : ℝ) := by
  rw [witness_state,coherent_public_raw,WitnessModel.coherent_value]
  norm_num

theorem physical_classical_witness : witness (state classicalPublic) = (31/16 : ℝ) := by
  rw [witness_state,classical_public_raw,WitnessModel.classical_value]
  norm_num

theorem physical_distinct : state coherentPublic ≠ state classicalPublic := by
  intro he
  have h := congrArg witness he
  rw [physical_coherent_witness,physical_classical_witness] at h
  norm_num at h

theorem current_not_injective : ¬ Function.Injective currentMatrix := by
  intro hi
  exact physical_distinct (hi (show currentMatrix (state coherentPublic) =
    currentMatrix (state classicalPublic) from public_same_current))

theorem physical_future_gap : futureReadout (state coherentPublic) -
    futureReadout (state classicalPublic) = 1/2 := public_future_gap

theorem physical_future_not_current_factor : ¬ FactorsOnImage currentMatrix futureReadout := by
  apply (not_factorsOnImage_iff_split _ _).mpr
  refine ⟨state coherentPublic,state classicalPublic,public_same_current,?_⟩
  change recombinationReadout coherentPublic ≠ recombinationReadout classicalPublic
  rw [coherent_recombination,classical_recombination]
  norm_num

end SixBirdsQGGR.Operational.Experiments.Physical
