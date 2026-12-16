import SixBirdsQGGR.Operational.ExperimentOutputs
import SixBirdsQGGR.Operational.ExperimentSchedule

/-! Public event states form a continuation carrier with retained experiment
labels. Raw branches are positive, generally unnormalized matrices. Their
complete experiment totals remain valid processes; no selected validity is
postulated. The future criterion returns to the actual event carrier. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments
open Process History InstrumentTrees ContinuationHS QuantumObservability Packages

structure PublicState where
  experiment : Experiment
  report : FinalReports experiment

def PublicState.raw (x : PublicState) : CMatrix Wire Wire := selected x.experiment x.report
def PublicState.current (x : PublicState) : CMatrix Wire Wire := dephase x.raw
def PublicState.schedule (x : PublicState) : Schedule := x.experiment.schedule

theorem PublicState.positive (x : PublicState) : x.raw.PosSemidef := selected_positive _ _

def PublicState.hs (x : PublicState) : HS.HermitianSpace Wire :=
  rawState x.raw x.positive.isHermitian

theorem PublicState.hs_matrix (x : PublicState) : HS.toMatrix x.hs = x.raw := rfl

def PublicState.advance (x : PublicState) (U : FinalReports x.experiment → Protocol)
    (m : Leaves (U x.report)) : PublicState :=
  ⟨extendExperiment x.experiment U,graftLeaf x.experiment.schedule.final U x.report m⟩

theorem PublicState.advance_raw (x : PublicState) (U : FinalReports x.experiment → Protocol)
    (m : Leaves (U x.report)) :
    (x.advance U m).raw = InstrumentTrees.branch (U x.report) m x.raw :=
  continue_selected _ _ _ _

theorem PublicState.advance_total_valid (x : PublicState)
    (U : FinalReports x.experiment → Protocol) (m : Leaves (U x.report)) :
    ProjectorValid (process (x.advance U m).experiment) := process_valid _

theorem PublicState.advance_matrix (x : PublicState) (U : FinalReports x.experiment → Protocol)
    (m : Leaves (U x.report)) :
    HS.toMatrix (forward InstrumentBranchObservability.branchMap
      (InstrumentBranchObservability.treeWord (U x.report) m) x.hs) = (x.advance U m).raw := by
  rw [InstrumentBranchObservability.forward_matrix,PublicState.hs_matrix,
    InstrumentBranchObservability.tree_word_return,PublicState.advance_raw]

def PublicState.future (x : PublicState) (T : Protocol) (m : Leaves T) : CMatrix Wire Wire :=
  dephase (InstrumentTrees.branch T m x.raw)

theorem PublicState.future_current (x : PublicState) (T : Protocol) (m : Leaves T) :
    x.future T m = (x.advance (fun _ => T) m).current := by
  rw [PublicState.current,PublicState.advance_raw]
  rfl

theorem PublicState.future_iff (x y : PublicState) :
    InstrumentBranchObservability.futureSpan ≤ (stateDifference x.hs y.hs).ker ↔
      ∀ (T : Protocol) (m : Leaves T), x.future T m = y.future T m :=
  InstrumentBranchObservability.closure_iff_tree_leaves x.hs y.hs

theorem PublicState.nonrecombining_future (x y : PublicState) (h : x.current = y.current)
    (T : Protocol) (hT : InstrumentBranchObservability.NonRecombining T) (m : Leaves T) :
    x.future T m = y.future T m :=
  InstrumentBranchObservability.restricted_tree_no_split _ _ x.positive.isHermitian
    y.positive.isHermitian h T hT m

def coherentPublic : PublicState := ⟨coherentExperiment,()⟩
def classicalPublic : PublicState := ⟨classicalExperiment,()⟩

theorem coherent_public_raw : coherentPublic.raw = WitnessModel.coherent := by
  change InstrumentTrees.branch .stop () coherentPreparation.seed = _
  rw [branch_stop]
  simpa only [coherentExperiment,initial_process] using coherent_process

theorem classical_public_raw : classicalPublic.raw = WitnessModel.classical := by
  change InstrumentTrees.branch .stop () classicalPreparation.seed = _
  rw [branch_stop]
  simpa only [classicalExperiment,initial_process] using classical_process

theorem public_same_current : coherentPublic.current = classicalPublic.current := by
  rw [PublicState.current,PublicState.current,coherent_public_raw,classical_public_raw]
  exact WitnessModel.equal_dephasing

theorem public_same_schedule : coherentPublic.schedule = classicalPublic.schedule := rfl

def recombinationReadout (x : PublicState) : ℝ :=
  (bornFinal identityChoi identityChoi (sectorEffect 0)
    (InstrumentTrees.branch InstrumentBranchObservability.hTree InstrumentBranchObservability.hLeaf x.raw)).re

theorem coherent_recombination : recombinationReadout coherentPublic = 1 := by
  rw [recombinationReadout,coherent_public_raw,InstrumentBranchObservability.h_leaf_return,
    Recombination.coherent_future_one]
  rfl

theorem classical_recombination : recombinationReadout classicalPublic = 1/2 := by
  rw [recombinationReadout,classical_public_raw,InstrumentBranchObservability.h_leaf_return,
    Recombination.classical_future_half]
  norm_num

theorem public_future_gap : recombinationReadout coherentPublic - recombinationReadout classicalPublic = 1/2 := by
  rw [coherent_recombination,classical_recombination]
  norm_num

theorem public_future_split :
    SplitPair (pair PublicState.current PublicState.schedule) recombinationReadout := by
  refine ⟨coherentPublic,classicalPublic,Prod.ext public_same_current public_same_schedule,?_⟩
  rw [coherent_recombination,classical_recombination]
  norm_num

theorem future_not_current_schedule_factor :
    ¬ FactorsOnImage (pair PublicState.current PublicState.schedule) recombinationReadout :=
  (not_factorsOnImage_iff_split _ _).mpr public_future_split

theorem future_not_schedule_factor : ¬ FactorsOnImage PublicState.schedule recombinationReadout := by
  apply (not_factorsOnImage_iff_split _ _).mpr
  refine ⟨coherentPublic,classicalPublic,public_same_schedule,?_⟩
  rw [coherent_recombination,classical_recombination]
  norm_num

end SixBirdsQGGR.Operational.Experiments
