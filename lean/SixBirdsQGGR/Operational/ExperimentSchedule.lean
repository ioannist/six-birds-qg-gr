import SixBirdsQGGR.Operational.ExperimentCarrier
import SixBirdsQGGR.Join.Siblings

/-! Explicit schedule projection and its comparison witnesses on prepared
histories. Raw instrument sequences do not descend through forgetting to W:
inserting an identity changes the sequence but preserves the process matrix.
The same actual q/s maps are used for the causal-witness split. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments
open Process History InstrumentTrees Packages

def preparedGeometry (ρ : Density Qubit) : CanonicalState :=
  Classical.choose (canonical_geometry_surjective ρ)

theorem prepared_geometry_return (ρ : Density Qubit) :
    canonicalGeometryRepresentation (preparedGeometry ρ) = ρ :=
  Classical.choose_spec (canonical_geometry_surjective ρ)

def Preparation.ofDensity (ρ : Density Qubit) (ψ : Qubit → ℂ)
    (hψ : Process.Normalized ψ) : Preparation := ⟨preparedGeometry ρ,ψ,hψ⟩

theorem Preparation.of_density_control (ρ : Density Qubit) (ψ : Qubit → ℂ)
    (hψ : Process.Normalized ψ) : (Preparation.ofDensity ρ ψ hψ).control = ρ :=
  prepared_geometry_return ρ

def initial (p : Preparation) : Experiment := ⟨p,⟨[],[],.stop⟩⟩

theorem initial_process (p : Preparation) : process (initial p) = p.seed := total_stop _

def identityChannel : KrausChannel Final := KrausChannel.ofIsometry 1 (by simp [IsEncoding])
def identityInserted (p : Preparation) : Experiment :=
  ⟨p,⟨[],[],channelProtocol identityChannel⟩⟩

theorem identity_process (p : Preparation) : process (identityInserted p) = p.seed := by
  change total (channelProtocol identityChannel) p.seed = _
  rw [channel_protocol_total]
  ext i j
  simp [identityChannel,KrausChannel.ofIsometry,FinalOperations.apply,krausMap,FinalOperations.block]

theorem identity_same_process (p : Preparation) : process (initial p) = process (identityInserted p) := by
  rw [initial_process,identity_process]

theorem identity_different_schedule (p : Preparation) : (initial p).schedule ≠ (identityInserted p).schedule := by
  intro he
  have h := congrArg Schedule.final he
  change Protocol.stop = Protocol.step (oneReport identityChannel) (fun _ => .stop) at h
  cases h

theorem schedule_not_matrix_factor (p : Preparation) :
    ¬ FactorsOnImage process Experiment.schedule :=
  (not_factorsOnImage_iff_split _ _).mpr
    ⟨initial p,identityInserted p,identity_same_process p,identity_different_schedule p⟩

theorem schedule_factors_labelled : FactorsOnImage representation Experiment.schedule :=
  ⟨fun x => x.val.1,fun _ => rfl⟩

theorem current_factors_labelled : FactorsOnImage representation current :=
  ⟨fun x => dephase x.val.2,fun _ => rfl⟩

def coherentPreparation : Preparation :=
  Preparation.ofDensity WitnessModel.control WitnessModel.target WitnessModel.target_normalized

def classicalPreparation : Preparation :=
  Preparation.ofDensity (diagonalDensity WitnessModel.control) WitnessModel.target WitnessModel.target_normalized

def coherentExperiment : Experiment := initial coherentPreparation
def classicalExperiment : Experiment := initial classicalPreparation

theorem coherent_process : process coherentExperiment = WitnessModel.coherent := by
  rw [coherentExperiment,initial_process,Preparation.seed]
  rw [show coherentPreparation.control = WitnessModel.control from prepared_geometry_return _]
  rfl

theorem classical_process : process classicalExperiment = WitnessModel.classical := by
  rw [classicalExperiment,initial_process,Preparation.seed]
  rw [show classicalPreparation.control = diagonalDensity WitnessModel.control from prepared_geometry_return _]
  exact (dephase_switch WitnessModel.target WitnessModel.control.matrix).symm

theorem coherent_positive_weights (c : Qubit) : 0 < coherentPreparation.control.matrix c c := by
  rw [show coherentPreparation.control = WitnessModel.control from prepared_geometry_return _,WitnessModel.control_entry]
  norm_num [Complex.lt_def]

theorem classical_positive_weights (c : Qubit) : 0 < classicalPreparation.control.matrix c c := by
  rw [show classicalPreparation.control = diagonalDensity WitnessModel.control from prepared_geometry_return _]
  simp only [diagonalDensity,diagonalControl,Matrix.diagonal_apply_eq,WitnessModel.control_entry]
  norm_num [Complex.lt_def]

def witnessReadout (e : Experiment) : ℝ := (WitnessModel.readout (process e)).re

theorem coherent_witness : witnessReadout coherentExperiment = -(1/16 : ℝ) := by
  rw [witnessReadout,coherent_process,WitnessModel.coherent_value]
  norm_num

theorem classical_witness : witnessReadout classicalExperiment = (31/16 : ℝ) := by
  rw [witnessReadout,classical_process,WitnessModel.classical_value]
  norm_num

theorem reference_same_current : current coherentExperiment = current classicalExperiment := by
  rw [current,current,coherent_process,classical_process]
  exact WitnessModel.equal_dephasing

theorem reference_same_schedule : coherentExperiment.schedule = classicalExperiment.schedule := rfl

theorem witness_split_current_schedule : SplitPair (pair current Experiment.schedule) witnessReadout := by
  refine ⟨coherentExperiment,classicalExperiment,Prod.ext reference_same_current reference_same_schedule,?_⟩
  rw [coherent_witness,classical_witness]
  norm_num

theorem witness_not_current_schedule_factor :
    ¬ FactorsOnImage (pair current Experiment.schedule) witnessReadout :=
  (not_factorsOnImage_iff_split _ _).mpr witness_split_current_schedule

theorem witness_not_schedule_factor : ¬ FactorsOnImage Experiment.schedule witnessReadout := by
  apply (not_factorsOnImage_iff_split _ _).mpr
  refine ⟨coherentExperiment,classicalExperiment,reference_same_schedule,?_⟩
  rw [coherent_witness,classical_witness]
  norm_num

theorem witness_not_current_factor : ¬ FactorsOnImage current witnessReadout := by
  apply (not_factorsOnImage_iff_split _ _).mpr
  refine ⟨coherentExperiment,classicalExperiment,reference_same_current,?_⟩
  rw [coherent_witness,classical_witness]
  norm_num

end SixBirdsQGGR.Operational.Experiments
