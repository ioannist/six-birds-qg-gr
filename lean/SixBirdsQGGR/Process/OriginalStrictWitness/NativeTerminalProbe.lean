import SixBirdsQGGR.Operational.NominalStrictCertificate
import SixBirdsQGGR.Process.WitnessMeasurement

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.OriginalStrictWitness
open Packages Operational Operational.Experiments Operational.Experiments.Physical
open Operational.Experiments.Physical.Nominal

/-- Independent primitive source inputs, realized before tested settings. -/
def inputPreparation (ψ:Sources.Target) (ρ:Sources.Control) : Preparation :=
 Preparation.ofDensity ρ.val ψ.val ψ.property

theorem prepared_input_state (ψ:Sources.Target) (ρ:Sources.Control) (z:Unit) :
 (Sources.prepare ψ ρ z).val.val=state (initialPublic (inputPreparation ψ ρ)) := rfl

theorem prepared_input_matrix (ψ:Sources.Target) (ρ:Sources.Control) (z:Unit) :
 matrix (Sources.prepare ψ ρ z).val.val=switch ψ.val ρ.val.matrix := by
 exact realize_matrix ψ.val ψ.property ρ.val

/-- Actual fresh-source experiment for a context of the terminal finite assay. -/
def context (n:PositiveCarrier) (r:ProductFrame.Settings) : Experiment :=
 ⟨source n.val,⟨[.tomography r.1],[.tomography r.2.1],FinalTomography.protocol r.2.2⟩⟩

def contextMass (n:PositiveCarrier) (r:ProductFrame.Settings) (a b f:Qubit) : ℝ :=
 Operational.Experiments.mass (context n r) (a,()) (b,()) (FinalTomography.leaf r.2.2 f)

theorem context_mass_calibration (n:PositiveCarrier) (r:ProductFrame.Settings) (a b f:Qubit) :
 contextMass n r a b f=CalibratedWitness.calibration n.val.val r a b f := by
 have he := FinalTomography.native_mass_return r.2.2 f
  (Operational.History.Output.word (source n.val).data (source n.val).target
   [.tomography r.1] [.tomography r.2.1] (a,()) (b,()))
 change (Matrix.trace (Operational.History.Output.treeLeaf (FinalTomography.protocol r.2.2)
  (FinalTomography.leaf r.2.2 f) _)).re=_
 change Operational.History.Output.treeMass (FinalTomography.protocol r.2.2)
  (FinalTomography.leaf r.2.2 f) _=_
 dsimp only [context]
 rw [he]
 rw [CalibratedWitness.Assay.actual_prepared_event]
 rw [observe_effect]
 simp [Operational.Experiments.probability,retune,initialPublic,initial,output,
  History.Output.treeLeaf,History.Output.evolve_return,krausMap,InstrumentTrees.operator,InstrumentTrees.Hidden]

theorem context_mass_native_return (n:PositiveCarrier) (r:ProductFrame.Settings) (a b f:Qubit) :
 contextMass n r a b f=(MeasurementReturn.probability r a b f (positiveRepresent n).val).re := by
 rw [context_mass_calibration,CalibratedWitness.calibration_return]
 rfl

theorem context_complete_reports (n:PositiveCarrier) (r:ProductFrame.Settings) :
 (∀a b f:Qubit,0≤contextMass n r a b f) ∧
 (∑a:Qubit,∑b:Qubit,∑f:Qubit,contextMass n r a b f)=1 := by
 simp only [context_mass_calibration]
 exact ⟨fun a b f=>(CalibratedWitness.calibration_bounds _ _ _ _ _).1,
  CalibratedWitness.calibration_normalized n.val r⟩

/-- The terminal probe is evaluated from actual complete experimental contexts,
not declared as an available observable or given as an output-return field. -/
def terminalProbe (n:PositiveCarrier) : ℝ :=
 ∑r:ProductFrame.Settings,∑a:Qubit,∑b:Qubit,∑f:Qubit,
  WitnessMeasurement.outcomeWeight r a b f*contextMass n r a b f

theorem terminal_probe_statistic (n:PositiveCarrier) :
 terminalProbe n=CalibratedWitness.statistic n.val.val := by
 simp [terminalProbe,WitnessMeasurement.outcomeWeight,WitnessMeasurement.weight,
  context_mass_calibration,CalibratedWitness.statistic,CalibratedWitness.weight,Fin.sum_univ_two]

theorem terminal_probe_trace (n:PositiveCarrier) :
 terminalProbe n=(WitnessModel.readout (positiveRepresent n).val).re := by
 rw [terminal_probe_statistic,CalibratedWitness.statistic_nominal]

theorem terminal_probe_candidate (n:PositiveCarrier) :
 Nominal.Join.Funded.candidate.observable n=terminalProbe n := by
 rw [Nominal.Join.Funded.observable_return,Nominal.Join.witness]
 exact (terminal_probe_statistic n).symm

/-- Declared primitive-call inventory of the actual context family. -/
def executedProgram : List CalibratedWitness.Assay.Primitive :=
 CalibratedWitness.Assay.Primitive.prepare ::
  CalibratedWitness.Assay.contexts.flatMap CalibratedWitness.Assay.contextProgram

theorem executed_program_inventory : executedProgram=Nominal.Join.Funded.invocations := by
 rw [executedProgram,Nominal.Join.Funded.invocations,CalibratedWitness.Assay.program]

theorem context_count : CalibratedWitness.Assay.contexts.length=4096 := CalibratedWitness.Assay.context_count

theorem executed_program_count : executedProgram.length=20481 := by
 rw [executed_program_inventory,Nominal.Join.Funded.invocation_count]

theorem actual_cost_return (s:Schedule) : Nominal.Join.Funded.candidate.cost s=executedProgram.length := by
 rw [executed_program_count,Nominal.Join.Funded.cost_return]

theorem actual_debit_for_every_call (i:Fin executedProgram.length) :
 Nominal.Join.Funded.debit (Fin.cast (congrArg List.length executed_program_inventory) i) ∈ Nominal.Join.Funded.debited :=
 Nominal.Join.Funded.every_invocation_paid _

theorem paid_inventory_exact (s:Schedule) :
 Nominal.Join.Funded.candidate.paid s=executedProgram.length := by
 rw [executed_program_count,Nominal.Join.Funded.paid_return]

theorem allowance_returns (s:Schedule) :
 Nominal.Join.Funded.candidate.allowance s=32768 := rfl

end SixBirdsQGGR.Process.OriginalStrictWitness
