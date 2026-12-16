import SixBirdsQGGR.Operational.L0.NativeProtocols
import SixBirdsQGGR.Operational.L0.NominalAssembly

/-! Physical behavior and raw schedule metadata retain different types. Actual
history-dependent graft labels are preserved; a raw schedule is not reconstructed
from a process matrix or from its exported tester behaviors. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Operational.History.ExportedLanding
open Process InstrumentTrees Experiments Experiments.Physical ExportedFuture ExportedMemory

def labelledRepresentation (x : PublicState) : Schedule × CMatrix Wire Wire :=
  (x.schedule,x.raw)

universe u
def LabelledEquivalent (x y : PublicState) : Prop :=
  x.schedule = y.schedule ∧ ExportedFuture.ExpandedEquivalent.{u} x y

theorem labelled_equivalent_iff (x y : PublicState) :
    LabelledEquivalent.{u} x y ↔ labelledRepresentation x = labelledRepresentation y := by
  rw [LabelledEquivalent,ExportedFuture.expanded_equivalent_iff_matrix,
    labelledRepresentation,labelledRepresentation,Prod.mk.injEq]

theorem labelled_schedule_return (x : PublicState) :
    (labelledRepresentation x).1 = x.experiment.schedule := rfl

theorem labelled_graft_process_return (x : PublicState)
    (V : FinalReports x.experiment → Protocol) (n : Leaves (V x.report)) :
    (labelledRepresentation (x.advance V n)).2 = branch (V x.report) n x.raw :=
  PublicState.advance_raw x V n

theorem actual_graft_report (x : PublicState)
    (V : FinalReports x.experiment → Protocol) (n : Leaves (V x.report)) :
    (x.advance V n).report = graftLeaf x.experiment.schedule.final V x.report n := rfl

variable {A B : LocalMemory.Alphabet} {i : Fin A.states} {j : Fin B.states}
  {γ : Type*} [Fintype γ]

theorem public_graft_output (x : PublicState)
    (V : FinalReports x.experiment → Protocol) (n : Leaves (V x.report))
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    publicOutput (x.advance V n) T U l m σ =
      ExportedFuture.treeLeaf (V x.report) n (publicOutput x T U l m σ) := by
  rw [public_output_return,PublicState.advance_raw,process_tree_leaf_return,← public_output_return]

theorem witness_continuation_return (x : State) (V : Protocol) (n : Leaves V) :
    CalibratedWitness.statistic (advance x V n) =
      (WitnessModel.readout (branch V n (Physical.matrix x))).re :=
  OriginalStrictWitness.future_probe_return x V n

/-- Old schedule controls remain controls on the same native histories; adding
exported tests does not license a false matrix-to-schedule reconstruction. -/
theorem schedule_stays_labelled (p : Experiments.Preparation) :
    ¬ Packages.FactorsOnImage process Experiment.schedule ∧
      Packages.FactorsOnImage representation Experiment.schedule :=
  ⟨schedule_not_matrix_factor p,schedule_factors_labelled⟩

end SixBirdsQGGR.Operational.History.ExportedLanding
