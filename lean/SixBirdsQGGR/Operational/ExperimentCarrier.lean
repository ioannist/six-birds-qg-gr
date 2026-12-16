import SixBirdsQGGR.Operational.HistoryCanonicalStates
import SixBirdsQGGR.Process.InstrumentGraftControls

/-! Prepared experiment histories, before forgetting their protocol labels.
The geometry input is the existing behaviour-defined preparation quotient;
target preparation varies independently. No output validity or representation
theorem is a field. This is the adopted finite scalar/Kraus candidate, not an
independent recognition theorem for every possible continuation process. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments
open Process History TrustedLab InstrumentTrees

structure Preparation where
  geometry : CanonicalState
  target : Qubit → ℂ
  normalized : Process.Normalized target

def Preparation.control (p : Preparation) : Density Qubit := canonicalGeometryRepresentation p.geometry
def Preparation.data (p : Preparation) : History.Data := canonicalNative p.geometry
def Preparation.seed (p : Preparation) : CMatrix Wire Wire := switch p.target p.control.matrix

theorem Preparation.control_matrix (p : Preparation) : p.control.matrix = History.matrix p.data := rfl

theorem Preparation.seed_valid (p : Preparation) : ProjectorValid p.seed :=
  switch_projector_valid p.target p.normalized p.control

theorem Preparation.seed_reachable (p : Preparation) : Continuation.Reachable p.seed :=
  Continuation.seed_reachable p.target p.normalized p.control

structure Schedule where
  left : List Symbol
  right : List Symbol
  final : Protocol

structure Experiment where
  preparation : Preparation
  schedule : Schedule

def process (e : Experiment) : CMatrix Wire Wire := total e.schedule.final e.preparation.seed
def selected (e : Experiment) (l : Leaves e.schedule.final) : CMatrix Wire Wire :=
  InstrumentTrees.branch e.schedule.final l e.preparation.seed

/-- Both coordinates are explicit. The protocol is not reconstructed from W. -/
def representation (e : Experiment) : Schedule × CMatrix Wire Wire := (e.schedule,process e)
def current (e : Experiment) : CMatrix Wire Wire := dephase (process e)

theorem process_reachable (e : Experiment) : Continuation.Reachable (process e) :=
  total_reachable _ _ e.preparation.seed_reachable

theorem process_valid (e : Experiment) : ProjectorValid (process e) :=
  total_projector_valid _ _ e.preparation.seed_valid

universe ua ub uc va vb vc
theorem process_probability_valid (e : Experiment) :
    ProbabilityValid.{ua,ub,uc,va,vb,vc} (process e) :=
  Continuation.reachable_probability_valid _ (process_reachable e)

theorem selected_positive (e : Experiment) (l : Leaves e.schedule.final) :
    (selected e l).PosSemidef := branch_positive _ _ _ e.preparation.seed_valid.1

theorem forget_selected (e : Experiment) : (∑ l, selected e l) = process e :=
  forget _ _

def extendExperiment (e : Experiment) (U : Leaves e.schedule.final → Protocol) : Experiment :=
  { e with schedule := { e.schedule with final := graft e.schedule.final U } }

theorem continue_process (e : Experiment) (U : Leaves e.schedule.final → Protocol) :
    process (extendExperiment e U) = ∑ l, total (U l) (selected e l) := total_graft _ _ _

theorem continue_selected (e : Experiment) (U : Leaves e.schedule.final → Protocol)
    (l : Leaves e.schedule.final) (m : Leaves (U l)) :
    selected (extendExperiment e U) (graftLeaf e.schedule.final U l m) =
      InstrumentTrees.branch (U l) m (selected e l) := branch_graft _ _ _ _ _

theorem continue_valid (e : Experiment) (U : Leaves e.schedule.final → Protocol) :
    ProjectorValid (process (extendExperiment e U)) := process_valid _

theorem continue_schedule (e : Experiment) (U : Leaves e.schedule.final → Protocol) :
    (extendExperiment e U).schedule = { e.schedule with final := graft e.schedule.final U } := rfl

theorem continue_labs (e : Experiment) (U : Leaves e.schedule.final → Protocol) :
    (extendExperiment e U).schedule.left = e.schedule.left ∧
      (extendExperiment e U).schedule.right = e.schedule.right := ⟨rfl,rfl⟩

theorem representation_schedule (e : Experiment) : (representation e).1 = e.schedule := rfl

end SixBirdsQGGR.Operational.Experiments
