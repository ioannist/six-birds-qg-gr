import SixBirdsQGGR.Operational.ControllerPrograms
import SixBirdsQGGR.Process.ReportedFeedbackFinal

/-! Compile actual finite controller trees between two single-use laboratory
slots. Source, quantum-memory wires and controller primitives are supplied;
the network matrix, positivity, causal order and normalization are derived.
Controller reports remain available as complete leaf histories. A report of
an unknown laboratory is consumed only if its wire is explicitly declared. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.ControllerNetwork
open LocalOperation
open Comb

structure Data (E D : Type) [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D] where
  source : Density (Qubit×E)
  link : Operational.Controller.Program (Qubit×E) (Qubit×D)
  last : Operational.Controller.Program (Qubit×D) Final

variable {E D : Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]
variable (N : Data E D)

def network : ChoiNetwork E D where
  source := N.source
  link := ChannelChoi.ofOperators (Operational.Controller.total N.link).operator (Operational.Controller.total_complete N.link)
  last := ChannelChoi.ofOperators (Operational.Controller.total N.last).operator (Operational.Controller.total_complete N.last)

def circuit : Circuit (SourceLabels N.source) E D
    (Fin (Operational.Controller.total N.link).count) (Fin (Operational.Controller.total N.last).count) where
  source := densitySource N.source
  source_normalized := density_source_normalized N.source
  link := (Operational.Controller.total N.link).operator
  link_complete := Operational.Controller.total_complete N.link
  last := (Operational.Controller.total N.last).operator
  last_complete := Operational.Controller.total_complete N.last

def matrix : CMatrix Wire Wire := (network N).process
def branch (reverse : Bool) : Branch := if reverse then Comb.branchBA (circuit N) else Comb.branchAB (circuit N)
def orderedMatrix (reverse : Bool) : CMatrix Wire Wire := if reverse then exchange (matrix N) else matrix N

theorem circuit_return : Comb.process (circuit N)=matrix N :=
  circuit_network_return (circuit N) (network N) (density_source_return N.source) rfl rfl

theorem branch_return (reverse : Bool) : (branch N reverse).matrix=orderedMatrix N reverse := by
  cases reverse <;> simp only [branch,orderedMatrix,Bool.false_eq_true,if_false,if_true,
    Comb.branchAB_return,Comb.branchBA_return,processBA,circuit_return]

theorem link_output_return (X : CMatrix (Qubit×E) (Qubit×E)) :
    krausMap (circuit N).link X=Operational.Controller.evaluate N.link X := Operational.Controller.output_return N.link X

theorem last_output_return (X : CMatrix (Qubit×D) (Qubit×D)) :
    krausMap (circuit N).last X=Operational.Controller.evaluate N.last X := Operational.Controller.output_return N.last X

theorem link_report_return (X : CMatrix (Qubit×E) (Qubit×E)) :
    (∑ l : Operational.Controller.Reports N.link,(Operational.Controller.leaf N.link l).output X)=krausMap (circuit N).link X := by
  rw [link_output_return]
  exact Operational.Controller.report_forget N.link X

theorem last_report_return (X : CMatrix (Qubit×D) (Qubit×D)) :
    (∑ l : Operational.Controller.Reports N.last,(Operational.Controller.leaf N.last l).output X)=krausMap (circuit N).last X := by
  rw [last_output_return]
  exact Operational.Controller.report_forget N.last X

theorem positive : (matrix N).PosSemidef := (network N).positive
theorem ordered : OrderedAB (matrix N) := (network N).ordered
theorem trace_four : Matrix.trace (matrix N)=4 := (network N).trace_four
theorem probability_valid : ProbabilityValid (matrix N) := (network N).probability_valid
theorem cone : CausalCone (matrix N) := (network N).cone
theorem measured_bound : 0≤MeasurementReturn.measured WitnessModel.witness (matrix N) :=
  (network N).measured_bound

variable {α β γ A B : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq γ] [Fintype A] [Fintype B]
  (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
  (σ : CMatrix ((α×β)×γ) ((α×β)×γ))

theorem output_return : nativeOutput (circuit N) K L σ=
    testerOutput (matrix N) (sourceChoi K) (sourceChoi L) σ := by
  rw [Comb.native_output_return,circuit_return]

theorem born_return (F : CMatrix (γ×Final) (γ×Final)) :
    Matrix.trace (F*nativeOutput (circuit N) K L σ)=
      outcomeProbability (sourceChoi K) (sourceChoi L) F σ (matrix N) := by
  rw [output_return,tester_output_pairing]

theorem reverse_output_return : nativeOutputBA (circuit N) K L σ=
    testerOutput (exchange (matrix N)) (sourceChoi K) (sourceChoi L) σ := by
  rw [native_output_BA_return,processBA,circuit_return]

theorem ordered_output_return (reverse : Bool) : branchOutput (branch N reverse) K L σ=
    testerOutput (orderedMatrix N reverse) (sourceChoi K) (sourceChoi L) σ := by
  rw [Comb.branch_output_return,branch_return]

end SixBirdsQGGR.Process.ControllerNetwork
