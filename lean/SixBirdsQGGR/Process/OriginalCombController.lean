import SixBirdsQGGR.Process.OriginalCombCoverage
import SixBirdsQGGR.Process.ControllerReportOrder

/-! Actual finite internal controllers construct primitive closed combs. Their
accessible reports are kept as an instrument-valued family; selected pieces
need not be normalized or ordered. Erasing all reports returns the primitive
process. No report is inferred from that erased matrix alone. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.OriginalClosedComb
open LocalOperation
variable {E D:Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]
  (N:ControllerNetwork.Data E D)

def ofController : Data (Qubit×E) (Qubit×E) (Qubit×D) (Qubit×D) Final E D :=
  ofCircuit (ControllerNetwork.circuit N)

theorem controller_matrix_return (reverse:Bool) :
    matrix (ofController N) reverse=ControllerNetwork.orderedMatrix N reverse := by
  rw [ofController,of_circuit_ordered_return]
  cases reverse <;> simp only [Bool.false_eq_true,if_false,if_true,
    Comb.processBA,ControllerNetwork.circuit_return,ControllerNetwork.orderedMatrix]

theorem controller_reports_forget (reverse:Bool) :
    (∑ l:ControllerNetwork.LinkReports N,∑ m:ControllerNetwork.LastReports N,
      ControllerNetwork.orderedReportMatrix N reverse l m)=matrix (ofController N) reverse := by
  rw [ControllerNetwork.ordered_report_forget,controller_matrix_return]

variable {α β γ A B:Type} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype A] [Fintype B] [DecidableEq γ]
  (K:A → CMatrix Qubit (α×Qubit)) (L:B → CMatrix Qubit (β×Qubit))
  (σ:CMatrix ((α×β)×γ) ((α×β)×γ))

/-- Selected native chronology keeps every original internal report label. -/
theorem controller_report_return (reverse:Bool)
    (l:ControllerNetwork.LinkReports N) (m:ControllerNetwork.LastReports N) :
    ControllerNetwork.orderedReportOutput N K L σ reverse l m=
      Comb.testerOutput (ControllerNetwork.orderedReportMatrix N reverse l m)
        (sourceChoi K) (sourceChoi L) σ :=
  ControllerNetwork.ordered_report_output_return N K L σ reverse l m

/-- Erasure returns exactly the process constructed from the original primitives. -/
theorem controller_output_forget (reverse:Bool) :
    (∑ l:ControllerNetwork.LinkReports N,∑ m:ControllerNetwork.LastReports N,
      ControllerNetwork.orderedReportOutput N K L σ reverse l m)=
      Comb.testerOutput (matrix (ofController N) reverse) (sourceChoi K) (sourceChoi L) σ := by
  simp_rw [controller_report_return,← Comb.tester_output_sum]
  rw [controller_reports_forget]

theorem controller_report_future {O:Type} [Fintype O] [DecidableEq O]
    (g:History (γ×Final) O) (reverse:Bool)
    (l:ControllerNetwork.LinkReports N) (m:ControllerNetwork.LastReports N) :
    g.output (ControllerNetwork.orderedReportOutput N K L σ reverse l m)=
      g.output (Comb.testerOutput (ControllerNetwork.orderedReportMatrix N reverse l m)
        (sourceChoi K) (sourceChoi L) σ) := by
  rw [controller_report_return]

end SixBirdsQGGR.Process.OriginalClosedComb
