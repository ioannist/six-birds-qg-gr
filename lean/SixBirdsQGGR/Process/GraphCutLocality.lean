import SixBirdsQGGR.Process.GraphCutReturn
import SixBirdsQGGR.Foundation.DisjointPlacements
import SixBirdsQGGR.Foundation.DisjointReports

/-! Local tensor placements discharge the graph swap premise. The source
must account for every dependency, including classical report consumers.
Neither graph acyclicity nor effect commutation supplies a placement. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.GraphCut
open LocalOperation Operational.Graph
variable {V H E D:Type} [Fintype V] [PartialOrder V]
  [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]
  (N:Data V H E D)

theorem disjoint_schedule_return (T U:Schedule V) (h k:History Qubit Qubit)
    (hp:∀ v w,Independent v w → Nonempty
      (DisjointOperations.Separation (plug N h k v) (plug N h k w))) (X:CMatrix H H) :
    output N T h k X=output N U h k X := by
  apply schedule_return N T U h k
  intro v w hi Y
  exact DisjointOperations.separated_interchange _ _ (Classical.choice (hp v w hi)) Y

theorem disjoint_canonical_return (T:Schedule V) (h k:History Qubit Qubit)
    (hp:∀ v w,Independent v w → Nonempty
      (DisjointOperations.Separation (plug N h k v) (plug N h k w))) (X:CMatrix H H) :
    compiledOutput N T h k X=evaluate N h k X := by
  rw [output_return]
  exact disjoint_schedule_return N T canonical h k hp X

theorem disjoint_future_return {O:Type} [Fintype O] [DecidableEq O]
    (T:Schedule V) (g:History Final O) (h k:History Qubit Qubit)
    (hp:∀ v w,Independent v w → Nonempty
      (DisjointOperations.Separation (plug N h k v) (plug N h k w))) (X:CMatrix H H) :
    g.output (compiledOutput N T h k X)=g.output (evaluate N h k X) := by
  rw [disjoint_canonical_return N T h k hp]

end SixBirdsQGGR.Process.GraphCut
