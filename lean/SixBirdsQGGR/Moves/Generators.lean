import SixBirdsQGGR.Moves.ElectricalCounterexamples
import SixBirdsQGGR.Moves.EulerCounterexamples

/-! Original T7.REFUTE conjunction only. This planned module path does not
claim completion of the separate original T7.GENERATORS obligation. -/

noncomputable section

namespace SixBirdsQGGR.Moves.Counterexamples
open CutGraph

theorem original_T7_REFUTE :
    SeriesMoveAtTwo pathGraph edgeGraph pathCapacity edgeCapacity ∧
    TropicalDeltaYMove triangleGraph starGraph triangleCapacity starCapacity ∧
    (∀ b : Fin 2 → Bool,
      minCut pathGraph pathBoundary (pathRegion b) (realCapacity pathCapacity) =
      minCut edgeGraph Finset.univ (edgeRegion b) (realCapacity edgeCapacity)) ∧
    (∀ b : Fin 3 → Bool,
      minCut triangleGraph Finset.univ (triangleRegion b) (realCapacity triangleCapacity) =
      minCut starGraph starBoundary (starRegion b) (realCapacity starCapacity)) ∧
    pathResponse = (2/3 : ℚ) • edgeResponse ∧ pathResponse ≠ edgeResponse ∧
    starResponse = (2/3 : ℚ) • triangleResponse ∧ starResponse ≠ triangleResponse ∧
    GraphConnected triangleGraph ∧ GraphConnected starGraph ∧
    firstBetti triangleGraph = 1 ∧ firstBetti starGraph = 0 ∧
    cohomologicalEuler triangleGraph = 0 ∧ cohomologicalEuler starGraph = 1 := by
  exact ⟨series_move, deltaY_move, series_complete_fingerprint,
    deltaY_complete_fingerprint, path_response_ratio, path_response_ne,
    star_response_ratio, star_response_ne, triangle_connected, star_connected,
    deltaY_betti_change.1, deltaY_betti_change.2,
    deltaY_cohomological_euler_change.1, deltaY_cohomological_euler_change.2⟩

end SixBirdsQGGR.Moves.Counterexamples
