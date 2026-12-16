import SixBirdsQGGR.Substrate.Inputs.FlowInputs
import SixBirdsQGGR.Substrate.Inputs.NotchWindow
import SixBirdsQGGR.Substrate.Inputs.ArrowCore

/-! Constructed Notch input on the same whole source preparation simplex.
The stationary law is proved from all1304 literal integer balances; arbitrary
preparations retain their complete window law, without stationarity or selection. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.RetainedNotch
open InputCode InputFamily

def stationaryPreparation (a : Fin 2122) : Preparation :=
  ⟨stationaryReference a,stationary_reference_distribution a⟩

def stationaryFlow (a : Fin 2122) := window retainedK a (stationaryPreparation a)
def reverseStationaryFlow (a : Fin 2122) (w : Fin 32 × Fin 32) := stationaryFlow a (reverseWindow w)

theorem stationary_flow_distribution (a : Fin 2122) : GeoSBT.IsDistribution (stationaryFlow a) :=
  complete_window_law retainedK retained_nonnegative retained_rows_positive a _

theorem reverse_flow_distribution (a : Fin 2122) : GeoSBT.IsDistribution (reverseStationaryFlow a) := by
  constructor
  · intro w;exact (stationary_flow_distribution a).1 _
  · change (∑ w : Fin 32 × Fin 32,stationaryFlow a (w.2,w.1))=1
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simpa only [Fintype.sum_prod_type] using (stationary_flow_distribution a).2

def stationaryArrow (a : Fin 2122) : WithTop ℝ :=
  NotchArrow.divergence (stationaryFlow a) (reverseStationaryFlow a)
def cochain (a : Fin 2122) : Fin 3 → Fin 3 → ℝ := omega a (stationaryReference a)
/-- Exactly the six named directed non-loop protocol edges. -/
abbrev ProtocolEdge := {e : Fin 3 × Fin 3 // e.1 ≠ e.2}
def edgeCochain (a : Fin 2122) (e : ProtocolEdge) : ℝ := cochain a e.val.1 e.val.2

theorem protocol_edge_count : Fintype.card ProtocolEdge=6 := by decide

theorem loop_offset_zero (a : Fin 2122) (u : Fin 3) (z : Fin 32) : offset a u u z=0 := by
  unfold offset clock
  rw [normal_form_label]
  exact sub_self _

theorem loop_cochain_zero (a : Fin 2122) (u : Fin 3) : cochain a u u=0 := by
  simp only [cochain,omega,loop_offset_zero,mul_zero,Finset.sum_const_zero]
def qC (a : Fin 2122) (p : Preparation) := (stationaryArrow a,edgeCochain a,window retainedK a p)

theorem actual_stationary_law (a : Fin 2122) (j : Fin 32) :
    (∑ i,(stationaryPreparation a).val i*micro retainedK a i j)=(stationaryPreparation a).val j :=
  stationary_reference_return a j

theorem actual_arrow_nonnegative (a : Fin 2122) : 0 ≤ stationaryArrow a :=
  NotchArrow.divergence_nonnegative _ _ (stationary_flow_distribution a) (reverse_flow_distribution a)

theorem one_way_support_keeps_infinity (a : Fin 2122)
    (h : ∃ w,0 < stationaryFlow a w ∧ reverseStationaryFlow a w=0) : stationaryArrow a=⊤ :=
  NotchArrow.support_infinite _ _ h

theorem finite_arrow_exact_log_return (a : Fin 2122)
    (h : ¬ ∃ w,0 < stationaryFlow a w ∧ reverseStationaryFlow a w=0) :
    stationaryArrow a=(NotchArrow.finitePart (stationaryFlow a) (reverseStationaryFlow a) : WithTop ℝ) :=
  NotchArrow.finite_return _ _ h

theorem actual_qC_complete (a : Fin 2122) (p : Preparation) :
    GeoSBT.IsDistribution (qC a p).2.2 :=
  complete_window_law retainedK retained_nonnegative retained_rows_positive a p

theorem actual_cochain_return (a : Fin 2122) (u v : Fin 3) :
    cochain a u v=∑ z,stationaryReference a z*(clock a v (normalForm a u z)-clock a u z) := rfl

end SixBirdsQGGR.Substrate.RetainedNotch
