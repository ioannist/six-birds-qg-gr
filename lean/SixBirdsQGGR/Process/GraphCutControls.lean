import SixBirdsQGGR.Process.GraphCutExperiment

/-! Acyclicity is not a commutation premise. Two complete reset channels on
one qubit have different chronological outputs. A self-edge cannot be a DAG. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.GraphCut.Controls
open LocalOperation Operational.Graph ReportedFeedback

theorem unit_cycle_impossible : ¬∃ G:DAG Unit,G.edge () () := by
  rintro ⟨G,h⟩
  exact G.acyclic () (Relation.TransGen.single h)

theorem overlap_left :
    (reset 0).output ((reset 1).output LocalOperation.Controls.zeroState) 0 0=1 := by
  rw [reset_output,reset_trace,LocalOperation.Controls.zero_trace]
  norm_num [basis,Matrix.smul_apply,Matrix.single_apply]

theorem overlap_right :
    (reset 1).output ((reset 0).output LocalOperation.Controls.zeroState) 0 0=0 := by
  rw [reset_output,reset_trace,LocalOperation.Controls.zero_trace]
  norm_num [basis,Matrix.smul_apply,Matrix.single_apply]

theorem overlap_noncommute :
    (reset 0).output ((reset 1).output LocalOperation.Controls.zeroState)≠
      (reset 1).output ((reset 0).output LocalOperation.Controls.zeroState) := by
  intro he
  have hh := congrArg (fun X => X 0 0) he
  change (reset 0).output ((reset 1).output LocalOperation.Controls.zeroState) 0 0=
    (reset 1).output ((reset 0).output LocalOperation.Controls.zeroState) 0 0 at hh
  rw [overlap_left,overlap_right] at hh
  norm_num at hh

theorem overlap_channels_complete : (reset 0).complete ∧ (reset 1).complete :=
  ⟨reset_complete 0,reset_complete 1⟩

end SixBirdsQGGR.Process.GraphCut.Controls
