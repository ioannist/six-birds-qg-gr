import SixBirdsQGGR.Process.FeedbackSelectors
import SixBirdsQGGR.Process.ReportedFeedbackFinal

/-! The actual P72 feedback experiment inhabits the physical strategy class.
A fixed-report complete process returns its selected witness cells although
no single bare process returns its whole table. Both statements coexist. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.Feedback.Controls
open LocalOperation UnitaryPorts

def unitMatrix : CMatrix (Qubit×Unit) Qubit := fun p i => if p.1=i then 1 else 0

theorem unit_left_inverse : unitMatrix.conjTranspose*unitMatrix=1 := by
  ext i j
  simp [unitMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Fintype.sum_unique,Matrix.one_apply,eq_comm]
  by_cases hij : i=j <;> simp [hij]

theorem unit_right_inverse : unitMatrix*unitMatrix.conjTranspose=1 := by
  ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  simp [unitMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm]

def unitFrame : Frame Qubit (Qubit×Unit) := ⟨unitMatrix,unit_left_inverse,unit_right_inverse⟩

theorem unit_action (X : CMatrix Qubit Qubit) (i j : Qubit) : unitFrame.action X (i,()) (j,())=X i j := by
  simp [unitFrame,Frame.action,unitMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,eq_comm]

theorem unit_lift_output (h : History Qubit Qubit) (X : CMatrix Qubit Qubit) :
    (physicalLift unitFrame unitFrame h).output X=h.output X := by
  apply action_injective unitFrame
  rw [lift_return]
  ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  rw [AssignedPorts.memory_output_entry,unit_action]
  have hb : AssignedPorts.block (unitFrame.action X) () ()=X := by
    ext i j
    exact unit_action X i j
  rw [hb]

theorem identity_trusted : DeclaredTrusted unitFrame unitFrame (fun h => h) := by
  intro r a
  funext X
  exact (unit_lift_output _ X).symm

def feedback : Context Qubit Qubit Qubit Qubit Final Unit Unit where
  aIn := unitFrame
  aOut := unitFrame
  bIn := unitFrame
  bOut := unitFrame
  finalPort := Frame.refl Final
  source := ⟨LocalOperation.Controls.zeroState,LocalOperation.Controls.zero_positive,
    LocalOperation.Controls.zero_trace⟩
  link := ReportedFeedback.reset
  link_complete := ReportedFeedback.reset_complete
  last := fun _ _ => ReportedFeedback.finish
  last_complete := fun _ _ => ReportedFeedback.finish_complete

theorem example_probability (r : ProductFrame.Settings) (a b f : Qubit) :
    probability feedback (fun h => h) (fun h => h) r a b f=
      ReportedFeedback.finalProbability r.1 r.2.1 r.2.2 a b f := by
  simp only [probability,feedback,Frame.refl,Frame.symm,Frame.action,Matrix.conjTranspose_one,
    Matrix.one_mul,Matrix.mul_one,output,frame_output,ReportedFeedback.finalProbability,
    ReportedFeedback.finalOutput,ReportedFeedback.output]

theorem example_normalized (r : ProductFrame.Settings) :
    (∑ a:Qubit,∑ b:Qubit,∑ f:Qubit,probability feedback (fun h => h) (fun h => h) r a b f)=1 :=
  probability_normalized feedback _ _ identity_trusted identity_trusted r

theorem example_no_full_process : ¬∃ W : CMatrix Wire Wire,∀ (r : ProductFrame.Settings) (a b f : Qubit),
    MeasurementReturn.probability r a b f W=probability feedback (fun h => h) (fun h => h) r a b f := by
  rintro ⟨W,hW⟩
  apply ReportedFeedback.no_bare_tripartite_process
  refine ⟨W,?_⟩
  intro r s t a b f
  rw [← example_probability (r,s,t)]
  exact hW (r,s,t) a b f

theorem example_selected_process : ∃ W : CMatrix Wire Wire,W.PosSemidef ∧ OrderedAB W ∧
    Matrix.trace W=4 ∧ ∀ (r : ProductFrame.Settings) (f : Qubit),
      MeasurementReturn.probability r 0 0 f W=ReportedFeedback.finalProbability r.1 r.2.1 r.2.2 0 0 f := by
  refine ⟨matrix (frozen feedback 0 0),frozen_positive feedback 0 0,frozen_ordered feedback 0 0,
    frozen_trace feedback 0 0,?_⟩
  intro r f
  rw [← example_probability r]
  exact (probability_return feedback _ _ identity_trusted identity_trusted r 0 0 f).symm

theorem example_witness_nonnegative : 0 ≤ statistic feedback (fun h => h) (fun h => h) WitnessModel.witness :=
  witness_nonnegative feedback _ _ identity_trusted identity_trusted

end SixBirdsQGGR.Process.Feedback.Controls
