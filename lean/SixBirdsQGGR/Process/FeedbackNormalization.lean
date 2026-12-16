import SixBirdsQGGR.Process.FeedbackOrders

/-! Complete physical feedback laws retain every lab/final outcome. Their
normalization is proved by chronological trace preservation, not by summing
different report-frozen process matrices as if they were one process. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.Feedback
open LocalOperation UnitaryPorts

theorem frame_action_sum {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    [DecidableEq I] [DecidableEq J] (U : Frame I J) (X : A → CMatrix I I) :
    U.action (∑ a,X a)=∑ a,U.action (X a) := by
  simp only [Frame.action,Matrix.mul_sum,Matrix.sum_mul]

theorem history_trace {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (h : History I O) (hc : h.complete) (X : CMatrix I I) :
    Matrix.trace (h.output X)=Matrix.trace X := trace_krausMap h.operator hc X

theorem memory_forget_output {I O M A : Type}
    [Fintype I] [Fintype O] [Fintype M] [Fintype A]
    [DecidableEq I] [DecidableEq O] [DecidableEq M]
    (hs : A → History I O) (X : CMatrix (I×M) (I×M)) :
    (AssignedPorts.withMemory (forget hs)).output X=
      ∑ a,(AssignedPorts.withMemory (hs a)).output X := by
  ext ⟨o,e⟩ ⟨p,f⟩
  simp only [AssignedPorts.memory_output_entry,forget_output,Matrix.sum_apply]

theorem lift_forget_output {I O M PI PO A : Type}
    [Fintype I] [Fintype O] [Fintype M] [Fintype PI] [Fintype PO] [Fintype A]
    [DecidableEq I] [DecidableEq O] [DecidableEq M] [DecidableEq PI] [DecidableEq PO]
    (pin : Frame PI (I×M)) (pout : Frame PO (O×M)) (hs : A → History I O)
    (X : CMatrix PI PI) : (physicalLift pin pout (forget hs)).output X=
      ∑ a,(physicalLift pin pout (hs a)).output X := by
  apply action_injective pout
  rw [lift_return,frame_action_sum]
  simp only [lift_return,memory_forget_output]

theorem physical_instrument_trace {M PI PO : Type}
    [Fintype M] [Fintype PI] [Fintype PO]
    [DecidableEq M] [DecidableEq PI] [DecidableEq PO]
    (pin : Frame PI (Qubit×M)) (pout : Frame PO (Qubit×M))
    (r : LocalFrame.Setting) (X : CMatrix PI PI) :
    (∑ a:Qubit,Matrix.trace ((physicalLift pin pout (frameReports r a)).output X))=Matrix.trace X := by
  rw [← Matrix.trace_sum,← lift_forget_output]
  exact history_trace _ (lift_complete pin pout _ (frame_complete r)) X

theorem actual_instrument_trace {M PI PO : Type}
    [Fintype M] [Fintype PI] [Fintype PO]
    [DecidableEq M] [DecidableEq PI] [DecidableEq PO]
    (pin : Frame PI (Qubit×M)) (pout : Frame PO (Qubit×M))
    (device : History Qubit Qubit → History PI PO) (ht : DeclaredTrusted pin pout device)
    (r : LocalFrame.Setting) (X : CMatrix PI PI) :
    (∑ a:Qubit,Matrix.trace ((device (frameReports r a)).output X))=Matrix.trace X := by
  simp only [ht r]
  exact physical_instrument_trace pin pout r X

variable {A₀ A₁ B₀ B₁ F E D : Type}
  [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁] [Fintype F] [Fintype E] [Fintype D]
  [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁] [DecidableEq F]
  [DecidableEq E] [DecidableEq D]
  (C : Context A₀ A₁ B₀ B₁ F E D)
  (da : History Qubit Qubit → History A₀ A₁) (db : History Qubit Qubit → History B₀ B₁)

theorem final_effect_sum (t : LocalFrame.Setting) :
    (∑ f:Qubit,C.finalPort.symm.action (LocalFrame.finalEffect t f))=1 := by
  rw [← frame_action_sum,LocalFrame.final_complete]
  simp only [Frame.action,Matrix.mul_one]
  exact C.finalPort.symm.right_inverse

theorem probability_forget_final (r : ProductFrame.Settings) (a b : Qubit) :
    (∑ f:Qubit,probability C da db r a b f)=
      Matrix.trace (output C a b (da (frameReports r.1 a)) (db (frameReports r.2.1 b))) := by
  simp only [probability,← Matrix.trace_sum,← Matrix.sum_mul]
  rw [final_effect_sum,Matrix.one_mul]

theorem link_trace (a : Qubit) (X : CMatrix A₁ A₁) :
    Matrix.trace ((C.link a).output X)=Matrix.trace X := history_trace _ (C.link_complete a) X

theorem last_trace (a b : Qubit) (X : CMatrix B₁ B₁) :
    Matrix.trace ((C.last a b).output X)=Matrix.trace X := history_trace _ (C.last_complete a b) X

theorem probability_normalized (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) (r : ProductFrame.Settings) :
    (∑ a:Qubit,∑ b:Qubit,∑ f:Qubit,probability C da db r a b f)=1 := by
  simp only [probability_forget_final,output,last_trace]
  simp only [actual_instrument_trace C.bIn C.bOut db hb,link_trace,
    actual_instrument_trace C.aIn C.aOut da ha,C.source.trace_one]

theorem probability_nonnegative (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) (r : ProductFrame.Settings) (a b f : Qubit) :
    0 ≤ probability C da db r a b f := by
  rw [probability_return C da db ha hb]
  exact MeasurementReturn.probability_nonnegative _ _ _ _ _ (frozen_positive C a b)

theorem probability_law (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) (r : ProductFrame.Settings) (a b f : Qubit) :
    0 ≤ probability C da db r a b f ∧ probability C da db r a b f ≤ 1 := by
  have hp (p : Qubit×Qubit×Qubit) : 0 ≤ probability C da db r p.1 p.2.1 p.2.2 :=
    probability_nonnegative C da db ha hb r _ _ _
  refine ⟨hp (a,b,f),?_⟩
  have h := Finset.single_le_sum (s:=Finset.univ) (fun p _ => hp p) (Finset.mem_univ (a,b,f))
  simpa only [Fintype.sum_prod_type,probability_normalized C da db ha hb] using h

theorem ordered_probability_normalized (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) (reverse : Bool) (r : ProductFrame.Settings) :
    (∑ a:Qubit,∑ b:Qubit,∑ f:Qubit,orderedProbability C da db reverse r a b f)=1 := by
  cases reverse
  · exact probability_normalized C da db ha hb r
  · simp only [orderedProbability,if_true]
    rw [Finset.sum_comm]
    exact probability_normalized C da db ha hb (swapSettings r)

end SixBirdsQGGR.Process.Feedback
