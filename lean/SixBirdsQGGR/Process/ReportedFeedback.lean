import SixBirdsQGGR.Foundation.PublicRecord
import SixBirdsQGGR.Process.CombMeasureControls
import SixBirdsQGGR.Process.MeasurementProbability

/-! Actual report-dependent causal control using the trusted LocalFrame
instruments. An undeclared extra report wire is detected by nonselective
setting dependence; every selected probability still comes from CP maps. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.ReportedFeedback
open LocalOperation

def basis (a : Qubit) : CMatrix Qubit Qubit := Matrix.single a a 1

def resetOperator (a i : Qubit) : CMatrix Qubit Qubit := Matrix.single a i 1

def reset (a : Qubit) : History Qubit Qubit := ofFamily (resetOperator a)

theorem reset_complete (a : Qubit) : (reset a).complete := by
  change (reset a).effect=1
  rw [reset,ofFamily_effect]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [resetOperator,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.single_apply,Fin.sum_univ_two,Matrix.one_apply]

theorem reset_output (a : Qubit) (X : CMatrix Qubit Qubit) :
    (reset a).output X=Matrix.trace X • basis a := by
  rw [reset,ofFamily_output]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [resetOperator,basis,krausMap,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.single_apply,Fin.sum_univ_two,Matrix.trace,Matrix.smul_apply,smul_eq_mul]

theorem reset_trace (a : Qubit) (X : CMatrix Qubit Qubit) :
    Matrix.trace ((reset a).output X)=Matrix.trace X :=
  by
    rw [reset_output,Matrix.trace_smul]
    simp [basis]

def output (r s : LocalFrame.Setting) (a b : Qubit) (X : CMatrix Qubit Qubit) : CMatrix Qubit Qubit :=
  LocalFrame.operation s b ((reset a).output (LocalFrame.operation r a X))

def probability (r s : LocalFrame.Setting) (a b : Qubit) : ℂ :=
  Matrix.trace (output r s a b LocalOperation.Controls.zeroState)

theorem output_positive (r s : LocalFrame.Setting) (a b : Qubit)
    (X : CMatrix Qubit Qubit) (hX : X.PosSemidef) : (output r s a b X).PosSemidef := by
  exact krausMap_positive _ _ (krausMap_positive _ _ (krausMap_positive _ _ hX))

theorem probability_nonnegative (r s : LocalFrame.Setting) (a b : Qubit) :
    0≤probability r s a b :=
  (output_positive r s a b _ LocalOperation.Controls.zero_positive).trace_nonneg

theorem complete_trace (r s : LocalFrame.Setting) (X : CMatrix Qubit Qubit) :
    (∑ a:Qubit,∑ b:Qubit,Matrix.trace (output r s a b X))=Matrix.trace X := by
  simp only [output,← Matrix.trace_sum,LocalFrame.operation_total_trace,reset_trace]

theorem probability_normalized (r s : LocalFrame.Setting) :
    (∑ a:Qubit,∑ b:Qubit,probability r s a b)=1 := by
  simp only [probability]
  rw [complete_trace,LocalOperation.Controls.zero_trace]

theorem probability_bound (r s : LocalFrame.Setting) (a b : Qubit) : probability r s a b≤1 := by
  have hp (p : Qubit×Qubit) : 0≤probability r s p.1 p.2 := probability_nonnegative r s p.1 p.2
  have h := Finset.single_le_sum (s:=Finset.univ) (fun p _ => hp p) (Finset.mem_univ (a,b))
  simpa only [Fintype.sum_prod_type,probability_normalized] using h

def marginal (r : LocalFrame.Setting) : ℂ := ∑ a:Qubit,probability r 0 a 0

set_option maxHeartbeats 0

theorem marginal_zero : marginal 0=1/4 := by
  norm_num [marginal,probability,output,reset_output,LocalFrame.operation,krausMap,
    LocalFrame.instrumentKraus,LocalFrame.rowKraus,LocalFrame.branch,LocalFrame.projector,
    LocalFrame.weight,LocalFrame.vector,LocalFrame.coordinate,LocalOperation.Controls.zeroState,
    basis,Matrix.trace,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.single_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem marginal_two : marginal 2=0 := by
  norm_num [marginal,probability,output,reset_output,LocalFrame.operation,krausMap,
    LocalFrame.instrumentKraus,LocalFrame.rowKraus,LocalFrame.branch,LocalFrame.projector,
    LocalFrame.weight,LocalFrame.vector,LocalFrame.coordinate,LocalOperation.Controls.zeroState,
    basis,Matrix.trace,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.single_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem marginals_differ : marginal 0≠marginal 2 := by rw [marginal_zero,marginal_two]; norm_num

/-- Any bare process matrix sees the same nonselective A map in all settings. -/
theorem bare_marginal_same (W : CMatrix Wire Wire) (r t : LocalFrame.Setting)
    (N : Choi) (F : CMatrix Final Final) :
    (∑ a:Qubit,bornFinal (LocalFrame.instrument r a) N F W)=
      ∑ a:Qubit,bornFinal (LocalFrame.instrument t a) N F W := by
  rw [← MeasurementReturn.born_sum_left,← MeasurementReturn.born_sum_left,
    LocalFrame.instrument_total,LocalFrame.instrument_total]

theorem no_bare_process : ¬∃ W : CMatrix Wire Wire,∀ r a b,
    bornFinal (LocalFrame.instrument r a) (LocalFrame.instrument 0 b) 1 W=probability r 0 a b := by
  rintro ⟨W,hW⟩
  have h := bare_marginal_same W 0 2 (LocalFrame.instrument 0 0) 1
  simp_rw [hW] at h
  exact marginals_differ h

/-- No positivity or causal-order premise was used in the impossibility. -/
theorem no_ordered_process : ¬∃ W : CMatrix Wire Wire,W.PosSemidef ∧
    (OrderedAB W ∨ OrderedBA W) ∧ Matrix.trace W=4 ∧
    ∀ r a b,bornFinal (LocalFrame.instrument r a) (LocalFrame.instrument 0 b) 1 W=probability r 0 a b := by
  rintro ⟨W,_,_,_,hW⟩
  exact no_bare_process ⟨W,hW⟩

end SixBirdsQGGR.Process.ReportedFeedback
