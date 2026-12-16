import SixBirdsQGGR.Process.Choi
import SixBirdsQGGR.Process.CausalDecomposition
import SixBirdsQGGR.Process.SwitchControls

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Controls

/-- A genuinely complex unitary, making the source CJ transpose observable. -/
def phaseGate : CMatrix Qubit Qubit := Matrix.diagonal (fun a => if a = 0 then 1 else Complex.I)
def phaseKraus : Unit → CMatrix Qubit Qubit := fun _ => phaseGate

theorem phase_complete : (∑ r, (phaseKraus r).conjTranspose * phaseKraus r) = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [phaseKraus,phaseGate,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two]

def phaseChoi : Choi := sourceChoi phaseKraus

theorem phaseChoi_positive : phaseChoi.PosSemidef := sourceChoi_positive _
theorem phaseChoi_tp : ChoiTP phaseChoi := sourceChoi_qubit_tp _ phase_complete

theorem actual_CJ_phase : phaseChoi (0,0) (1,1) = Complex.I := by
  norm_num [phaseChoi,sourceChoi_entry,phaseKraus,phaseGate]

theorem actual_CJ_transpose_phase : phaseChoi.transpose (0,0) (1,1) = -Complex.I := by
  norm_num [Matrix.transpose_apply,phaseChoi,sourceChoi_entry,phaseKraus,phaseGate]

theorem source_transpose_matters : phaseChoi.transpose ≠ phaseChoi := by
  intro h
  have he := congrFun (congrFun h (0,0)) (1,1)
  rw [actual_CJ_phase,actual_CJ_transpose_phase] at he
  norm_num [Complex.ext_iff] at he

theorem phase_born_one : born phaseChoi phaseChoi (switch complexTarget coherentControl.matrix) = 1 :=
  born_switch_normalized _ complexTarget_normalized _ _ _ phaseChoi_tp phaseChoi_tp

theorem normalized_choi_wrong_scale :
    born ((1/2 : ℂ) • phaseChoi) phaseChoi (switch complexTarget coherentControl.matrix) = 1/2 := by
  rw [born_smul_left,phase_born_one,mul_one]

theorem zero_choi_not_tp : ¬ ChoiTP (0 : Choi) := by
  intro h
  have he := h 0 0
  change (∑ _ : Qubit, (0 : ℂ)) = 1 at he
  norm_num at he

theorem zero_choi_born_zero (W : CMatrix Wire Wire) : born 0 phaseChoi W = 0 := by
  have he := born_smul_left 0 phaseChoi phaseChoi W
  simpa using he

theorem actual_final_replacement_scale :
    wireF (Matrix.single abIndex abIndex 1) abIndex abIndex = 1/4 := by
  norm_num [wireF,attach,Matrix.single_apply,abIndex,Fin.sum_univ_two]
  decide +kernel

/-- PSD and trace alone do not impose a lawful process normalization. -/
def badVector (i : Wire) : ℂ := if i = abIndex then 2 else 0
def badProcess : CMatrix Wire Wire := Matrix.vecMulVec badVector (star badVector)

theorem badProcess_positive : badProcess.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _

theorem badProcess_trace_four : Matrix.trace badProcess = 4 := by
  norm_num [badProcess,Matrix.trace_vecMulVec,dotProduct,badVector,apply_ite]

theorem badProcess_replacement_failure :
    wireB (wireF badProcess) abIndex abIndex -
      wireAO (wireB (wireF badProcess)) abIndex abIndex = 1/8 := by
  norm_num [badProcess,badVector,wireB,wireF,wireAO,attach,Matrix.vecMulVec,
    abIndex,Fin.sum_univ_two,Prod.ext_iff,apply_ite]

theorem badProcess_not_full_constraints : ¬ FullConstraints badProcess := by
  intro h
  have he := h.1
  have hz : wireB (wireF badProcess) - wireAO (wireB (wireF badProcess)) = 0 :=
    sub_eq_self.mp he
  have hz' := congrFun (congrFun hz abIndex) abIndex
  change wireB (wireF badProcess) abIndex abIndex -
    wireAO (wireB (wireF badProcess)) abIndex abIndex = 0 at hz'
  rw [badProcess_replacement_failure] at hz'
  norm_num at hz'

end SixBirdsQGGR.Process.Controls
