import SixBirdsQGGR.Operational.LocalMemoryControls

/-! Scalar controls for actual hidden terminal discard and selected reports. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.LocalMemory.Controls
open Process

def plusPoint : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  fun p q => if p.2 = 0 ∧ q.2 = 0 then (1/2 : ℂ) else 0

theorem plus_trace_one : Matrix.trace plusPoint = 1 := by
  norm_num [plusPoint,Matrix.trace,Fintype.sum_prod_type]

theorem discarded_trace_one :
    Matrix.trace (krausMap (RectangularKraus.discard (μ := Qubit)) plusPoint) = 1 := by
  rw [trace_krausMap _ RectangularKraus.discard_complete]
  exact plus_trace_one

def coherentDiscard : CMatrix Qubit (Qubit × Qubit) :=
  ∑ m : Qubit, RectangularKraus.discard m

theorem coherent_discard_trace_two :
    Matrix.trace (coherentDiscard * plusPoint * coherentDiscard.conjTranspose) = 2 := by
  norm_num [coherentDiscard,plusPoint,RectangularKraus.discard,Matrix.trace,
    Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]

theorem selected_measurement_half :
    Matrix.trace (branch measured ⟨(0 : Fin 2),()⟩ plusPoint) = 1/2 := by
  simp [branch,operator,measured,plusPoint,alphabet,primitive_measure,measureOperator,hiddenFintype,
    input,output,reports,noise,memory,Leaves,Hidden,krausMap,RectangularKraus.discard,
    Matrix.trace,Fintype.sum_sigma,Fintype.sum_prod_type,Matrix.sum_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply] <;> norm_num

end SixBirdsQGGR.Operational.LocalMemory.Controls
