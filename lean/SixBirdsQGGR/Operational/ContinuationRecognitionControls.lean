import SixBirdsQGGR.Operational.ContinuationRecognition
import SixBirdsQGGR.Process.ContinuationImageTotal
import SixBirdsQGGR.Foundation.BasisStates

/-! Recognition controls: selected versus complete, forbidden excess trace,
zero and one-sector boundary, and the essential complex transpose. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments.Physical.RecognitionControls
open Process ContinuationImage FinalOperations

theorem zero_recognized : Recognized (0 : CMatrix Wire Wire) := by
  refine ⟨Matrix.PosSemidef.zero,WitnessModel.target,WitnessModel.target_normalized,
    WitnessModel.control,?_⟩
  have hz : discardFinal (0 : CMatrix Wire Wire)=0 := by ext i j; simp [discardFinal]
  rw [hz,sub_zero]
  exact discardFinal_positive _ (switch_positive _ _)

theorem zero_realized : ∃ s : State, matrix s=0 := (matrix_image_iff 0).mpr zero_recognized

theorem zero_not_complete : ¬ Continuation.Reachable (0 : CMatrix Wire Wire) := by
  intro h
  have ht := (recognized_trace_four_iff 0 zero_recognized).mp h
  norm_num at ht

theorem selected_recognized :
    Recognized (computationalInstrument.branch (0 : Qubit) WitnessModel.coherent) := by
  apply (recognized_iff_instrument _).mpr
  exact ⟨WitnessModel.target,WitnessModel.target_normalized,WitnessModel.control,
    computationalInstrument,(0 : Qubit),rfl⟩

theorem selected_not_complete :
    ¬ Continuation.Reachable (computationalInstrument.branch (0 : Qubit) WitnessModel.coherent) := by
  intro h
  have ht := (recognized_trace_four_iff _ selected_recognized).mp h
  rw [selected_trace_two] at ht
  norm_num at ht

theorem excess_positive : ((2 : ℝ) • WitnessModel.coherent).PosSemidef :=
  (switch_positive WitnessModel.target WitnessModel.control).smul (by norm_num)

theorem excess_not_recognized : ¬ Recognized ((2 : ℝ) • WitnessModel.coherent) := by
  intro h
  have ht := (recognized_trace_bound _ h).2
  rw [Matrix.trace_smul,WitnessModel.coherent_trace] at ht
  norm_num [Complex.real_smul] at ht

theorem endpoint_zero_column (ψ : Qubit → ℂ) (l : Lab) (f : Qubit) :
    seedAmplitude ψ (Density.basis (0 : Qubit)) l (f,1)=0 := by
  simp [seedAmplitude,rootControl,Density.basis,Density.pure,Matrix.vecMulVec,Pi.single_apply]

def complexD : CMatrix Qubit (Qubit×Unit) := fun h p =>
  if p.1=0 then if h=0 then 1/2 else Complex.I/2 else 0

theorem complex_effect_entry :
    (∑ g : Unit, (PurificationBranch.operators complexD g)ᴴ *
      PurificationBranch.operators complexD g) (0 : Qubit) (1 : Qubit)=Complex.I/4 := by
  norm_num [PurificationBranch.operators,complexD,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Fin.sum_univ_two,Complex.star_def,Complex.ext_iff]

theorem transpose_is_essential :
    (∑ g : Unit, (PurificationBranch.operators complexD g)ᴴ *
      PurificationBranch.operators complexD g) ≠ complexD*complexDᴴ := by
  intro h
  have he := congrArg (fun M : CMatrix Qubit Qubit => M 0 1) h
  dsimp only at he
  rw [complex_effect_entry] at he
  norm_num [complexD,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Fin.sum_univ_two,Complex.star_def,map_ofNat,Complex.ext_iff] at he

end SixBirdsQGGR.Operational.Experiments.Physical.RecognitionControls
