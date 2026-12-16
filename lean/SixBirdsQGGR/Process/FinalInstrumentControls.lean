import SixBirdsQGGR.Process.Continuation
import SixBirdsQGGR.Process.WitnessModel

/-! The selected computational branch is a genuine positive instrument branch,
but its trace is two rather than the normalized process trace four. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.FinalOperations

theorem sector_apply (W : CMatrix Wire Wire) (c : Qubit) :
    apply (fun _ : Unit => sectorEffect c) W = sectorBlock W c := by
  ext i j
  rcases i with ⟨a,b,d,e,t,g⟩
  rcases j with ⟨h,k,l,m,u,v⟩
  simp only [apply,krausMap,Fintype.sum_unique,sectorEffect,
    Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,
    block]
  by_cases hi : g=c <;> by_cases hj : v=c <;>
    simp [block,finalIndex,labIndex,attach,sectorBlock,hi,hj]

theorem sector_kraus_complete :
    (∑ c : Qubit, (sectorEffect c).conjTranspose * sectorEffect c) = 1 := by
  have he (c : Qubit) : (sectorEffect c).conjTranspose * sectorEffect c = sectorEffect c := by
    ext ⟨t,a⟩ ⟨u,b⟩
    fin_cases c <;> fin_cases a <;> fin_cases b <;>
      simp [sectorEffect,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply]
  simp_rw [he]
  exact sectorEffects_complete

def computationalInstrument : Instrument where
  reports := 2
  noise := 1
  operator c _ := sectorEffect c
  complete := by simpa using sector_kraus_complete

theorem computational_branch (W : CMatrix Wire Wire) (c : Qubit) :
    computationalInstrument.branch c W = sectorBlock W c := by
  have he : computationalInstrument.branch c W = apply (fun _ : Unit => sectorEffect c) W := by
    ext i j
    simp [Instrument.branch,computationalInstrument,apply,krausMap]
  exact he.trans (sector_apply W c)

theorem computational_total (W : CMatrix Wire Wire) :
    computationalInstrument.total W = dephase W := by
  rw [← Instrument.forget]
  simp_rw [computational_branch]
  change (∑ c : Qubit, sectorBlock W c) = dephase W
  ext ⟨a,b,c,d,t,g⟩ ⟨e,f,h,k,u,v⟩
  fin_cases g <;> fin_cases v <;>
    simp [Fin.sum_univ_two,sectorBlock,dephase]

theorem selected_trace_two : Matrix.trace (computationalInstrument.branch (0 : Qubit) WitnessModel.coherent) = 2 := by
  rw [computational_branch,WitnessModel.coherent,sectorBlock_switch,Matrix.trace_smul,
    branch_trace _ WitnessModel.target_normalized,WitnessModel.control_entry]
  norm_num

theorem selected_not_normalized : ¬ ProjectorValid (computationalInstrument.branch (0 : Qubit) WitnessModel.coherent) := by
  intro h
  have ht := h.2.1
  rw [selected_trace_two] at ht
  norm_num at ht

theorem forgetting_changes_input : computationalInstrument.total WitnessModel.coherent ≠ WitnessModel.coherent := by
  rw [computational_total]
  intro h
  have he := congrArg WitnessModel.readout h
  change WitnessModel.readout WitnessModel.classical = WitnessModel.readout WitnessModel.coherent at he
  rw [WitnessModel.classical_value,WitnessModel.coherent_value] at he
  norm_num at he

end SixBirdsQGGR.Process.FinalOperations
