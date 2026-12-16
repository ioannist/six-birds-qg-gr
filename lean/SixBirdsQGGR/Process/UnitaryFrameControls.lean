import SixBirdsQGGR.Process.UnitaryWitness

/-! A genuinely mixing complex unitary frame is not a permutation of the
finite basis. Exact coherence and inverse tests exercise the new adapter. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.UnitaryPorts.FrameControls
open LocalOperation.Controls

def mix : CMatrix Qubit Qubit := fun i j => if i=j then 3/5 else 4*Complex.I/5

theorem mix_left_inverse : mix.conjTranspose*mix=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      Fin.sum_univ_two,map_ofNat,Complex.ext_iff]

theorem mix_right_inverse : mix*mix.conjTranspose=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      Fin.sum_univ_two,map_ofNat,Complex.ext_iff]

def frame : Frame Qubit Qubit := ⟨mix,mix_left_inverse,mix_right_inverse⟩

theorem mixed_diagonal : frame.action zeroState 0 0=9/25 := by
  norm_num [frame,Frame.action,mix,zeroState,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fin.sum_univ_two,map_ofNat,Complex.ext_iff]

theorem mixed_coherence : frame.action zeroState 0 1=-(12*Complex.I/25) := by
  norm_num [frame,Frame.action,mix,zeroState,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fin.sum_univ_two,map_ofNat,Complex.ext_iff]

theorem not_basis_reindex (e : Qubit ≃ Qubit) : frame.action zeroState≠zeroState.submatrix e e := by
  intro he
  have h := congrArg (fun X : CMatrix Qubit Qubit => X 0 0) he
  dsimp only at h
  rw [mixed_diagonal] at h
  by_cases h0 : e 0=0
  · norm_num [zeroState,Matrix.submatrix_apply,h0] at h
  · simp [zeroState,Matrix.submatrix_apply,Matrix.single,Ne.symm h0] at h

theorem mixed_not_original : frame.action zeroState≠zeroState := by
  simpa only [Equiv.coe_refl,Matrix.submatrix_id_id] using not_basis_reindex (Equiv.refl Qubit)

theorem mixed_inverse : frame.symm.action (frame.action zeroState)=zeroState := action_inverse _ _

end SixBirdsQGGR.Process.UnitaryPorts.FrameControls
