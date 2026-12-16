import SixBirdsQGGR.Process.RecombinationReadout

/-!
Full matrix-parent counterpairs on the actual complete-Final-channel closure.
The compared parents are exactly Process.conditionalComb and sectorWeight.
The final H channel is the existing complete channel, not arbitrary process
conjugation. Contextual queried readouts are not identified with these parents.
-/

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
universe ua ub uc va vb vc

namespace SixBirdsQGGR.Dynamics.TrackBFullMatrixParents
open Process Process.FinalOperations Process.Recombination

/-- The control matrix within a fixed final-target block. -/
def targetBlock (X : CMatrix Final Final) (t : Qubit) : CMatrix Qubit Qubit :=
  fun c d => X (t,c) (t,d)

/-- A diagonal laboratory block with its final target fixed. -/
def flagBlock (W : CMatrix Wire Wire) (l : Lab) (t : Qubit) :
    CMatrix Qubit Qubit :=
  fun c d => W (attach l (t,c)) (attach l (t,d))

/-- Ordinary partial trace over the four laboratory wires and final target.
It has trace four on the represented normalized process family. -/
def controlMarginal (W : CMatrix Wire Wire) : CMatrix Qubit Qubit :=
  ∑ l : Lab, ∑ t : Qubit, flagBlock W l t

theorem controlMarginal_diagonal (W : CMatrix Wire Wire) (c : Qubit) :
    controlMarginal W c c = Matrix.trace (sectorBlock W c) := by
  simp [controlMarginal, flagBlock, Matrix.sum_apply, Matrix.trace,
    Matrix.diag_apply, sectorBlock, Fintype.sum_prod_type, attach]

theorem sectorWeight_eq_marginal (W : CMatrix Wire Wire) (c : Qubit) :
    sectorWeight W c = controlMarginal W c c / 4 := by
  rw [sectorWeight, controlMarginal_diagonal]

/-- Tensor-identity locality on every final matrix, without positivity premises. -/
theorem targetBlock_finalH (X : CMatrix Final Final) (t : Qubit) :
    targetBlock (finalH * X * finalH.conjTranspose) t =
      hadamard * targetBlock X t * hadamard.conjTranspose := by
  ext c d
  fin_cases t <;> fin_cases c <;> fin_cases d <;>
    simp [targetBlock, finalH, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

theorem flagBlock_update (W : CMatrix Wire Wire) (l : Lab) (t : Qubit) :
    flagBlock (update W) l t =
      hadamard * flagBlock W l t * hadamard.conjTranspose := by
  ext c d
  change update W (attach l (t,c)) (attach l (t,d)) =
    (hadamard * targetBlock (block W l l) t * hadamard.conjTranspose) c d
  rw [update_entry]
  exact congrFun (congrFun (targetBlock_finalH (block W l l) t) c) d

/-- The ordinary marginal transforms by the actual control H channel. -/
theorem controlMarginal_update (W : CMatrix Wire Wire) :
    controlMarginal (update W) =
      hadamard * controlMarginal W * hadamard.conjTranspose := by
  unfold controlMarginal
  calc
    (∑ l : Lab, ∑ t : Qubit, flagBlock (update W) l t) =
        ∑ l : Lab, ∑ t : Qubit,
          hadamard * flagBlock W l t * hadamard.conjTranspose := by
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro t _
      exact flagBlock_update W l t
    _ = hadamard * (∑ l : Lab, ∑ t : Qubit, flagBlock W l t) *
        hadamard.conjTranspose := by
      simp only [Finset.mul_sum, Finset.sum_mul]

theorem controlMarginal_dephase (W : CMatrix Wire Wire) :
    controlMarginal (dephase W) =
      Matrix.diagonal (fun c => controlMarginal W c c) := by
  ext c d
  by_cases h : c = d
  · subst d
    simp [controlMarginal, flagBlock, Matrix.sum_apply, dephase, attach]
  · simp [controlMarginal, flagBlock, Matrix.sum_apply, dephase, attach,
      Matrix.diagonal_apply, h]

/-- This is the ordinary global marginal, rather than an identity-lab tester.
Its off-diagonal entries are 1/2 and its diagonal entries are 2. -/
theorem coherent_controlMarginal :
    controlMarginal WitnessModel.coherent =
      fun c d => if c = d then (2 : ℂ) else 1/2 := by
  ext c d
  fin_cases c <;> fin_cases d <;>
    norm_num [controlMarginal, flagBlock, Matrix.sum_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, WitnessModel.coherent,
      switch_entry, amplitude, gamma, WitnessModel.target,
      WitnessModel.control_entry, attach]

theorem classical_controlMarginal :
    controlMarginal WitnessModel.classical =
      Matrix.diagonal (fun _ : Qubit => (2 : ℂ)) := by
  rw [WitnessModel.classical, controlMarginal_dephase, coherent_controlMarginal]
  simp

theorem sectorWeight_dephase (W : CMatrix Wire Wire) :
    sectorWeight (dephase W) = sectorWeight W := by
  funext c
  unfold sectorWeight
  rw [sector_block_dephase]

/-- Exact preservation includes the original zero-weight branch convention. -/
theorem conditionalComb_dephase (W : CMatrix Wire Wire) :
    conditionalComb (dephase W) = conditionalComb W := by
  funext c
  simp only [conditionalComb, sectorWeight_dephase, sector_block_dephase]

theorem initial_geometry_equal :
    sectorWeight WitnessModel.coherent = sectorWeight WitnessModel.classical :=
  (sectorWeight_dephase WitnessModel.coherent).symm

theorem initial_quantum_equal :
    conditionalComb WitnessModel.coherent = conditionalComb WitnessModel.classical :=
  (conditionalComb_dephase WitnessModel.coherent).symm

theorem coherent_future_sectorWeight :
    sectorWeight (update WitnessModel.coherent) 0 = (5/8 : ℂ) := by
  rw [sectorWeight_eq_marginal, controlMarginal_update, hadamard_zero_entry,
    coherent_controlMarginal]
  norm_num

theorem classical_future_sectorWeight :
    sectorWeight (update WitnessModel.classical) 0 = (1/2 : ℂ) := by
  rw [sectorWeight_eq_marginal, controlMarginal_update, hadamard_zero_entry,
    classical_controlMarginal]
  norm_num [Matrix.diagonal_apply]

def zeroLab : Lab := (0,0,0,0)

def zeroIndex : Wire := attach zeroLab (0,0)

theorem update_zero_entry (W : CMatrix Wire Wire) :
    update W zeroIndex zeroIndex =
      (flagBlock W zeroLab 0 0 0 + flagBlock W zeroLab 0 0 1 +
        flagBlock W zeroLab 0 1 0 + flagBlock W zeroLab 0 1 1) / 2 := by
  change flagBlock (update W) zeroLab 0 0 0 = _
  rw [flagBlock_update, hadamard_zero_entry]

theorem coherent_future_zero_entry :
    update WitnessModel.coherent zeroIndex zeroIndex = 1 := by
  rw [update_zero_entry]
  norm_num [flagBlock, zeroLab, WitnessModel.coherent, switch_entry,
    amplitude, gamma, WitnessModel.target, WitnessModel.control_entry, attach]

theorem classical_future_zero_entry :
    update WitnessModel.classical zeroIndex zeroIndex = (1/2 : ℂ) := by
  rw [update_zero_entry]
  norm_num [flagBlock, zeroLab, WitnessModel.classical, WitnessModel.coherent,
    dephase, switch_entry, amplitude, gamma, WitnessModel.target,
    WitnessModel.control_entry, attach]

theorem coherent_future_conditional_entry :
    conditionalComb (update WitnessModel.coherent) 0 zeroIndex zeroIndex =
      (8/5 : ℂ) := by
  have hz : sectorBlock (update WitnessModel.coherent) 0 zeroIndex zeroIndex = 1 := by
    change (if (0 : Qubit) = 0 ∧ (0 : Qubit) = 0 then
      update WitnessModel.coherent zeroIndex zeroIndex else 0) = 1
    rw [if_pos ⟨rfl,rfl⟩, coherent_future_zero_entry]
  rw [conditionalComb, coherent_future_sectorWeight,
    if_neg (by norm_num : (5/8 : ℂ) ≠ 0)]
  change (5/8 : ℂ)⁻¹ * sectorBlock (update WitnessModel.coherent) 0
    zeroIndex zeroIndex = 8/5
  rw [hz]
  norm_num

theorem classical_future_conditional_entry :
    conditionalComb (update WitnessModel.classical) 0 zeroIndex zeroIndex = 1 := by
  have hz : sectorBlock (update WitnessModel.classical) 0 zeroIndex zeroIndex =
      (1/2 : ℂ) := by
    change (if (0 : Qubit) = 0 ∧ (0 : Qubit) = 0 then
      update WitnessModel.classical zeroIndex zeroIndex else 0) = 1/2
    rw [if_pos ⟨rfl,rfl⟩, classical_future_zero_entry]
  rw [conditionalComb, classical_future_sectorWeight,
    if_neg (by norm_num : (1/2 : ℂ) ≠ 0)]
  change (1/2 : ℂ)⁻¹ * sectorBlock (update WitnessModel.classical) 0
    zeroIndex zeroIndex = 1
  rw [hz]
  norm_num

theorem future_geometry_ne :
    sectorWeight (update WitnessModel.coherent) ≠
      sectorWeight (update WitnessModel.classical) := by
  intro h
  have he := congrFun h 0
  rw [coherent_future_sectorWeight, classical_future_sectorWeight] at he
  norm_num at he

theorem future_quantum_ne :
    conditionalComb (update WitnessModel.coherent) ≠
      conditionalComb (update WitnessModel.classical) := by
  intro h
  have he := congrArg (fun q : Qubit → CMatrix Wire Wire =>
    q 0 zeroIndex zeroIndex) h
  change conditionalComb (update WitnessModel.coherent) 0 zeroIndex zeroIndex =
    conditionalComb (update WitnessModel.classical) 0 zeroIndex zeroIndex at he
  rw [coherent_future_conditional_entry, classical_future_conditional_entry] at he
  norm_num at he

/-- Membership is generated by normalized preparations and complete words. -/
theorem actual_pair_reachable :
    Continuation.Reachable WitnessModel.coherent ∧
    Continuation.Reachable WitnessModel.classical ∧
    Continuation.Reachable (update WitnessModel.coherent) ∧
    Continuation.Reachable (update WitnessModel.classical) :=
  ⟨coherent_reachable, classical_reachable,
    update_reachable _ coherent_reachable, update_reachable _ classical_reachable⟩

theorem actual_pair_projector_valid :
    ProjectorValid WitnessModel.coherent ∧
    ProjectorValid WitnessModel.classical ∧
    ProjectorValid (update WitnessModel.coherent) ∧
    ProjectorValid (update WitnessModel.classical) :=
  ⟨Continuation.reachable_projector_valid _ coherent_reachable,
    Continuation.reachable_projector_valid _ classical_reachable,
    Continuation.reachable_projector_valid _ (update_reachable _ coherent_reachable),
    Continuation.reachable_projector_valid _ (update_reachable _ classical_reachable)⟩

/-- Every original shared-ancilla/laboratory index universe is retained. -/
theorem actual_pair_probability_valid :
    ProbabilityValid.{ua,ub,uc,va,vb,vc} WitnessModel.coherent ∧
    ProbabilityValid.{ua,ub,uc,va,vb,vc} WitnessModel.classical ∧
    ProbabilityValid.{ua,ub,uc,va,vb,vc} (update WitnessModel.coherent) ∧
    ProbabilityValid.{ua,ub,uc,va,vb,vc} (update WitnessModel.classical) :=
  ⟨Continuation.reachable_probability_valid _ coherent_reachable,
    Continuation.reachable_probability_valid _ classical_reachable,
    Continuation.reachable_probability_valid _ (update_reachable _ coherent_reachable),
    Continuation.reachable_probability_valid _ (update_reachable _ classical_reachable)⟩

/-- Separate full matrix-quantum-parent witness under the actual lawful H. -/
theorem full_quantum_parent_witness :
    ∃ W V : CMatrix Wire Wire,
      Continuation.Reachable W ∧ Continuation.Reachable V ∧
      conditionalComb W = conditionalComb V ∧
      conditionalComb (update W) ≠ conditionalComb (update V) :=
  ⟨WitnessModel.coherent, WitnessModel.classical, coherent_reachable,
    classical_reachable, initial_quantum_equal, future_quantum_ne⟩

/-- Separate full matrix-geometry-parent witness; no shared-pair requirement
is imposed on the original two-parent criterion. -/
theorem full_geometry_parent_witness :
    ∃ W V : CMatrix Wire Wire,
      Continuation.Reachable W ∧ Continuation.Reachable V ∧
      sectorWeight W = sectorWeight V ∧
      sectorWeight (update W) ≠ sectorWeight (update V) :=
  ⟨WitnessModel.coherent, WitnessModel.classical, coherent_reachable,
    classical_reachable, initial_geometry_equal, future_geometry_ne⟩

end SixBirdsQGGR.Dynamics.TrackBFullMatrixParents

#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.controlMarginal_diagonal
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.sectorWeight_eq_marginal
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.targetBlock_finalH
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.flagBlock_update
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.controlMarginal_update
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.controlMarginal_dephase
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.coherent_controlMarginal
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.classical_controlMarginal
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.sectorWeight_dephase
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.conditionalComb_dephase
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.initial_geometry_equal
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.initial_quantum_equal
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.coherent_future_sectorWeight
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.classical_future_sectorWeight
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.update_zero_entry
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.coherent_future_zero_entry
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.classical_future_zero_entry
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.coherent_future_conditional_entry
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.classical_future_conditional_entry
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.future_geometry_ne
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.future_quantum_ne
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.actual_pair_reachable
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.actual_pair_projector_valid
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.actual_pair_probability_valid
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.full_quantum_parent_witness
#print axioms SixBirdsQGGR.Dynamics.TrackBFullMatrixParents.full_geometry_parent_witness
