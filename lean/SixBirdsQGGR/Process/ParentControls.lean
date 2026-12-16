import SixBirdsQGGR.Process.Parents
import SixBirdsQGGR.Process.ConditionalSlices

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Parents

def inputZeroTrace (W : CMatrix Wire Wire) : ℂ :=
  ∑ i : Wire, if i.1 = 0 then W i i else 0

theorem branch_input_zero_trace (ψ : Qubit → ℂ) :
    inputZeroTrace (branch ψ 0) = 4 * (ψ 0 * star (ψ 0)) := by
  simp [inputZeroTrace, branch, switch_entry, sectorDensity, amplitude, gamma,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem target_zero_block_trace : inputZeroTrace (qQ targetZero 0) = 4 := by
  rw [targetZero, qQ_point]
  simp [halfData, branch_input_zero_trace, basisTarget]

theorem target_one_block_trace : inputZeroTrace (qQ targetOne 0) = 0 := by
  rw [targetOne, qQ_point]
  simp [halfData, branch_input_zero_trace, basisTarget]

theorem weighted_sector_trace : Matrix.trace (sectorBlock weightThird.val 0) = 4/3 := by
  change Matrix.trace (sectorBlock (switch (basisTarget 0)
    (diagonalMix (1/3) (by norm_num) (by norm_num)).matrix) 0) = _
  rw [sectorBlock_switch, Matrix.trace_smul, branch_trace _ (basisTarget_normalized 0)]
  norm_num [diagonalMix_diag]

theorem conditional_sector_trace : Matrix.trace (qQ weightThird 0) = 4 := by
  rw [weightThird, qQ_point]
  exact branch_trace _ (basisTarget_normalized 0) _

theorem weighted_is_not_conditional : sectorBlock weightThird.val 0 ≠ qQ weightThird 0 := by
  intro h
  have ht := congrArg Matrix.trace h
  rw [weighted_sector_trace, conditional_sector_trace] at ht
  norm_num at ht

def boundaryProcess : CMatrix Wire Wire := switch (basisTarget 0) (sectorDensity 0).matrix

theorem absent_weight : sectorWeight boundaryProcess 1 = 0 := by
  rw [boundaryProcess, sectorWeight_switch _ (basisTarget_normalized 0)]
  simp [sectorDensity]

theorem absent_conditional : conditionalComb boundaryProcess 1 = 0 :=
  conditionalComb_zero_weight _ _ absent_weight

theorem absent_is_not_a_normalized_branch :
    conditionalComb boundaryProcess 1 ≠ branch (basisTarget 0) 1 := by
  intro h
  have ht := congrArg Matrix.trace h
  rw [absent_conditional, branch_trace _ (basisTarget_normalized 0)] at ht
  norm_num at ht

theorem boundary_not_in_positive_carrier : ¬ ∃ W : Nominal, W.val = boundaryProcess := by
  rintro ⟨W, hW⟩
  let d := sourceData W
  have hn := d.nonzero 1
  have he : sectorWeight W.val 1 = d.control.matrix 1 1 := by
    rw [sourceData_matrix]
    exact sectorWeight_switch _ d.normalized _ _
  rw [hW, absent_weight] at he
  exact hn he.symm

theorem quantum_reset_has_half_weights (W : Nominal) :
    qG (quantumSection.reconstruct W) 0 = 1/2 := by
  change qG (halfData _ _).point 0 = _
  rw [qG_point]
  norm_num [halfData, diagonalMix_diag]

theorem quantum_reset_does_not_retain_geometry :
    qG (quantumSection.reconstruct weightThird) ≠ qG weightThird := by
  intro h
  have he := congrFun h 0
  rw [quantum_reset_has_half_weights] at he
  norm_num [weightThird, qG_point, weightedData, diagonalMix_diag] at he

theorem geometry_reset_does_not_retain_quantum :
    qQ (geometrySection.reconstruct targetOne) ≠ qQ targetOne := by
  have hm : (geometrySection.reconstruct targetOne).val = targetZero.val := by
    rw [Packages.ReachedSection.reconstruct, geometry_section_matrix]
    change switch (basisTarget 0) _ = switch (basisTarget 0) _
    congr 1
    ext a b
    by_cases h : a = b <;>
      simp [targetOne, qG_point, halfData, diagonalMix, Density.mix,
        sectorDensity, Matrix.diagonal_apply, Complex.real_smul, h]
  have hpoint : geometrySection.reconstruct targetOne = targetZero := Subtype.ext hm
  rw [hpoint]
  exact target_split_different_quantum

end SixBirdsQGGR.Process.Parents
