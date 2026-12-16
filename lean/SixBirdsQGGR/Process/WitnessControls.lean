import SixBirdsQGGR.Process.OrderedPairing
import SixBirdsQGGR.Process.WitnessModel
import SixBirdsQGGR.Process.Parents

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.WitnessModel

/-- Concrete instantiation remains conditional on the two actual dual PSDs.
The independent Fraction certificates are not assumed to be Lean imports. -/
theorem reference_cone_bound
    (ha : ((63/64 : ℂ) • (1 : CMatrix Wire Wire) - orderedProjectionAB projector).PosSemidef)
    (hb : ((63/64 : ℂ) • (1 : CMatrix Wire Wire) - orderedProjectionBA projector).PosSemidef)
    (X : CMatrix Wire Wire) (hX : CausalCone X) : 0 ≤ readout X :=
  causalCone_witness_bound projector (63/64) ha hb X hX

theorem reference_not_in_cone
    (ha : ((63/64 : ℂ) • (1 : CMatrix Wire Wire) - orderedProjectionAB projector).PosSemidef)
    (hb : ((63/64 : ℂ) • (1 : CMatrix Wire Wire) - orderedProjectionBA projector).PosSemidef) :
    ¬ CausalCone coherent := by
  intro h
  exact coherent_negative (reference_cone_bound ha hb coherent h)

theorem classical_in_cone : CausalCone classical := by
  refine ⟨(1/2 : ℂ) • branchAB target, (1/2 : ℂ) • branchBA target,
    (branchAB_positive target).smul (by norm_num [Complex.nonneg_iff]),
    orderedAB_smul _ _ (branchAB_ordered target),
    (branchBA_positive target).smul (by norm_num [Complex.nonneg_iff]),
    orderedBA_smul _ _ (branchBA_ordered target), ?_⟩
  rw [classical, coherent, dephase_branch_decomposition, control_entry, control_entry]

def phaseEncoding : CMatrix Qubit Qubit := Matrix.diagonal (fun a => if a = 0 then 1 else Complex.I)

theorem phaseEncoding_isometry : IsEncoding phaseEncoding := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [IsEncoding, phaseEncoding, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.ext_iff, map_ofNat]

def imaginaryControl : Density Qubit := control.encode phaseEncoding phaseEncoding_isometry

theorem imaginaryControl_entry (a b : Qubit) :
    imaginaryControl.matrix a b =
      (if a = 0 then 1 else Complex.I) * (1/2) * star (if b = 0 then 1 else Complex.I) := by
  fin_cases a <;> fin_cases b <;>
    norm_num [imaginaryControl, Density.encode, phaseEncoding, Matrix.mul_apply,
      Matrix.diagonal_apply, control_entry]

theorem imaginary_control_has_coherence : imaginaryControl.matrix 0 1 ≠ 0 := by
  norm_num [imaginaryControl_entry, Complex.ext_iff]

theorem imaginary_witness_value :
    readout (switch target imaginaryControl.matrix) = 31/16 := by
  unfold readout witness projector coherent
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, switch_trace _ target_normalized, Matrix.smul_mul,
    Matrix.trace_smul, switch_trace_pairing _ target_normalized]
  norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, control_entry,
    imaginaryControl_entry, map_mul, map_ofNat, Complex.ext_iff]

theorem imaginary_dephased_value :
    readout (dephase (switch target imaginaryControl.matrix)) = 31/16 := by
  rw [dephase_switch]
  unfold readout witness projector coherent
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul]
  change (63/64 : ℂ) * Matrix.trace (switch target (diagonalDensity imaginaryControl).matrix) - _ = _
  rw [switch_trace _ target_normalized, Matrix.smul_mul,
    Matrix.trace_smul, switch_trace_pairing _ target_normalized]
  norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, control_entry,
    diagonalControl, imaginaryControl_entry, map_mul, map_ofNat, Complex.ext_iff]

theorem imaginary_zero_gap :
    readout (switch target imaginaryControl.matrix) =
      readout (dephase (switch target imaginaryControl.matrix)) := by
  rw [imaginary_witness_value, imaginary_dephased_value]

theorem coherent_positive : coherent.PosSemidef := switch_positive target control

theorem witness_not_psd : ¬ witness.PosSemidef := by
  intro h
  exact coherent_negative (trace_psd_pairing witness coherent h coherent_positive)

theorem bound_is_not_for_all_psd : ¬ ∀ X : CMatrix Wire Wire, X.PosSemidef → 0 ≤ readout X := by
  intro h
  exact coherent_negative (h coherent coherent_positive)

theorem alpha_one_does_not_detect :
    Matrix.trace (((1 : CMatrix Wire Wire) - projector) * coherent) = 0 := by
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.one_mul, coherent_trace, projector,
    Matrix.smul_mul, Matrix.trace_smul, coherent_square_trace]
  norm_num

def referenceData : Parents.Data where
  target := target
  normalized := target_normalized
  control := control
  nonzero := by intro c; rw [control_entry]; norm_num

def dephasedData : Parents.Data where
  target := target
  normalized := target_normalized
  control := diagonalDensity control
  nonzero := by intro c; simp [diagonalDensity, diagonalControl, control_entry]

def nominalRefinement (W : Parents.Nominal) := dephase W.val
def nominalReadout (W : Parents.Nominal) := readout W.val

theorem reference_matrix : referenceData.point.val = coherent := rfl

theorem dephased_matrix : dephasedData.point.val = classical := by
  rw [classical, coherent, dephase_switch]
  rfl

theorem reference_same_parents :
    Parents.qQ referenceData.point = Parents.qQ dephasedData.point ∧
    Parents.qG referenceData.point = Parents.qG dephasedData.point := by
  constructor
  · funext c
    simp only [Parents.qQ_point, referenceData, dephasedData]
  · funext c
    simp only [Parents.qG_point, referenceData, dephasedData, diagonalDensity,
      diagonalControl, Matrix.diagonal_apply_eq]

theorem reference_same_refinement : nominalRefinement referenceData.point =
    nominalRefinement dephasedData.point := by
  rw [nominalRefinement, nominalRefinement, reference_matrix, dephased_matrix]
  exact equal_dephasing

theorem reference_nominal_values : nominalReadout referenceData.point = -(1/16 : ℂ) ∧
    nominalReadout dephasedData.point = 31/16 :=
  ⟨coherent_value, by simpa only [nominalReadout, dephased_matrix] using classical_value⟩

theorem nominal_refinement_split : Packages.SplitPair nominalRefinement nominalReadout := by
  refine ⟨referenceData.point, dephasedData.point, reference_same_refinement, ?_⟩
  rw [reference_nominal_values.1, reference_nominal_values.2]
  norm_num

theorem nominal_strict_observable :
    Packages.StrictObservable Parents.qQ Parents.qG nominalReadout := by
  rw [Packages.strict_iff_pair_split]
  refine ⟨referenceData.point, dephasedData.point, Prod.ext reference_same_parents.1
    reference_same_parents.2, ?_⟩
  rw [reference_nominal_values.1, reference_nominal_values.2]
  norm_num

end SixBirdsQGGR.Process.WitnessModel
