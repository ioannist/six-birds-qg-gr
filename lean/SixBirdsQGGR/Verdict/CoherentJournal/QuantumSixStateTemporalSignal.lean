import SixBirdsQGGR.Verdict.CoherentJournal.QuantumSixStateCore

/-! The positive temporal branch at the same Fin 6 represented point,
with the original CHSH normalization and threshold. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2000
open scoped Matrix Kronecker ComplexOrder Classical BigOperators
open Matrix

namespace SixBirdsQGGR.Verdict.QuantumSixStateTemporalSignal
open Mediation FixedMediatorWords ConcreteSemantics
open QuantumSixStatePopulation (matter layout)
open QuantumSixStateCore (A X Z branch pointControl pointKet point core temporal
  point_control_return temporal_branch_zero temporal_branch_one)

private abbrev Input := Qubit × Path

private def projection : CMatrix Input Input :=
  TemporalTest.orderProjector 0 ⊗ₖ (1 : CMatrix Path Path)

private def selected (D : CMatrix Input Input) : CMatrix Path Path :=
  partialTraceRight ((projection * D * projectionᴴ).submatrix
    (Equiv.prodComm Qubit Path).symm (Equiv.prodComm Qubit Path).symm)

private theorem projection_entry (c d : Qubit) (a b : Path) :
    projection (c,a) (d,b) = if a=b then 1/2 else 0 := by
  by_cases h : a=b <;>
    simp [projection, TemporalTest.orderProjector, Classification.plusDensity,
      Matrix.kroneckerMap_apply, h]

private theorem projection_adjoint : projectionᴴ = projection := by
  ext ⟨c,a⟩ ⟨d,b⟩
  rw [Matrix.conjTranspose_apply, projection_entry, projection_entry]
  by_cases h : a=b
  · subst b
    simp
  · simp [h, Ne.symm h]

private theorem projection_left (D : CMatrix Input Input) (c d : Qubit) (a b : Path) :
    (projection * D) (c,a) (d,b) = ∑ k : Qubit, (1/2 : ℂ) * D (k,a) (d,b) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, projection_entry, ite_mul]

private theorem selected_entry (D : CMatrix Input Input) (a b : Path) :
    selected D a b = (1/2 : ℂ) * ∑ c : Qubit, ∑ d : Qubit, D (c,a) (d,b) := by
  change (∑ z : Qubit, (projection * D * projectionᴴ) (z,a) (z,b)) = _
  rw [projection_adjoint]
  have hright (z : Qubit) : (projection * D * projection) (z,a) (z,b) =
      ∑ d : Qubit, (∑ c : Qubit, (1/2 : ℂ) * D (c,a) (d,b)) * (1/2 : ℂ) := by
    rw [Matrix.mul_apply]
    simp [Fintype.sum_prod_type, projection_entry, projection_left, mul_ite]
  simp only [hright, Fin.sum_univ_two]
  ring

private def intHadamard : A := fun i j => if i=1 ∧ j=1 then -1 else 1

private theorem H_scaled :
    P2574.hadamard = (P2574.hadamardCoefficient : ℂ) • intHadamard := by
  ext i j
  by_cases h : i=1 ∧ j=1 <;>
    simp [P2574.hadamard, intHadamard, Matrix.smul_apply, smul_eq_mul, h]

private def integerBranch (c : Qubit) : CMatrix Path Path :=
  if c=0 then intHadamard ⊗ₖ Z else (X * (intHadamard * X)) ⊗ₖ X

private theorem branch_scaled (c : Qubit) :
    branch c = (P2574.hadamardCoefficient : ℂ) • integerBranch c := by
  fin_cases c
  · change QuantumSixStateCore.branch 0 = (P2574.hadamardCoefficient : ℂ) • integerBranch 0
    rw [temporal_branch_zero]
    change P2574.hadamard ⊗ₖ Z = _
    rw [H_scaled, Matrix.smul_kronecker]
    rfl
  · change QuantumSixStateCore.branch 1 = (P2574.hadamardCoefficient : ℂ) • integerBranch 1
    rw [temporal_branch_one]
    change (X * (P2574.hadamard * X)) ⊗ₖ X = _
    rw [H_scaled, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_kronecker]
    rfl

private theorem branch_conjugation (c d : Qubit) :
    branch c * matter.matrix * (branch d)ᴴ =
      (1/2 : ℂ) • (integerBranch c * matter.matrix * (integerBranch d)ᴴ) := by
  have h : (P2574.hadamardCoefficient : ℂ) * star (P2574.hadamardCoefficient : ℂ) = 1/2 := by
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [show P2574.hadamardCoefficient * P2574.hadamardCoefficient = 1/2 by
      simpa only [pow_two] using P2574.hadamardCoefficient_sq]
    norm_num
  rw [branch_scaled, branch_scaled, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]

private def temporalJoint : CMatrix Input Input :=
  temporal.operation * (pointControl.matrix ⊗ₖ matter.matrix) * temporal.operationᴴ

private theorem temporal_entry (c d : Qubit) (a b : Path) :
    temporalJoint (c,a) (d,b) =
      pointControl.matrix c d *
        ((1/2 : ℂ) * (integerBranch c * matter.matrix * (integerBranch d)ᴴ) a b) := by
  unfold temporalJoint
  change (ControlledSchur.controlled branch * (pointControl.matrix ⊗ₖ matter.matrix) *
      (ControlledSchur.controlled branch)ᴴ) (c,a) (d,b) = _
  rw [ControlledSchur.controlled_conjugation_entry, branch_conjugation]
  rfl

private def numerator : CMatrix Path Path :=
  (20 : ℂ) • integerBranch 0 + (21 : ℂ) • integerBranch 1

private theorem selected_numerator :
    selected temporalJoint = (1/3364 : ℂ) • (numerator * matter.matrix * numeratorᴴ) := by
  ext a b
  rw [selected_entry]
  simp only [Fin.sum_univ_two, temporal_entry, pointControl, Density.pure, Matrix.vecMulVec_apply,
    Pi.star_apply, numerator, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  norm_num [pointKet, map_ofNat, map_div₀]
  ring

private def exactNumerator : CMatrix Path Path :=
  (!![20, -21, 20, 21;
      -21, -20, 21, -20;
      20, 21, -20, 21;
      21, -20, 21, 20] : CMatrix (Fin 4) (Fin 4)).submatrix finProdFinEquiv finProdFinEquiv

private theorem numerator_exact : numerator = exactNumerator := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [numerator, exactNumerator, integerBranch, intHadamard, Classification.pauliX,
      Classification.pauliZ, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_two, finProdFinEquiv]

private theorem matter_entry (a b c d : Qubit) :
    matter.matrix (a,b) (c,d) =
      (if a=c then (1/2 : ℂ) else 49/100) * (if b=d then (if b=0 then 99/100 else 1/100) else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [matter, Density.tensor, Density.mix, Classification.plusDensity,
      Classification.mixedEnvironment, Density.basis_matrix, Matrix.kroneckerMap_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply,
      Complex.real_smul, smul_eq_mul]

private def exactSelected : CMatrix Path Path :=
  (!![3920841/16820000, 0, 0, 3549/14500;
      0, 99/20000, -(2079/420500), 0;
      0, -(2079/420500), 99/20000, 0;
      3549/14500, 0, 0, 4322641/16820000] : CMatrix (Fin 4) (Fin 4)).submatrix
    finProdFinEquiv finProdFinEquiv

private theorem selected_exact : selected temporalJoint = exactSelected := by
  rw [selected_numerator, numerator_exact]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, matter_entry]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [exactNumerator, exactSelected, Matrix.submatrix_apply, finProdFinEquiv,
      map_ofNat, map_neg]

theorem actual_mass : TemporalTest.mass (selected temporalJoint) = 1/2 := by
  rw [selected_exact]
  norm_num [TemporalTest.mass, exactSelected, Matrix.trace, Matrix.submatrix_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, finProdFinEquiv]

private theorem scaled_trace :
    (Matrix.trace ((TemporalTest.y ⊗ₖ TemporalTest.y -
      TemporalTest.z ⊗ₖ TemporalTest.z) * exactSelected)).re = -(4119241/4205000 : ℝ) := by
  norm_num [TemporalTest.y, TemporalTest.z, Classification.pauliZ, exactSelected, Matrix.trace,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, finProdFinEquiv, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im]

theorem actual_score :
    TemporalTest.conditionalCHSH (selected temporalJoint) = -(4119241/2102500 : ℝ) * Real.sqrt 2 := by
  rw [TemporalTest.conditionalCHSH, actual_mass, selected_exact, OriginalTOPlusCore.chsh_operator,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, ← Complex.ofReal_inv]
  norm_num [smul_eq_mul, Complex.mul_re, scaled_trace]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
  field_simp

/-- Exactly the scalar consumer of the frozen row, at a model whose
temporal source and point fields are the constructed six-state fields. -/
theorem actual_temporal_positive (m : Model)
    (hs : m.temporal = temporal) (hm : m.point.matter = matter)
    (hc : (FrozenCarrier.orderControl m.core m.point).matrix = pointControl.matrix) :
    temporalCompatible .pos m := by
  have hselected : temporalSelected m m.point 0 = selected temporalJoint := by
    change selected (m.temporal.operation *
      ((FrozenCarrier.orderControl m.core m.point).matrix ⊗ₖ m.point.matter.matrix) *
      m.temporal.operationᴴ) = _
    rw [hs, hm, hc]
    rfl
  refine ⟨0, ?_, ?_⟩
  · change TemporalTest.branchSensitivity ≤ TemporalTest.mass (temporalSelected m m.point 0)
    rw [hselected, actual_mass]
    norm_num [TemporalTest.branchSensitivity]
  · change 2 + TemporalTest.scoreError <
      |TemporalTest.conditionalCHSH (temporalSelected m m.point 0)|
    rw [hselected, actual_score]
    have hsqrt : (7/5 : ℝ) < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hp := Real.sqrt_nonneg 2
    rw [abs_mul, abs_of_nonneg hp]
    norm_num [TemporalTest.scoreError]
    nlinarith

/-- The exact same-core attachment, represented event law and temporal
positive branch, in the form needed by the original model consumer. -/
theorem same_experiment_temporal (m : Model) (hc : m.core = core)
    (hp : HEq m.point point) (ht : m.temporal = temporal)
    (hw : HEq m.temporalWord QuantumSixStateCore.temporalWord) :
    ZychPrimitiveLaw m.temporal ∧ TemporalAttachmentLaw m ∧ temporalCompatible .pos m := by
  cases m with
  | mk native pointData domain reference temp word force spectral access sectorCount sector
      generator gravityCode duration contextCount contexts menu capacity =>
    change native = core at hc
    subst native
    change HEq pointData point at hp
    have hp' : pointData = point := eq_of_heq hp
    subst pointData
    change HEq word QuantumSixStateCore.temporalWord at hw
    have hw' : word = QuantumSixStateCore.temporalWord := eq_of_heq hw
    subst word
    change temp = temporal at ht
    subst temp
    refine ⟨QuantumSixStateCore.actual_zych_law, ?_,
      actual_temporal_positive _ rfl rfl point_control_return⟩
    exact ⟨3, layout, rfl, QuantumSixStateCore.actual_temporal_word⟩

#print axioms actual_mass
#print axioms actual_score
#print axioms actual_temporal_positive
#print axioms same_experiment_temporal

end SixBirdsQGGR.Verdict.QuantumSixStateTemporalSignal
end
