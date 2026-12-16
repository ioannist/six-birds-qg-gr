import SixBirdsQGGR.Mediation.FixedMediatorWords
import SixBirdsQGGR.Mediation.Classification

/-!
P2574 UNEXECUTED SOURCE. A concrete chronological AG/BG word on the ORIGINAL
M = Fin 2 realizes the retained Stage-0 one-pair record channel at its ORIGINAL
fixed preparation sigma = |0><0|, on EVERY complex path input matrix.
No auxiliary register, altered path labels, or direct AB letter is introduced.
The word's 11 operator differs from the original on |1>; an explicit other-
preparation Gram mismatch prevents interpreting the fixed-sigma return as a
forall-mediator-preparations theorem. No Tier3 operation admissibility,
fragment-access/recovery, comparator or full-D2 completion is asserted.

FixedMediatorWords is the exact P2290 UNEXECUTED Source dependency reviewed
at Source grade by P2305, not an accepted/qualified parent claim here.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.P2574
open Mediation Mediation.FixedMediatorWords

def hadamardCoefficient : ℝ := Real.sqrt 2 / 2

theorem hadamardCoefficient_sq : hadamardCoefficient ^ 2 = 1 / 2 := by
  delta hadamardCoefficient
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

def hadamard : CMatrix Qubit Qubit := fun i j =>
  if i = 1 ∧ j = 1 then -(hadamardCoefficient : ℂ) else hadamardCoefficient

theorem hadamard_valid : IsEncoding hadamard := by
  change hadamardᴴ * hadamard = 1
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [hadamard, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.one_apply, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [hadamardCoefficient_sq]

theorem hadamard_sq : hadamard * hadamard = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [hadamard, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Complex.mul_re, Complex.mul_im] <;> nlinarith [hadamardCoefficient_sq]

theorem pauliX_sq : Classification.pauliX * Classification.pauliX = 1 := by
  delta Classification.pauliX
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem pauliZ_sq : Classification.pauliZ * Classification.pauliZ = 1 := by
  delta Classification.pauliZ
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem hadamard_Z_hadamard :
    hadamard * Classification.pauliZ * hadamard = Classification.pauliX := by
  delta Classification.pauliZ Classification.pauliX
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [hadamard, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;> nlinarith [hadamardCoefficient_sq]

def xSwitch (b : Qubit) : CMatrix Qubit Qubit :=
  if b = 0 then 1 else Classification.pauliX

def zSwitch (a : Qubit) : CMatrix Qubit Qubit :=
  if a = 0 then 1 else Classification.pauliZ

def hSwitch (b : Qubit) : CMatrix Qubit Qubit := if b = 0 then 1 else hadamard

theorem xSwitch_valid (b : Qubit) : IsEncoding (xSwitch b) := by
  fin_cases b
  · change (1 : CMatrix Qubit Qubit)ᴴ * 1 = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul]
  · change IsEncoding Classification.pauliX
    exact Classification.pauliBranch_isometry (0,1)

theorem zSwitch_valid (a : Qubit) : IsEncoding (zSwitch a) := by
  fin_cases a
  · change (1 : CMatrix Qubit Qubit)ᴴ * 1 = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul]
  · change IsEncoding Classification.pauliZ
    exact Classification.pauliBranch_isometry (1,0)

theorem hSwitch_valid (b : Qubit) : IsEncoding (hSwitch b) := by
  fin_cases b
  · change (1 : CMatrix Qubit Qubit)ᴴ * 1 = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul]
  · exact hadamard_valid

/-- CHRONOLOGICAL letters: BX, AX, BH, AZ, BH, AZ. The first acts first. -/
def recordWord : List (Letter Qubit) :=
  [.bg xSwitch, .ag xSwitch, .bg hSwitch, .ag zSwitch, .bg hSwitch, .ag zSwitch]

theorem recordWord_legal : LegalWord recordWord := by
  intro l hl
  simp only [recordWord, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
  · exact xSwitch_valid
  · exact xSwitch_valid
  · exact hSwitch_valid
  · exact zSwitch_valid
  · exact hSwitch_valid
  · exact zSwitch_valid

/-- Each actual primitive is spectator identity on the untouched matter lab.
This is a mathematical locality law, not an external alphabet-membership claim. -/
theorem recordWord_each_gate_local (l : Letter Qubit) (_hl : l ∈ recordWord) :
    (∃ T : CMatrix (Qubit × Qubit) (Qubit × Qubit),
      gate l = ((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix agLayout agLayout) ∨
    (∃ T : CMatrix (Qubit × Qubit) (Qubit × Qubit),
      gate l = ((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix bgLayout bgLayout) :=
  gate_local l

/-- The actual resulting table is I,X,X,ZX; ZX=[[0,1],[-1,0]]=iY. -/
def realizedBranch (x : Path) : CMatrix Qubit Qubit :=
  if x = (0,0) then 1 else
    if x = (1,1) then Classification.pauliZ * Classification.pauliX else Classification.pauliX

theorem recordWord_table : wordBranch recordWord = realizedBranch := by
  funext x
  rcases x with ⟨a,b⟩
  change ((((((1 * zSwitch a) * hSwitch b) * zSwitch a) * hSwitch b) * xSwitch a) *
    xSwitch b) = realizedBranch (a,b)
  fin_cases a <;> fin_cases b <;>
    norm_num [xSwitch, zSwitch, hSwitch, realizedBranch, hadamard_sq, pauliZ_sq]
  calc
    _ = Classification.pauliZ * (hadamard * Classification.pauliZ * hadamard) *
        (Classification.pauliX * Classification.pauliX) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hadamard_Z_hadamard, pauliX_sq, Matrix.mul_one]

def basisKet (b : Qubit) : Qubit → ℂ := Pi.single b 1

/-- Same original conditional ket, including the phase minus on branch 11. -/
theorem fixed_zero_conditional_ket (x : Path) :
    wordBranch recordWord x *ᵥ basisKet 0 = Classification.onePairBranch x *ᵥ basisKet 0 := by
  rw [recordWord_table]
  delta realizedBranch Classification.onePairBranch Classification.pauliX Classification.pauliZ
  rcases x with ⟨a,b⟩
  ext m
  fin_cases a <;> fin_cases b <;> fin_cases m <;>
    norm_num [basisKet, Pi.single_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem original_environment_outer :
    Classification.onePairEnvironment.matrix = Matrix.vecMulVec (basisKet 0) (star (basisKet 0)) := by
  rfl

theorem dressed_zero_outer (V W : CMatrix Qubit Qubit) :
    V * Classification.onePairEnvironment.matrix * Wᴴ =
      Matrix.vecMulVec (V *ᵥ basisKet 0) (star (W *ᵥ basisKet 0)) := by
  rw [original_environment_outer, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec]

/-- All cross-dressed blocks agree on the ORIGINAL fixed preparation.
No diagonal-only or chosen-input reduction is used. -/
theorem fixed_preparation_dressed (x y : Path) :
    wordBranch recordWord x * Classification.onePairEnvironment.matrix * (wordBranch recordWord y)ᴴ =
      Classification.onePairBranch x * Classification.onePairEnvironment.matrix *
        (Classification.onePairBranch y)ᴴ := by
  rw [dressed_zero_outer, dressed_zero_outer,
    fixed_zero_conditional_ket x, fixed_zero_conditional_ket y]

/-- Complete joint output identity for EVERY complex path matrix R and fixed
sigma=|0><0|, before discarding the SAME original qubit mediator. -/
theorem fixed_preparation_full_return (R : CMatrix Path Path) :
    evolved recordWord R Classification.onePairEnvironment.matrix =
      ControlledSchur.controlled Classification.onePairBranch *
        (R ⊗ₖ Classification.onePairEnvironment.matrix) *
          (ControlledSchur.controlled Classification.onePairBranch)ᴴ := by
  rw [full_return]
  ext ⟨x,m⟩ ⟨y,n⟩
  rw [ControlledSchur.controlled_conjugation_entry,
    ControlledSchur.controlled_conjugation_entry, fixed_preparation_dressed]

theorem fixed_preparation_gram :
    ControlledSchur.gram Classification.onePairEnvironment.matrix (wordBranch recordWord) =
      Classification.onePairGram := by
  rw [← Classification.onePair_gram]
  ext x y
  rw [← ControlledSchur.trace_dressed_eq_gram, ← ControlledSchur.trace_dressed_eq_gram,
    fixed_preparation_dressed]

/-- Actual all-matrix reduced-channel identity at the original preparation. -/
theorem fixed_preparation_schur_return (R : CMatrix Path Path) :
    partialTraceRight (evolved recordWord R Classification.onePairEnvironment.matrix) =
      ControlledSchur.schur Classification.onePairGram R := by
  rw [schur_return, fixed_preparation_gram]

/-- The actual six successive Density.encode steps have the same reduced
output as the retained Stage-0 circuit for every path density rho. -/
theorem fixed_preparation_density_return (ρ : Density Path) :
    ((runDensity recordWord recordWord_legal (ρ.tensor Classification.onePairEnvironment)).marginalRight).matrix =
      (ControlledSchur.dilationDensity Classification.onePairEnvironment
        Classification.onePairBranch Classification.onePairBranch_isometry ρ).matrix := by
  rw [native_return, Classification.physical_output_schur, fixed_preparation_gram,
    Classification.physical_output_schur, Classification.onePair_gram]

theorem fixed_preparation_conditional_return (x : Path) :
    (conditional recordWord recordWord_legal Classification.onePairEnvironment x).matrix =
      (Classification.onePairConditional x).matrix := by
  change wordBranch recordWord x * Classification.onePairEnvironment.matrix *
    (wordBranch recordWord x)ᴴ = Classification.onePairBranch x *
      Classification.onePairEnvironment.matrix * (Classification.onePairBranch x)ᴴ
  exact fixed_preparation_dressed x x

/-- Effects are literally the original operators on M, without access extension. -/
theorem every_original_effect (x : Path) (E : CMatrix Qubit Qubit) :
    Classification.born (conditional recordWord recordWord_legal Classification.onePairEnvironment x) E =
      Classification.born (Classification.onePairConditional x) E := by
  delta Classification.born
  rw [fixed_preparation_conditional_return]

/-- Original perfect 00/11 binary POVM record, transported on the same M. -/
theorem retained_perfect_binary_record :
    Classification.HasBinaryRecord
      (conditional recordWord recordWord_legal Classification.onePairEnvironment (0,0))
      (conditional recordWord recordWord_legal Classification.onePairEnvironment (1,1)) 0 := by
  obtain ⟨E,hE,he⟩ := Classification.onePair_perfect_binary_record
  refine ⟨E,hE,?_⟩
  delta Classification.binaryError at he ⊢
  rw [every_original_effect, every_original_effect]
  exact he

theorem retained_product_output :
    ((runDensity recordWord recordWord_legal
      (Classification.productInput.tensor Classification.onePairEnvironment)).marginalRight).matrix =
        Classification.onePairOutput.matrix :=
  fixed_preparation_density_return Classification.productInput

theorem retained_product_preparation :
    Classification.SeparableMatrix Classification.productInput.matrix ∧
      (Classification.productInput.tensor Classification.onePairEnvironment).matrix =
        Classification.productInput.matrix ⊗ₖ Classification.onePairEnvironment.matrix :=
  ⟨Classification.productInput_separable, rfl⟩

theorem retained_entangled_output : ¬ Classification.SeparableMatrix
    ((runDensity recordWord recordWord_legal
      (Classification.productInput.tensor Classification.onePairEnvironment)).marginalRight).matrix := by
  rw [retained_product_output]
  exact Classification.onePairOutput_not_separable

theorem retained_exact_negative_eigenpair :
    Classification.partialTranspose
      ((runDensity recordWord recordWord_legal
        (Classification.productInput.tensor Classification.onePairEnvironment)).marginalRight).matrix *ᵥ
        Classification.onePairEigenvector =
      (Classification.onePairNegativeEigenvalue : ℂ) • Classification.onePairEigenvector := by
  rw [retained_product_output]
  exact Classification.onePair_exact_negative_eigenpair

/-- Scope control: the two 11 operators differ on the OTHER basis ket. -/
theorem other_basis_ket_mismatch :
    wordBranch recordWord (1,1) *ᵥ basisKet 1 ≠
      Classification.onePairBranch (1,1) *ᵥ basisKet 1 := by
  intro h
  have hv := congrFun h 0
  rw [recordWord_table] at hv
  delta realizedBranch Classification.onePairBranch Classification.pauliX Classification.pauliZ at hv
  norm_num [basisKet, Pi.single_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at hv

/-- Stronger preparation-scope control: even the reduced channel Gram differs
at sigma=|1><1|. Fixed-zero equality cannot be promoted to all mediator states. -/
theorem other_preparation_gram_mismatch :
    ControlledSchur.gram (Density.basis (1 : Qubit)).matrix (wordBranch recordWord) (1,1) (0,1) ≠
      ControlledSchur.gram (Density.basis (1 : Qubit)).matrix Classification.onePairBranch (1,1) (0,1) := by
  rw [recordWord_table, Density.basis_matrix]
  delta ControlledSchur.gram realizedBranch Classification.onePairBranch
    Classification.pauliX Classification.pauliZ
  norm_num [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Matrix.single_apply, Matrix.one_apply]

end SixBirdsQGGR.P2574

#print axioms SixBirdsQGGR.P2574.recordWord_legal
#print axioms SixBirdsQGGR.P2574.recordWord_each_gate_local
#print axioms SixBirdsQGGR.P2574.recordWord_table
#print axioms SixBirdsQGGR.P2574.fixed_zero_conditional_ket
#print axioms SixBirdsQGGR.P2574.fixed_preparation_dressed
#print axioms SixBirdsQGGR.P2574.fixed_preparation_full_return
#print axioms SixBirdsQGGR.P2574.fixed_preparation_schur_return
#print axioms SixBirdsQGGR.P2574.fixed_preparation_density_return
#print axioms SixBirdsQGGR.P2574.retained_perfect_binary_record
#print axioms SixBirdsQGGR.P2574.retained_product_preparation
#print axioms SixBirdsQGGR.P2574.retained_entangled_output
#print axioms SixBirdsQGGR.P2574.retained_exact_negative_eigenpair
#print axioms SixBirdsQGGR.P2574.other_basis_ket_mismatch
#print axioms SixBirdsQGGR.P2574.other_preparation_gram_mismatch

end
