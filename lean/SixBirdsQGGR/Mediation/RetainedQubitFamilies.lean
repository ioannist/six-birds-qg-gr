import SixBirdsQGGR.Mediation.FixedMediatorWords

/-! P2290 UNEXECUTED SOURCE. Two named original D2 families on their existing
qubit M: actual retained Pauli mixed family, and coherent single-ray CZ.
No C register or new interaction type. Only AG/BG controlled X/Z are used.
The general all-matrix and prepared conditional/effect returns are inherited
from FixedMediatorWords after the table identities are proved below.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies

def xSwitch (b : Qubit) : CMatrix Qubit Qubit :=
  if b=0 then 1 else Classification.pauliX

def zSwitch (a : Qubit) : CMatrix Qubit Qubit :=
  if a=0 then 1 else Classification.pauliZ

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

theorem actual_pauli_factorization (a b : Qubit) :
    Classification.pauliBranch (a,b) = xSwitch b * zSwitch a := by
  delta Classification.pauliBranch
  fin_cases a <;> fin_cases b <;>
    simp [xSwitch,zSwitch]

def pauliWord : List (Letter Qubit) := [.ag zSwitch,.bg xSwitch]

theorem pauliWord_legal : LegalWord pauliWord := by
  intro l hl
  simp only [pauliWord,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl
  · exact zSwitch_valid
  · exact xSwitch_valid

theorem pauliWord_table : wordBranch pauliWord = Classification.pauliBranch :=
  factors_give_fixed_M _ zSwitch xSwitch actual_pauli_factorization

theorem actual_pauli_rectangle : RectangleCriterion Classification.pauliBranch :=
  (two_step_iff_rectangle _ Classification.pauliBranch_isometry).mp
    ⟨zSwitch,xSwitch,zSwitch_valid,xSwitch_valid,actual_pauli_factorization⟩

/-- Exact original whole-state return, all complex R,S, SAME existing M. -/
theorem pauli_full_return (R : CMatrix Path Path) (S : CMatrix Qubit Qubit) :
    evolved pauliWord R S = ControlledSchur.controlled Classification.pauliBranch *
      (R ⊗ₖ S) * (ControlledSchur.controlled Classification.pauliBranch)ᴴ := by
  rw [full_return,pauliWord_table]

theorem pauli_density_return (ρ : Density Path) :
    ((runDensity pauliWord pauliWord_legal (ρ.tensor Classification.mixedEnvironment)).marginalRight).matrix =
      (ControlledSchur.dilationDensity Classification.mixedEnvironment
        Classification.pauliBranch Classification.pauliBranch_isometry ρ).matrix := by
  change partialTraceRight
    (runDensity pauliWord pauliWord_legal (ρ.tensor Classification.mixedEnvironment)).matrix =
      partialTraceRight (ControlledSchur.controlled Classification.pauliBranch *
        (ρ.tensor Classification.mixedEnvironment).matrix *
          (ControlledSchur.controlled Classification.pauliBranch)ᴴ)
  rw [run_matrix,word_dictionary,pauliWord_table]

theorem pauli_conditional_return (x : Path) :
    (conditional pauliWord pauliWord_legal Classification.mixedEnvironment x).matrix =
      (Classification.pauliConditional x).matrix :=
  same_table_conditional _ _ _ Classification.pauliBranch_isometry pauliWord_table _ x

theorem pauli_every_original_effect (x : Path) (E : CMatrix Qubit Qubit) :
    Classification.born (conditional pauliWord pauliWord_legal Classification.mixedEnvironment x) E =
      Classification.born (Classification.pauliConditional x) E :=
  same_table_born _ _ _ Classification.pauliBranch_isometry pauliWord_table _ x E

/-- Physical word output is the actual retained complete dephasing channel. -/
theorem pauli_actual_dephasing (ρ : Density Path) :
    ((runDensity pauliWord pauliWord_legal (ρ.tensor Classification.mixedEnvironment)).marginalRight).matrix =
      Classification.dephase ρ.matrix := by
  rw [pauli_density_return]
  exact Classification.pauli_density_complete_dephasing ρ

theorem pauli_actual_no_binary_record (x y : Path) (δ : ℝ) (hδ : δ < 1/2) :
    ¬ Classification.HasBinaryRecord
      (conditional pauliWord pauliWord_legal Classification.mixedEnvironment x)
      (conditional pauliWord pauliWord_legal Classification.mixedEnvironment y) δ := by
  apply Classification.equal_density_no_binary_record _ _ _ δ hδ
  rw [pauli_conditional_return,pauli_conditional_return,
    Classification.pauliConditional_matrix,Classification.pauliConditional_matrix]

/-- Original plus-product input gives an explicitly separable product output.
This is a state statement, not a conditioned-instrument LOCC assertion. -/
theorem pauli_product_output_separable : Classification.SeparableMatrix
    ((runDensity pauliWord pauliWord_legal
      (Classification.productInput.tensor Classification.mixedEnvironment)).marginalRight).matrix := by
  rw [pauli_actual_dephasing]
  have he : Classification.dephase Classification.productInput.matrix =
      (Classification.mixedEnvironment.tensor Classification.mixedEnvironment).matrix := by
    ext ⟨a,b⟩ ⟨c,d⟩
    change (if (a,b) = (c,d) then Classification.productInput.matrix (a,b) (c,d) else 0) =
      ((1/2 : ℝ) • (1 : CMatrix Qubit Qubit)) a c *
        ((1/2 : ℝ) • (1 : CMatrix Qubit Qubit)) b d
    rw [Classification.productInput_matrix]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Prod.mk.injEq]
  rw [he]
  exact Classification.product_density_separable _ _

/-- Actual operation-algebra obstruction, not inferred from the Gram. -/
theorem pauli_X_Z_noncommute :
    Classification.pauliX * Classification.pauliZ ≠ Classification.pauliZ * Classification.pauliX := by
  intro h
  have he := congrArg (fun T : CMatrix Qubit Qubit => T 0 1) h
  change (Classification.pauliX * Classification.pauliZ) 0 1 =
    (Classification.pauliZ * Classification.pauliX) 0 1 at he
  delta Classification.pauliX Classification.pauliZ at he
  norm_num [Matrix.mul_apply,Fin.sum_univ_two] at he

theorem no_commuting_operator_algebra
    (B : StarSubalgebra ℂ (CMatrix Qubit Qubit))
    (hX : Classification.pauliX ∈ B) (hZ : Classification.pauliZ ∈ B)
    (hcomm : ∀ a b : B, a*b=b*a) : False := by
  apply pauli_X_Z_noncommute
  exact congrArg (fun t : B => (t : CMatrix Qubit Qubit))
    (hcomm ⟨Classification.pauliX,hX⟩ ⟨Classification.pauliZ,hZ⟩)

/-- A concrete composition-rule obstruction: a classical diagonal mediator
requires the entire AB,M state to remain block diagonal in its M coordinate.
Noncommuting primitive labels alone would not prove this failure. -/
def CQDiagonal (T : CMatrix (Whole Qubit) (Whole Qubit)) : Prop :=
  ∀ x y m n, m≠n → T (x,m) (y,n)=0

def zeroDensity : Density Qubit :=
  Density.pure (fun m => if m=0 then 1 else 0) (by simp [ite_mul,mul_ite])

def cqProbeAB : Density Path := zeroDensity.tensor Classification.plusDensity

theorem product_blank_is_CQ (R : CMatrix Path Path) : CQDiagonal (R ⊗ₖ zeroDensity.matrix) := by
  intro x y m n hmn
  change R x y * ((if m=0 then (1 : ℂ) else 0) * star (if n=0 then (1 : ℂ) else 0)) = 0
  fin_cases m <;> fin_cases n <;>
    simp_all

theorem bg_breaks_CQ_entry :
    evolved [Letter.bg xSwitch] cqProbeAB.matrix zeroDensity.matrix
      ((0,0),0) ((0,1),1) = (1/2 : ℂ) := by
  rw [full_return,ControlledSchur.controlled_conjugation_entry]
  delta wordBranch branch xSwitch cqProbeAB zeroDensity
  delta Density.tensor Density.pure Classification.plusDensity Classification.pauliX
  norm_num [Matrix.vecMulVec_apply,
    Matrix.kroneckerMap_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fin.sum_univ_two,Matrix.one_apply]

theorem bg_not_classical_diagonal_operation :
    CQDiagonal (cqProbeAB.matrix ⊗ₖ zeroDensity.matrix) ∧
    ¬ CQDiagonal (evolved [Letter.bg xSwitch] cqProbeAB.matrix zeroDensity.matrix) := by
  refine ⟨product_blank_is_CQ _,?_⟩
  intro h
  have he := h (0,0) (0,1) 0 1 (by decide)
  rw [bg_breaks_CQ_entry] at he
  norm_num at he

/-- Original coherent single-ray branch table: CZ phase on AB, M fixed. -/
def phaseSign (x : Path) : ℂ := if x=(1,1) then -1 else 1
def phaseAngle (x : Path) : ℝ := if x=(1,1) then Real.pi else 0
def phaseBranch : Path → CMatrix Qubit Qubit :=
  ControlledSchur.phased phaseSign (fun _ => 1)

theorem phaseSign_actual_exponential (x : Path) :
    phaseSign x = Complex.exp ((phaseAngle x : ℂ) * Complex.I) := by
  by_cases hx : x=(1,1) <;>
    simp [phaseSign,phaseAngle,Complex.exp_pi_mul_I,hx]

theorem phaseSign_unit (x : Path) : star (phaseSign x)*phaseSign x=1 := by
  by_cases hx : x=(1,1) <;> simp [phaseSign,hx]

theorem phaseBranch_valid : ∀ x, IsEncoding (phaseBranch x) :=
  ControlledSchur.phased_isometry _ _ phaseSign_unit (fun _ => by
    change (1 : CMatrix Qubit Qubit)ᴴ * 1 = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul])

/-- Same-M repair of failed two-letter synthesis: a four-letter commutator.
Chronological AG(Z),BG(X),AG(Z),BG(X); total branch Xb*Za*Xb*Za. -/
def phaseWord : List (Letter Qubit) := [.ag zSwitch,.bg xSwitch,.ag zSwitch,.bg xSwitch]

theorem phaseWord_legal : LegalWord phaseWord := by
  intro l hl
  simp only [phaseWord,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact zSwitch_valid
  · exact xSwitch_valid
  · exact zSwitch_valid
  · exact xSwitch_valid

theorem phaseWord_table : wordBranch phaseWord = phaseBranch := by
  funext x
  rcases x with ⟨a,b⟩
  change (((1 * xSwitch b) * zSwitch a) * xSwitch b) * zSwitch a = phaseBranch (a,b)
  delta xSwitch zSwitch phaseBranch
  delta ControlledSchur.phased Classification.pauliX Classification.pauliZ
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [phaseSign,
      Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_two,Matrix.one_apply]

theorem phase_not_two_step : ¬ TwoStepFactors phaseBranch := by
  intro hf
  have hr := (two_step_iff_rectangle phaseBranch phaseBranch_valid).mp hf 1 1
  have he := congrArg (fun T : CMatrix Qubit Qubit => T 0 0) hr
  change phaseBranch (1,1) 0 0 =
    (phaseBranch (0,1) * (phaseBranch (0,0))ᴴ * phaseBranch (1,0)) 0 0 at he
  delta phaseBranch at he
  delta ControlledSchur.phased at he
  norm_num [phaseSign,Matrix.smul_apply,
    smul_eq_mul,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.one_apply] at he

theorem phase_full_return (R : CMatrix Path Path) (S : CMatrix Qubit Qubit) :
    evolved phaseWord R S = ControlledSchur.controlled phaseBranch * (R ⊗ₖ S) *
      (ControlledSchur.controlled phaseBranch)ᴴ := by rw [full_return,phaseWord_table]

theorem phase_conditional_unchanged (σ : Density Qubit) (x : Path) :
    (conditional phaseWord phaseWord_legal σ x).matrix = σ.matrix := by
  rw [same_table_conditional _ _ _ phaseBranch_valid phaseWord_table]
  change phaseBranch x * σ.matrix * (phaseBranch x)ᴴ = σ.matrix
  delta phaseBranch
  delta ControlledSchur.phased
  by_cases hx : x=(1,1) <;>
    simp [phaseSign,hx]

theorem phase_original_effects_unchanged (σ : Density Qubit) (x : Path)
    (E : CMatrix Qubit Qubit) :
    Classification.born (conditional phaseWord phaseWord_legal σ x) E = Classification.born σ E := by
  exact congrArg (fun S : CMatrix Qubit Qubit => (Matrix.trace (E*S)).re)
    (phase_conditional_unchanged σ x)

theorem phase_gram (σ : Density Qubit) (x y : Path) :
    ControlledSchur.gram σ.matrix phaseBranch x y = phaseSign x * star (phaseSign y) := by
  rw [phaseBranch,ControlledSchur.gram_phased]
  delta ControlledSchur.gram
  simp [σ.trace_one]

def phaseOutput (σ : Density Qubit) : Density Path :=
  (runDensity phaseWord phaseWord_legal (Classification.productInput.tensor σ)).marginalRight

theorem phase_output_matrix (σ : Density Qubit) :
    (phaseOutput σ).matrix = fun x y => phaseSign x * star (phaseSign y) * (1/4 : ℂ) := by
  change partialTraceRight (runDensity phaseWord phaseWord_legal
    (Classification.productInput.tensor σ)).matrix = _
  rw [run_matrix,word_dictionary,phaseWord_table]
  change partialTraceRight (ControlledSchur.controlled phaseBranch *
    (Classification.productInput.matrix ⊗ₖ σ.matrix) * (ControlledSchur.controlled phaseBranch)ᴴ) = _
  rw [ControlledSchur.partial_trace_schur]
  ext x y
  change ControlledSchur.gram σ.matrix phaseBranch x y * Classification.productInput.matrix x y = _
  rw [phase_gram,Classification.productInput_matrix]

def phaseNegativeVector (x : Path) : ℂ := if x=(0,0) then -1 else 1

/-- Exact rational negative partial-transpose witness, not PPT=SEP. -/
theorem phase_negative_quadratic (σ : Density Qubit) :
    star phaseNegativeVector ⬝ᵥ
      (Classification.partialTranspose (phaseOutput σ).matrix *ᵥ phaseNegativeVector) = (-2 : ℂ) := by
  rw [phase_output_matrix]
  delta Classification.partialTranspose
  norm_num [phaseSign,phaseNegativeVector,dotProduct,
    Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem phase_output_not_separable (σ : Density Qubit) :
    ¬ Classification.SeparableMatrix (phaseOutput σ).matrix := by
  apply Classification.negative_partialTranspose_not_separable _ phaseNegativeVector
  rw [phase_negative_quadratic]
  norm_num

/-- Same original separable AB preparation and product actual fixed M;
the lawful displayed local word nevertheless produces entanglement. -/
theorem phase_entangles_same_product_input (σ : Density Qubit) :
    Classification.SeparableMatrix Classification.productInput.matrix ∧
    ¬ Classification.SeparableMatrix
      ((runDensity phaseWord phaseWord_legal (Classification.productInput.tensor σ)).marginalRight).matrix :=
  ⟨Classification.productInput_separable,phase_output_not_separable σ⟩

theorem phase_endpoint_branches_commute (x y : Path) :
    phaseBranch x * phaseBranch y = phaseBranch y * phaseBranch x := by
  delta phaseBranch
  delta ControlledSchur.phased
  simp [Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,mul_comm]

end SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies
end

#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.pauliWord_table
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.pauli_full_return
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.pauli_density_return
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.pauli_every_original_effect
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.pauli_actual_dephasing
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.pauli_actual_no_binary_record
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.pauli_product_output_separable
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.no_commuting_operator_algebra
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.bg_not_classical_diagonal_operation
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.phaseSign_actual_exponential
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.phaseWord_table
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.phase_not_two_step
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.phase_full_return
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.phase_original_effects_unchanged
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.phase_gram
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.phase_negative_quadratic
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.phase_entangles_same_product_input
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.RetainedQubitFamilies.phase_endpoint_branches_commute
