import SixBirdsQGGR.Mediation.NewtonCartanSourceDictionary
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
P6463 SOURCE CANDIDATE ONLY: no compiler or axiom check has been run by
the constructor. Exact Table-I Newtonian-QM model return, not whole LITERATURE.

Carrier: the two pinned path qubits, no independent gravitational register.
Units: G=mA=mB=hbar=1; length unit fixed; static arms A=(0,1), B=(3,4).
Model regime: nonrelativistic instantaneous Newtonian pair potential, pinned
orthogonal paths; kinetic/spreading, radiation, retardation, backreaction,
environmental decoherence, preparation and recombination errors are omitted.
This exact finite model has no continuum-approximation error theorem.
Protocol alphabet: ONE direct AB primitive, exp(-i t H), t=12 pi.
Readout: full AB density and B partial transpose, no postselection.

Di Biagio arXiv:2511.02683 Table I assigns Newtonian QM GIE+, dropping
statespace, and marks it not a good fundamental candidate (no gravity waves).
The example does not assert relativistic locality, a GPT-classical independent
mediator, a violation of GGS, or an AH/Fock/spacetime bridge.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Literature.DiBiagioNewtonianReturn
open Mediation.FixedMediatorWords
open Mediation.NewtonCartanSourceDictionary

def duration : ℝ := 12 * Real.pi

theorem duration_positive : 0 < duration := by
  exact mul_pos (by norm_num) Real.pi_pos

/-- The actual source Hamiltonian exponential, defined before its evaluation. -/
def evolution : CMatrix Path Path :=
  NormedSpace.exp ((-Complex.I * (duration : ℂ)) • pairHamiltonian)

/-- Resulting exact phase, with the unique minus at path 01. -/
def phaseSign (x : Path) : ℂ := if x = (0,1) then -1 else 1

private theorem exponential_phases (x : Path) :
    Complex.exp ((-Complex.I * (duration : ℂ)) * (pairEnergy x : ℂ)) =
      phaseSign x := by
  have h4 : Complex.exp (4 * (Real.pi : ℂ) * Complex.I) = 1 := by
    calc
      _ = Complex.exp ((4 : ℕ) * ((Real.pi : ℂ) * Complex.I)) := by congr 1; norm_num; ring
      _ = 1 := by rw [Complex.exp_nat_mul,Complex.exp_pi_mul_I]; norm_num
  have h3 : Complex.exp (3 * (Real.pi : ℂ) * Complex.I) = -1 := by
    calc
      _ = Complex.exp ((3 : ℕ) * ((Real.pi : ℂ) * Complex.I)) := by congr 1; norm_num; ring
      _ = -1 := by rw [Complex.exp_nat_mul,Complex.exp_pi_mul_I]; norm_num
  have h6 : Complex.exp (6 * (Real.pi : ℂ) * Complex.I) = 1 := by
    calc
      _ = Complex.exp ((6 : ℕ) * ((Real.pi : ℂ) * Complex.I)) := by congr 1; norm_num; ring
      _ = 1 := by rw [Complex.exp_nat_mul,Complex.exp_pi_mul_I]; norm_num
  have ha : (-Complex.I * (duration : ℂ)) * (pairEnergy x : ℂ) =
      (if x = (0,1) then 3 else if x = (1,0) then 6 else 4) *
        (Real.pi : ℂ) * Complex.I := by
    rcases x with ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> norm_num [duration,pairEnergy] <;> ring
  rw [ha]
  by_cases h01 : x = (0,1)
  · simp [h01,phaseSign,h3]
  · by_cases h10 : x = (1,0)
    · simp [h01,h10,phaseSign,h6]
    · simp [h01,h10,phaseSign,h4]

/-- No invented gate is substituted: matrix exponential and scalar exponential
are connected through the actual diagonal energy, then evaluated exactly. -/
theorem evolution_exact : evolution = Matrix.diagonal phaseSign := by
  have he : (-Complex.I * (duration : ℂ)) • pairHamiltonian =
      Matrix.diagonal (fun x =>
        (-Complex.I * (duration : ℂ)) * (pairEnergy x : ℂ)) := by
    rw [pairHamiltonian,← Matrix.diagonal_smul]
    rfl
  unfold evolution
  rw [he,Matrix.exp_diagonal]
  apply congrArg Matrix.diagonal
  funext x
  rw [Pi.coe_exp,← Complex.exp_eq_exp_ℂ]
  exact exponential_phases x

theorem evolution_isometry : IsEncoding evolution := by
  change evolutionᴴ * evolution = 1
  rw [evolution_exact]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [phaseSign,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.diagonal_apply,Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem evolution_coisometry : evolution * evolutionᴴ = 1 := by
  rw [evolution_exact]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [phaseSign,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.diagonal_apply,Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

/-- Literal tensor product of the already normalized actual plus kets. -/
def inputKet (x : Path) : ℂ :=
  Mediation.Classification.plusKet x.1 * Mediation.Classification.plusKet x.2

theorem inputKet_constant (x : Path) : inputKet x = 1/2 := by
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  change ((Real.sqrt 2 : ℂ)/2)*((Real.sqrt 2 : ℂ)/2) = 1/2
  linear_combination (1/4 : ℂ) * hs

theorem inputKet_normalized : (∑ x, inputKet x * star (inputKet x)) = 1 := by
  simp_rw [inputKet_constant]
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_two]

theorem actual_product_input_matrix :
    Mediation.Classification.productInput.matrix =
      Matrix.vecMulVec inputKet (star inputKet) := by
  rw [Mediation.Classification.productInput_matrix]
  ext x y
  norm_num [Matrix.vecMulVec_apply,inputKet_constant]

def outputKet (x : Path) : ℂ := phaseSign x / 2

theorem evolved_inputKet : evolution *ᵥ inputKet = outputKet := by
  rw [evolution_exact]
  funext x
  simp [Matrix.mulVec,Matrix.diagonal_apply,inputKet_constant,outputKet,dotProduct,div_eq_mul_inv]

theorem outputKet_normalized : (∑ x, outputKet x * star (outputKet x)) = 1 := by
  norm_num [outputKet,phaseSign,Fintype.sum_prod_type,Fin.sum_univ_two]

/-- Density is defined by actual unitary evolution of the original product
preparation; positivity/trace are inherited from the checked encoding law. -/
def output : Density Path :=
  Mediation.Classification.productInput.encode evolution evolution_isometry

theorem output_matrix :
    output.matrix = fun x y => phaseSign x * star (phaseSign y) * (1/4 : ℂ) := by
  change evolution * Mediation.Classification.productInput.matrix * evolutionᴴ = _
  rw [evolution_exact,Mediation.Classification.productInput_matrix]
  ext x y
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  ring

theorem output_pure_matrix :
    output.matrix = Matrix.vecMulVec outputKet (star outputKet) := by
  rw [output_matrix]
  ext x y
  simp [Matrix.vecMulVec_apply,outputKet]
  ring

/-- Normalized negative eigenvector (1,1,-1,1)/2 for the B transpose. -/
def negativeKet (x : Path) : ℂ := (if x = (1,0) then -1 else 1)/2

theorem negativeKet_normalized : (∑ x, negativeKet x * star (negativeKet x)) = 1 := by
  norm_num [negativeKet,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem output_partialTranspose_negative_eigenvalue :
    Mediation.Classification.partialTranspose output.matrix *ᵥ negativeKet =
      (-1/2 : ℂ) • negativeKet := by
  rw [output_matrix]
  funext ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [Mediation.Classification.partialTranspose,phaseSign,negativeKet,
      Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem output_partialTranspose_negative_quadratic :
    star negativeKet ⬝ᵥ
      (Mediation.Classification.partialTranspose output.matrix *ᵥ negativeKet) =
        (-1/2 : ℂ) := by
  rw [output_partialTranspose_negative_eigenvalue]
  norm_num [negativeKet,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem output_entangled : ¬ Mediation.Classification.SeparableMatrix output.matrix := by
  apply Mediation.Classification.negative_partialTranspose_not_separable _ negativeKet
  rw [output_partialTranspose_negative_quadratic]
  norm_num

/-- The Table-I Newtonian-QM adapter at this fully instantiated model regime.
The inherited non-additive/direct-AB boundary is retained, not re-proved.
No independent classical gravity statespace or AG/BG mediation is asserted. -/
theorem newtonian_table_model_return :
    0 < duration ∧
    evolution = NormedSpace.exp ((-Complex.I * (duration : ℂ)) • pairHamiltonian) ∧
    IsEncoding evolution ∧ evolution * evolutionᴴ = 1 ∧
    (∀ x : Path, inputKet x =
      Mediation.Classification.plusKet x.1 * Mediation.Classification.plusKet x.2) ∧
    (∑ x, inputKet x * star (inputKet x)) = 1 ∧
    Mediation.Classification.SeparableMatrix Mediation.Classification.productInput.matrix ∧
    evolution *ᵥ inputKet = outputKet ∧
    output.matrix = evolution * Mediation.Classification.productInput.matrix * evolutionᴴ ∧
    output.matrix = Matrix.vecMulVec outputKet (star outputKet) ∧
    ¬ Mediation.Classification.SeparableMatrix output.matrix ∧
    (¬ ∃ A B : Qubit → ℝ, ∀ a b, pairEnergy (a,b) = A a + B b) ∧
    (¬ ∃ A B : CMatrix Qubit Qubit,
      pairHamiltonian = A ⊗ₖ (1 : CMatrix Qubit Qubit) +
        (1 : CMatrix Qubit Qubit) ⊗ₖ B) := by
  exact ⟨duration_positive,rfl,evolution_isometry,evolution_coisometry,
    (fun _ => rfl),inputKet_normalized,Mediation.Classification.productInput_separable,
    evolved_inputKet,rfl,output_pure_matrix,output_entangled,
    eliminated_pair_not_local_action,eliminated_pair_not_local_Hamiltonian⟩

end SixBirdsQGGR.Literature.DiBiagioNewtonianReturn
end
