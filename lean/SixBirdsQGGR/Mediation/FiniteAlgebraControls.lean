import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.FiniteAlgebraLocalBasisReturn

/-! P6094 SOURCE ONLY discriminating exact controls.
Swap is lawful algebra-normalizing dynamics outside coefficient-in-D.
Reset is an actual finite-Kraus positive/TP map preserving the entire scalar
observable algebra but not its canonical uniform multiplicity representative.
No CP representation theorem for arbitrary channels is assumed here.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.Mediation.FiniteAlgebraControls
open FiniteAlgebraLocalBasisReturn

abbrev Q := Fin 2

def flip (i : Q) : Q := if i = 0 then 1 else 0

def swap : CMatrix Q Q := Classification.pauliX

theorem swap_unitary : IsEncoding swap := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swap, Classification.pauliX, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.one_apply]

/-- ALL diagonal effects/observables are preserved, with labels exchanged. -/
theorem swap_diagonal (c : Q → ℂ) :
    swap * Matrix.diagonal c * swapᴴ = Matrix.diagonal (fun i => c (flip i)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap, Classification.pauliX, flip, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply]

theorem swap_not_diagonal : ¬ ∃ c : Q → ℂ, swap = Matrix.diagonal c := by
  rintro ⟨c, hc⟩
  have he := congrArg (fun X : CMatrix Q Q => X 0 1) hc
  norm_num [swap, Classification.pauliX, Matrix.diagonal_apply] at he

/-- Actual channel/readout has changed the classical input label, rather than
projecting to diagonal-on-label dynamics. -/
theorem swap_zero_to_one :
    matrixConjugation swap (NativeClassicalWire.atomicMatrix (0 : Q)) =
      NativeClassicalWire.atomicMatrix (1 : Q) := by
  rw [show matrixConjugation swap (NativeClassicalWire.atomicMatrix (0 : Q)) =
    swap * Matrix.diagonal (fun n : Q => if n = 0 then 1 else 0) * swapᴴ from rfl,
    swap_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip, NativeClassicalWire.atomicMatrix]

/-- A two-dimensional multiplicity sector with a scalar observable algebra. -/
def resetK0 : CMatrix Q Q := fun i j => if i = 0 ∧ j = 0 then 1 else 0

def resetK1 : CMatrix Q Q := fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Explicit finite Kraus realization, independently CP by its actual form. -/
def reset : CMatrix Q Q →ₗ[ℂ] CMatrix Q Q :=
  matrixConjugation resetK0 + matrixConjugation resetK1

def resetAdjoint : CMatrix Q Q →ₗ[ℂ] CMatrix Q Q :=
  matrixConjugation resetK0ᴴ + matrixConjugation resetK1ᴴ

def pureZero : CMatrix Q Q := NativeClassicalWire.atomicMatrix (0 : Q)

def uniformMultiplicity : CMatrix Q Q := (1 / 2 : ℂ) • (1 : CMatrix Q Q)

theorem reset_formula (X : CMatrix Q Q) : reset X = Matrix.trace X • pureZero := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reset, matrixConjugation, resetK0, resetK1, pureZero,
      NativeClassicalWire.atomicMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.trace, Matrix.smul_apply,
      smul_eq_mul, add_mul]

theorem reset_positive (X : CMatrix Q Q) (hX : X.PosSemidef) : (reset X).PosSemidef :=
  (hX.mul_mul_conjTranspose_same resetK0).add (hX.mul_mul_conjTranspose_same resetK1)

theorem reset_trace (X : CMatrix Q Q) : Matrix.trace (reset X) = Matrix.trace X := by
  rw [reset_formula, Matrix.trace_smul]
  have hp : Matrix.trace pureZero = 1 := by
    simp [pureZero, NativeClassicalWire.atomicMatrix, Matrix.trace, Fin.sum_univ_two]
  rw [hp]
  simp

theorem trace_conjugation_adjoint (K O X : CMatrix Q Q) :
    Matrix.trace (O * matrixConjugation K X) =
      Matrix.trace (matrixConjugation Kᴴ O * X) := by
  change Matrix.trace (O * (K * X * Kᴴ)) = Matrix.trace ((Kᴴ * O * (Kᴴ)ᴴ) * X)
  rw [Matrix.conjTranspose_conjTranspose]
  calc
    _ = Matrix.trace ((O * K * X) * Kᴴ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Kᴴ * (O * K * X)) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem reset_trace_adjoint (O X : CMatrix Q Q) :
    Matrix.trace (O * reset X) = Matrix.trace (resetAdjoint O * X) := by
  change Matrix.trace (O * (matrixConjugation resetK0 X + matrixConjugation resetK1 X)) =
    Matrix.trace ((matrixConjugation resetK0ᴴ O + matrixConjugation resetK1ᴴ O) * X)
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
    trace_conjugation_adjoint, trace_conjugation_adjoint]

/-- Heisenberg preserves the ENTIRE one-label observable algebra C I. -/
theorem resetAdjoint_scalar (c : ℂ) : resetAdjoint (c • (1 : CMatrix Q Q)) = c • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [resetAdjoint, matrixConjugation, resetK0, resetK1, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]

theorem reset_uniform : reset uniformMultiplicity = pureZero := by
  rw [reset_formula]
  have ht : Matrix.trace uniformMultiplicity = 1 := by
    norm_num [uniformMultiplicity, Matrix.trace, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
  rw [ht, one_smul]

theorem reset_changes_canonical_section : reset uniformMultiplicity ≠ uniformMultiplicity := by
  rw [reset_uniform]
  intro h
  have he := congrArg (fun X : CMatrix Q Q => X 1 1) h
  norm_num [pureZero, uniformMultiplicity, NativeClassicalWire.atomicMatrix,
    Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] at he

/-- Every observable in the declared one-label algebra has the SAME Born
probability after reset, despite the nontrivial physical multiplicity change. -/
theorem reset_all_scalar_readouts (c : ℂ) (X : CMatrix Q Q) :
    Matrix.trace ((c • (1 : CMatrix Q Q)) * reset X) =
      Matrix.trace ((c • (1 : CMatrix Q Q)) * X) := by
  rw [reset_trace_adjoint, resetAdjoint_scalar]

end SixBirdsQGGR.Mediation.FiniteAlgebraControls

end
