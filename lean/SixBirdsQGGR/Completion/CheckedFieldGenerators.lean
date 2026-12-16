import SixBirdsQGGR.Mediation.NativeFullPreparationRecord
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
The original D2 alphabet has three reflections (controlled X, the reverse
CNOT and controlled Z) and two signed square-root gates on the X projector.
A real signed angle in the Hamiltonian lets the duration be one throughout.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Completion.CheckedField
open Mediation Mediation.FixedMediatorWords Mediation.NativeFullPreparationRecord

/- The original projection calculation is private. Reuse its series proof from
Verdict/Positive/Generators lines 12–45, source SHA-256
d47ae085dba54dd5fcc80c80a3f4672d2ef6943e07926fbc3e150d8c8e26ba7c. -/
private theorem projection_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : CMatrix ι ι) (hP : P * P = P) (n : ℕ) : P ^ (n+1) = P := by
  induction n with
  | zero => exact pow_one P
  | succ n ih => rw [pow_succ, ih, hP]

open scoped Matrix.Norms.Operator in
private theorem exp_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : CMatrix ι ι) (hP : P * P = P) (z : ℂ) :
    NormedSpace.exp (z • P) = 1 + (NormedSpace.exp z - 1) • P := by
  let f : ℕ → ℂ := fun n => (Nat.factorial n : ℂ)⁻¹ • z ^ n
  let g : ℕ → CMatrix ι ι := fun n => (Nat.factorial n : ℂ)⁻¹ • (z • P) ^ n
  have scalarSummable : Summable f := NormedSpace.expSeries_summable' z
  have matrixSummable : Summable g := NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • P)
  have hg (n : ℕ) : g (n+1) = f (n+1) • P := by
    unfold f g
    rw [smul_pow, projection_power P hP, smul_smul]
    rfl
  have splitG := matrixSummable.sum_add_tsum_nat_add 1
  have splitF := scalarSummable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at splitG splitF
  have fg : g 0 = 1 := by simp [g]
  have ff : f 0 = 1 := by simp [f]
  rw [fg] at splitG
  rw [ff] at splitF
  have st : Summable (fun n => f (n+1)) := (summable_nat_add_iff 1).2 scalarSummable
  have splitTail : (∑' n, f (n+1)) = (∑' n, f n) - 1 :=
    eq_sub_of_add_eq (by simpa only [add_comm] using splitF)
  simp only [NormedSpace.exp_eq_tsum ℂ]
  change (∑' n, g n) = 1 + ((∑' n, f n)-1) • P
  rw [← splitG]
  simp_rw [hg]
  rw [st.tsum_smul_const P, splitTail]


abbrev LocalMatrix := CMatrix (Qubit × Qubit) (Qubit × Qubit)

def axis : Instruction → Instruction
  | .mb => .mb
  | .az => .az
  | _ => .am

def angle : Instruction → ℝ
  | .av | .bv => -(Real.pi / 2)
  | .bvd => Real.pi / 2
  | .am | .bm | .mb | .az => Real.pi

def projector (i : Instruction) : LocalMatrix :=
  (1/2 : ℂ) • (1 - localOperation (axis i))

def hamiltonian (i : Instruction) : LocalMatrix :=
  (angle i : ℂ) • projector i

private theorem x_adj : (localOperation .am)ᴴ = localOperation .am := by
  change (ControlledSchur.controlled RetainedQubitFamilies.xSwitch)ᴴ = _
  rw [ControlledSchur.controlled_adjoint]
  apply congrArg ControlledSchur.controlled
  funext b
  unfold RetainedQubitFamilies.xSwitch
  split
  · exact Matrix.conjTranspose_one
  · ext i j
    simp [Matrix.conjTranspose_apply, Classification.pauliX, eq_comm]

private theorem z_adj : (localOperation .az)ᴴ = localOperation .az := by
  change (ControlledSchur.controlled RetainedQubitFamilies.zSwitch)ᴴ = _
  rw [ControlledSchur.controlled_adjoint]
  apply congrArg ControlledSchur.controlled
  funext b
  unfold RetainedQubitFamilies.zSwitch
  split
  · exact Matrix.conjTranspose_one
  · ext i j
    by_cases h : i = j
    · subst j
      fin_cases i <;> simp [Matrix.conjTranspose_apply, Classification.pauliZ]
    · simp [Matrix.conjTranspose_apply, Classification.pauliZ, h, Ne.symm h]

private theorem axis_adj (i : Instruction) :
    (localOperation (axis i))ᴴ = localOperation (axis i) := by
  have hr : (localOperation .mb)ᴴ = localOperation .mb := by
    change (perm reverseCnot)ᴴ = perm reverseCnot
    rw [perm_adjoint]
    rfl
  cases i
  · exact x_adj
  · exact x_adj
  · exact hr
  · exact x_adj
  · exact x_adj
  · exact x_adj
  · exact z_adj

theorem projector_adj (i : Instruction) : (projector i)ᴴ = projector i := by
  rw [projector, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, axis_adj]
  simp

theorem projector_mul (i : Instruction) : projector i * projector i = projector i := by
  have h : localOperation (axis i) * localOperation (axis i) = 1 := by
    have hu : (localOperation (axis i))ᴴ * localOperation (axis i) = 1 :=
      localOperation_valid _
    rwa [axis_adj] at hu
  rw [projector, smul_mul_smul_comm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, h]
  module

theorem hamiltonian_adj (i : Instruction) : (hamiltonian i).IsHermitian := by
  rw [Matrix.IsHermitian, hamiltonian, Matrix.conjTranspose_smul, projector_adj]
  simp

private theorem v_rotation :
    localOperation .av = 1 + (Complex.I - 1) • projector .am := by
  ext ⟨b,i⟩ ⟨c,j⟩
  fin_cases b <;> fin_cases c <;> fin_cases i <;> fin_cases j <;>
    norm_num [localOperation, ControlledSchur.controlled, vSwitch, sqrtX, projector,
      axis, RetainedQubitFamilies.xSwitch, Classification.pauliX,
      Matrix.one_apply, Matrix.smul_apply] <;> ring

private theorem vd_rotation :
    localOperation .bvd = 1 + (-Complex.I - 1) • projector .am := by
  have hv : localOperation .bvd = (localOperation .av)ᴴ := by
    change ControlledSchur.controlled vdSwitch = (ControlledSchur.controlled vSwitch)ᴴ
    rw [ControlledSchur.controlled_adjoint]
    apply congrArg ControlledSchur.controlled
    funext b
    fin_cases b <;> simp [vdSwitch, vSwitch]
  rw [hv, v_rotation, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, projector_adj]
  simp

private theorem pi_phase :
    NormedSpace.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [← Complex.exp_eq_exp_ℂ, show -Complex.I * (Real.pi : ℂ) =
    -((Real.pi : ℂ) * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private theorem forward_phase :
    NormedSpace.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = Complex.I := by
  rw [← Complex.exp_eq_exp_ℂ, show -Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) =
    (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

private theorem inverse_phase :
    NormedSpace.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
  rw [← Complex.exp_eq_exp_ℂ, show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
    -((Real.pi : ℂ) / 2 * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  simp

private theorem rotation (i : Instruction) :
    1 + (NormedSpace.exp (-Complex.I * (angle i : ℂ)) - 1) • projector i =
    localOperation i := by
  have hr (j : Instruction) :
      1 + ((-1 : ℂ) - 1) • projector j = localOperation (axis j) := by
    unfold projector
    module
  cases i
  · rw [angle, pi_phase]
    exact hr .am
  · rw [angle, pi_phase]
    exact hr .bm
  · rw [angle, pi_phase]
    exact hr .mb
  · rw [angle, forward_phase]
    exact v_rotation.symm
  · rw [angle, forward_phase]
    exact v_rotation.symm
  · rw [angle, inverse_phase]
    exact vd_rotation.symm
  · rw [angle, pi_phase]
    exact hr .az

/-- All seven primitive instructions have exactly the declared generator at
unit force coupling and duration. No direct matter gate is added. -/
theorem hamiltonian_exp (i : Instruction) :
    NormedSpace.exp ((-Complex.I) • hamiltonian i) = localOperation i := by
  rw [hamiltonian, smul_smul, exp_projection _ (projector_mul i)]
  exact rotation i

end SixBirdsQGGR.Completion.CheckedField
