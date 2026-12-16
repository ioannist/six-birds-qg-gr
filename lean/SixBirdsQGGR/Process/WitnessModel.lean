import SixBirdsQGGR.Process.SectorReadouts
import SixBirdsQGGR.Foundation.States
import SixBirdsQGGR.Join.Siblings

/-! Exact full-process witness values for the reference rational control
density. A universal causal bound requires separate actual dual certificates. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.WitnessModel

def target : Qubit → ℂ := fun a => if a = 0 then 1 else 0

theorem target_normalized : Normalized target := by simp [Normalized, target]

def control : Density Qubit where
  matrix := (1/2 : ℝ) • Matrix.vecMulVec (fun _ : Qubit => (1 : ℂ)) (star (fun _ => (1 : ℂ)))
  positive := (Matrix.posSemidef_vecMulVec_self_star (fun _ : Qubit => (1 : ℂ))).smul (by norm_num)
  trace_one := by norm_num [Matrix.trace, Fin.sum_univ_two, Matrix.vecMulVec, Complex.real_smul]

theorem control_entry (a b : Qubit) : control.matrix a b = 1/2 := by
  norm_num [control, Matrix.vecMulVec, Complex.real_smul]

def coherent : CMatrix Wire Wire := switch target control.matrix
def classical : CMatrix Wire Wire := dephase coherent
def projector : CMatrix Wire Wire := (1/4 : ℂ) • coherent
def witness : CMatrix Wire Wire := (63/64 : ℂ) • 1 - projector
def readout (X : CMatrix Wire Wire) : ℂ := Matrix.trace (witness * X)

theorem switch_trace_pairing (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ σ : CMatrix Qubit Qubit) :
    Matrix.trace (switch ψ ρ * switch ψ σ) = (16 : ℂ) * Matrix.trace (ρ * σ) := by
  calc
    Matrix.trace (switch ψ ρ * switch ψ σ) =
        Matrix.trace ((switch ψ ρ * gamma ψ * σ) * (gamma ψ).conjTranspose) := by
      simp only [switch, Matrix.mul_assoc]
    _ = Matrix.trace (((gamma ψ).conjTranspose * switch ψ ρ * gamma ψ) * σ) := by
      rw [Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    _ = (16 : ℂ) * Matrix.trace (ρ * σ) := by
      rw [switch_compression ψ hψ, Matrix.smul_mul, Matrix.trace_smul]
      rfl

theorem coherent_trace : Matrix.trace coherent = 4 := switch_trace target target_normalized control

theorem classical_trace : Matrix.trace classical = 4 :=
  dephase_switch_trace target target_normalized control

theorem coherent_square_trace : Matrix.trace (coherent * coherent) = 16 := by
  rw [coherent, switch_trace_pairing target target_normalized]
  norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, control_entry]

theorem coherent_classical_trace : Matrix.trace (coherent * classical) = 8 := by
  rw [classical, coherent, dephase_switch, switch_trace_pairing target target_normalized]
  norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, diagonalControl, control_entry]

theorem coherent_value : readout coherent = -(1/16 : ℂ) := by
  unfold readout witness projector
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, coherent_trace, Matrix.smul_mul, Matrix.trace_smul, coherent_square_trace]
  norm_num

theorem classical_value : readout classical = 31/16 := by
  unfold readout witness projector
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, classical_trace, Matrix.smul_mul, Matrix.trace_smul, coherent_classical_trace]
  norm_num

theorem readout_gap : readout classical - readout coherent = 2 := by
  rw [classical_value, coherent_value]
  norm_num

theorem coherent_negative : ¬ 0 ≤ readout coherent := by
  intro h
  rw [coherent_value] at h
  have hr := (Complex.nonneg_iff.mp h).1
  norm_num at hr

theorem equal_dephasing : dephase coherent = dephase classical := by
  exact (dephase_idempotent coherent).symm

theorem named_refinement_split : Packages.SplitPair dephase readout := by
  refine ⟨coherent, classical, equal_dephasing, ?_⟩
  rw [coherent_value, classical_value]
  norm_num

end SixBirdsQGGR.Process.WitnessModel
