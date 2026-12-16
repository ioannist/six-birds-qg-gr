import SixBirdsQGGR.Operational.HistoryOutputContinuation

/-! Identity-laboratory output for every target and every native coefficient.
This is a full joint-output identity, with source-Choi conventions retained. -/
noncomputable section
open scoped BigOperators Kronecker
namespace SixBirdsQGGR.Operational.History.Output
open Process Wiring

def targetOuter (ψ : Qubit → ℂ) : CMatrix Qubit Qubit :=
  fun t u => ψ t * star (ψ u)

theorem identity_choi : identityChoi = singleChoi (1 : CMatrix Qubit Qubit) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp [identityChoi,singleChoi,sourceChoi_entry,Matrix.vecMulVec,Matrix.one_apply,eq_comm]

theorem identity_path (ψ : Qubit → ℂ) (c t : Qubit) : pathAmplitude ψ 1 1 c t = ψ t := by
  fin_cases c <;> simp [path_zero,path_one]

theorem single_identity (s : Data) (ψ : Qubit → ℂ) :
    single s ψ 1 1 = targetOuter ψ ⊗ₖ matrix s := by
  ext ⟨t,c⟩ ⟨u,d⟩
  simp only [single,identity_path,targetOuter,Matrix.kroneckerMap_apply,Matrix.vecMulVec]
  have hw : weight s c d = matrix s c d := rfl
  rw [hw]
  ring

theorem identity_output (s : Data) (ψ : Qubit → ℂ) :
    processOutput identityChoi identityChoi (switch ψ (matrix s)) = targetOuter ψ ⊗ₖ matrix s := by
  rw [identity_choi,process_output_single,single_identity]

theorem target_outer_trace (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) :
    Matrix.trace (targetOuter ψ) = 1 := by
  simpa only [Process.Normalized,targetOuter,Matrix.trace,Matrix.diag_apply,mul_comm]
    using hψ

theorem sector_effect_tensor (c : Qubit) :
    sectorEffect c = (1 : CMatrix Qubit Qubit) ⊗ₖ (sectorDensity c).matrix := by
  ext ⟨t,a⟩ ⟨u,b⟩
  simp [sectorEffect,sectorDensity_entry,Matrix.kroneckerMap_apply,Matrix.diagonal_apply,
    Matrix.one_apply,ite_and]
  <;> split_ifs <;> simp_all

theorem tensor_sector_trace (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (R : CMatrix Qubit Qubit) (c : Qubit) :
    Matrix.trace (sectorEffect c * (targetOuter ψ ⊗ₖ R)) = R c c := by
  rw [sector_effect_tensor,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Matrix.trace_kronecker,target_outer_trace ψ hψ,one_mul]
  simp [sectorDensity_entry,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,ite_and,
    ite_mul,mul_ite]

end SixBirdsQGGR.Operational.History.Output
