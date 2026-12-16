import SixBirdsQGGR.Operational.L0.ExportedPositive
import SixBirdsQGGR.Operational.L0.ExportedPrograms
import SixBirdsQGGR.Operational.L0.IndexPermutation

/-! Full exported-output trace and complete totals. Terminal memory is only
traced in this proof of mass conservation; its output is retained by the actual
native experiment. No selected report is normalized or removed. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.ExportedMemory
open Process Wiring
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {α β α' β' γ H K : Type*}
  [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [Fintype γ]
  [Fintype H] [Fintype K]

def eraseChoi
    (M : CMatrix ((α × Qubit) × (α' × Qubit)) ((α × Qubit) × (α' × Qubit))) : AncChoi α :=
  fun p q => ∑ m, M (p.1,(m,p.2)) (q.1,(m,q.2))

theorem erase_source_tp [DecidableEq α]
    (A : H → CMatrix (α' × Qubit) (α × Qubit))
    (hA : ∑ h, (A h).conjTranspose * A h = 1) : AncTP (eraseChoi (sourceChoi A)) := by
  classical
  intro x y
  change (∑ t : Qubit, ∑ m : α', sourceChoi A (x,(m,t)) (y,(m,t))) = _
  rw [Finset.sum_comm]
  have h := sourceChoi_tp A hA x y
  simp only [Fintype.sum_prod_type] at h
  split_ifs with he <;> simpa only [he,if_true,if_false] using h

theorem trace_processOutput (W : CMatrix Wire Wire)
    (M : CMatrix ((α × Qubit) × (α' × Qubit)) ((α × Qubit) × (α' × Qubit)))
    (N : CMatrix ((β × Qubit) × (β' × Qubit)) ((β × Qubit) × (β' × Qubit)))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    Matrix.trace (processOutput W M N σ) =
      ancBornLab (eraseChoi M) (eraseChoi N) (partialTraceRight σ) (discardFinal W) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply,processOutput]
  rw [trace_reorder]
  simp only [ancBornLab,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    ancTest,Matrix.kroneckerMap_apply,eraseChoi,partialTraceRight,discardFinal]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [Fintype.sum_prod_type,← Finset.sum_mul,← Finset.mul_sum]
  ring

end SixBirdsQGGR.Operational.History.ExportedMemory
