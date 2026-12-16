import SixBirdsQGGR.Operational.L0.NominalAssembly

/-! The actual native conditional behavior retains exported memories. The old
complete quantum parent determines every added conditional CP output, including
its declared absent-sector zero. Sector masses are independent of all programs. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.ExportedLanding
open Process Experiments Experiments.Physical Experiments.Physical.Nominal
open ExportedFuture ExportedMemory
variable {α β α' β' γ : Type*}
  [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [Fintype γ]

theorem process_output_smul (a : ℂ) (W : CMatrix Wire Wire)
    (M : CMatrix ((α × Qubit) × (α' × Qubit)) ((α × Qubit) × (α' × Qubit)))
    (N : CMatrix ((β × Qubit) × (β' × Qubit)) ((β × Qubit) × (β' × Qubit)))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) :
    processOutput (a • W) M N σ = a • processOutput W M N σ := by
  ext p q
  simp only [processOutput,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {A B : LocalMemory.Alphabet} {i : Fin A.states} {j : Fin B.states}

def conditionalOutput (n : Carrier) (c : Qubit)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :=
  (geometry n c : ℂ)⁻¹ • physicalOutput (advance n.val flagTree (flagLeaf c)) T U l m σ

theorem conditional_output_return (n : Carrier) (c : Qubit)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    conditionalOutput n c T U l m σ = processOutput (quantumMatrix n c)
      (LocalMemory.Exported.choi T l) (LocalMemory.Exported.choi U m) σ := by
  rw [conditionalOutput,physical_output_return,advance_return,flag_branch]
  by_cases hz : geometry n c = 0
  · have hw : sectorWeight (Physical.matrix n.val) c = 0 := by rw [← geometry_return,hz];rfl
    rw [quantumMatrix,conditionalComb_zero_weight _ _ hw,hz]
    ext p q
    simp [processOutput]
  · have hw : sectorWeight (Physical.matrix n.val) c ≠ 0 := by
      rw [← geometry_return]
      exact_mod_cast hz
    rw [quantumMatrix,conditionalComb,if_neg hw,process_output_smul,← geometry_return]

theorem quantum_parent_determines_all_exports (n m : Carrier) (h : quantum n = quantum m)
    (c : Qubit) (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (k : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    conditionalOutput n c T U l k σ = conditionalOutput m c T U l k σ := by
  rw [conditional_output_return,conditional_output_return,congrFun ((quantum_eq_iff n m).mp h) c]

theorem absent_conditional_output (n : Carrier) (c : Qubit) (hz : geometry n c = 0)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    conditionalOutput n c T U l m σ = 0 := by simp [conditionalOutput,hz]

theorem complete_program_sector_mass (n : Carrier) (c : Qubit)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (σ : Density ((A.memory i × B.memory j) × γ)) :
    (∑ l, ∑ m, Matrix.trace (physicalOutput (advance n.val flagTree (flagLeaf c)) T U l m σ.matrix)) =
      (geometry n c : ℂ) := by
  have hb : (∑ l, ∑ m, Matrix.trace (processOutput (Process.branch (source n).target c)
      (LocalMemory.Exported.choi T l) (LocalMemory.Exported.choi U m) σ.matrix)) = 1 := by
    obtain ⟨s,hs,hn,he⟩ := density_has_native_data (sectorDensity c)
    have h := LocalMemory.Exported.all_programs_normalized s hs hn (source n).target
      (source n).normalized T U σ
    simp_rw [LocalMemory.Exported.native_output_return,he] at h
    exact h
  simp_rw [physical_output_return,advance_return,flag_branch,← source_matrix,Preparation.seed,
    sectorBlock_switch,process_output_smul,Matrix.trace_smul]
  simp only [smul_eq_mul]
  simp_rw [← Finset.mul_sum]
  rw [hb,mul_one]
  exact (geometry_source n c).symm

theorem live_conditional_total (n : Carrier) (c : Qubit) (hz : geometry n c ≠ 0)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (σ : Density ((A.memory i × B.memory j) × γ)) :
    (∑ l, ∑ m, Matrix.trace (conditionalOutput n c T U l m σ.matrix)) = 1 := by
  have hc : (geometry n c : ℂ) ≠ 0 := by exact_mod_cast hz
  simp only [conditionalOutput,Matrix.trace_smul,smul_eq_mul]
  simp_rw [← Finset.mul_sum]
  rw [complete_program_sector_mass,inv_mul_cancel₀ hc]

end SixBirdsQGGR.Operational.History.ExportedLanding
