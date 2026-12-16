import SixBirdsQGGR.Process.Recombination
import SixBirdsQGGR.Operational.HistoryIdentityOutput

/-! Actual trusted identity-laboratory recombination readout. The laboratory
tester is retained; it is not replaced by a global control-sector trace. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Recombination
open Operational.History Operational.History.Wiring Operational.History.Output FinalOperations

theorem recombined_output (s : Data) (ψ : Qubit → ℂ) :
    processOutput identityChoi identityChoi (update (switch ψ (matrix s))) =
      targetOuter ψ ⊗ₖ (hadamard * matrix s * hadamard.conjTranspose) := by
  rw [update,process_output_update,identity_output,evolve_return]
  simp only [channel,KrausChannel.ofIsometry,krausMap,Fin.sum_univ_one]
  simp only [finalH,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem native_sector_readout (s : Data) (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (c : Qubit) :
    bornFinal identityChoi identityChoi (sectorEffect c) (update (switch ψ (matrix s))) =
      (hadamard * matrix s * hadamard.conjTranspose) c c := by
  rw [process_output_pairing,recombined_output,tensor_sector_trace ψ hψ]

theorem density_sector_readout (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (ρ : Density Qubit) (c : Qubit) :
    bornFinal identityChoi identityChoi (sectorEffect c) (update (switch ψ ρ.matrix)) =
      (hadamard * ρ.matrix * hadamard.conjTranspose) c c := by
  have hm := matrix_from_hermitian ρ.matrix ρ.positive.isHermitian
  simpa only [hm] using native_sector_readout (fromMatrix ρ.matrix) ψ hψ c

theorem hadamard_zero_entry (R : CMatrix Qubit Qubit) :
    (hadamard * R * hadamard.conjTranspose) 0 0 =
      (R 0 0 + R 0 1 + R 1 0 + R 1 1)/2 := by
  have hc : (quarterScale : ℂ)^2 = 1/2 := by
    calc
      _ = ((quarterScale^2 : ℝ) : ℂ) := by simp
      _ = _ := by rw [quarter_scale_squared]; norm_num
  calc
    _ = (quarterScale : ℂ)^2 * (R 0 0 + R 0 1 + R 1 0 + R 1 1) := by
      simp [hadamard,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two]
      ring
    _ = _ := by rw [hc]; ring

theorem coherent_future_one :
    bornFinal identityChoi identityChoi (sectorEffect 0) (update WitnessModel.coherent) = 1 := by
  rw [WitnessModel.coherent,density_sector_readout _ WitnessModel.target_normalized,
    hadamard_zero_entry]
  norm_num [WitnessModel.control_entry]

theorem classical_future_half :
    bornFinal identityChoi identityChoi (sectorEffect 0) (update WitnessModel.classical) = 1/2 := by
  change bornFinal identityChoi identityChoi (sectorEffect 0)
    (update (dephase (switch WitnessModel.target WitnessModel.control.matrix))) = _
  rw [dephase_switch]
  change bornFinal identityChoi identityChoi (sectorEffect 0)
    (update (switch WitnessModel.target (diagonalDensity WitnessModel.control).matrix)) = _
  rw [density_sector_readout _ WitnessModel.target_normalized,hadamard_zero_entry]
  norm_num [diagonalDensity,diagonalControl,Matrix.diagonal_apply,WitnessModel.control_entry]

theorem future_probability_gap :
    (bornFinal identityChoi identityChoi (sectorEffect 0) (update WitnessModel.coherent)).re -
      (bornFinal identityChoi identityChoi (sectorEffect 0) (update WitnessModel.classical)).re = 1/2 := by
  rw [coherent_future_one,classical_future_half]
  norm_num

theorem diagonal_future_half (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (ρ : Density Qubit) :
    bornFinal identityChoi identityChoi (sectorEffect 0)
      (update (switch ψ (diagonalDensity ρ).matrix)) = 1/2 := by
  rw [density_sector_readout ψ hψ,hadamard_zero_entry]
  simp only [diagonalDensity,diagonalControl,Matrix.diagonal_apply,ite_true,
    show (0 : Qubit) ≠ 1 by decide,show (1 : Qubit) ≠ 0 by decide,ite_false,add_zero,zero_add]
  have ht : ρ.matrix 0 0 + ρ.matrix 1 1 = 1 := by
    simpa only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two] using ρ.trace_one
  rw [ht]

theorem sector_block_dephase (W : CMatrix Wire Wire) (c : Qubit) :
    sectorBlock (dephase W) c = sectorBlock W c := by
  ext i j
  by_cases hi : i.2.2.2.2.2=c <;> by_cases hj : j.2.2.2.2.2=c <;>
    simp_all [sectorBlock,dephase]

theorem sector_readout_dephase (M N : Choi) (W : CMatrix Wire Wire) (c : Qubit) :
    bornFinal M N (sectorEffect c) (dephase W) = bornFinal M N (sectorEffect c) W := by
  rw [bornFinal_sector,bornFinal_sector,sector_block_dephase]

theorem future_dephase_split : dephase (update WitnessModel.coherent) ≠
    dephase (update WitnessModel.classical) := by
  intro he
  have h := congrArg (bornFinal identityChoi identityChoi (sectorEffect 0)) he
  rw [sector_readout_dephase,sector_readout_dephase,coherent_future_one,classical_future_half] at h
  norm_num at h

def outsideIndex : Wire := (0,0,0,1,1,1)

theorem nominal_outside_zero (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit) :
    switch ψ ρ outsideIndex outsideIndex = 0 := by
  simp [outsideIndex,switch_entry,amplitude,gamma]

theorem recombined_outside_quarter : update WitnessModel.coherent outsideIndex outsideIndex = 1/4 := by
  change update WitnessModel.coherent (attach (0,0,0,1) (1,1)) (attach (0,0,0,1) (1,1)) = _
  rw [update_entry]
  apply Complex.ext <;>
    norm_num [finalH,hadamard,block,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply,Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      WitnessModel.coherent,switch_entry,amplitude,gamma,WitnessModel.target,
      WitnessModel.control_entry,attach,Complex.mul_re,Complex.mul_im] <;>
      nlinarith [quarter_scale_squared]

/-- No target and no control matrix, even indefinite/unnormalized ones, can
represent this lawful continued process in the restricted nominal family. -/
theorem nominal_family_not_closed :
    ¬ ∃ (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit), update WitnessModel.coherent = switch ψ ρ := by
  rintro ⟨ψ,ρ,he⟩
  have h := congrArg (fun W : CMatrix Wire Wire => W outsideIndex outsideIndex) he
  dsimp only at h
  rw [recombined_outside_quarter,nominal_outside_zero] at h
  norm_num at h

end SixBirdsQGGR.Process.Recombination
