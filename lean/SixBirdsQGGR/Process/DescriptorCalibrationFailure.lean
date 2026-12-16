import SixBirdsQGGR.Process.DescriptorResponse
import SixBirdsQGGR.Process.OperationLocalityControls

noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.CausalCompletion.DescriptorDevice
open LocalOperation

/-- Advertised one-report bit-flip setting, on the same declared qubit port. -/
def flipInstrument : Instrument Unit where
  operation _ := Controls.flipHistory.signature
  complete := by
    simpa only [Fintype.sum_unique] using
      (complete_iff_tp Controls.flipHistory).mp Controls.flip_complete

theorem flip_first_one (p : Source) : first p (flipInstrument.operation ())=1 := by
  simpa only [Fintype.sum_unique] using first_normalized p flipInstrument

theorem actual_flip_call (p : Source) :
    callA (prepare p true) flipInstrument ()=
      some (1,afterA p true (flipInstrument.operation ())) := by
  rw [AB_first_input,flip_first_one]

/-- The advertised A input/output qubit is the target tensor factor of the
runtime quantum wire. The actual untrusted first device retains that wire,
while writing the nominal descriptor to the controller's other coordinates. -/
def targetZero : CMatrix Final Final := Controls.zeroState ⊗ₖ (1:CMatrix Qubit Qubit)

def advertisedFlipOutput : CMatrix Final Final :=
  (AssignedPorts.withMemory (E:=Qubit) Controls.flipHistory).output fallback.matrix

theorem actual_flip_target_readout (p : Source) :
    Matrix.trace (targetZero*(afterA p true (flipInstrument.operation ())).finalState.matrix)=1 := by
  norm_num [targetZero,afterA,fallback,Density.tensor,sectorDensity,
    Controls.zeroState,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.single,
    Matrix.vecMulVec,Matrix.diagonal_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

private theorem targetZero_trace (X : CMatrix Final Final) :
    Matrix.trace (targetZero*X)=X (0,0) (0,0)+X (0,1) (0,1) := by
  norm_num [targetZero,Controls.zeroState,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.single_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem advertised_flip_target_readout : Matrix.trace (targetZero*advertisedFlipOutput)=0 := by
  rw [targetZero_trace]
  unfold advertisedFlipOutput
  rw [AssignedPorts.memory_output_entry,AssignedPorts.memory_output_entry]
  have h0 : AssignedPorts.block fallback.matrix (0:Qubit) 0=Controls.zeroState := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [AssignedPorts.block,fallback,Density.tensor,sectorDensity,
        Matrix.kroneckerMap_apply,Controls.zeroState,Matrix.single_apply,Matrix.diagonal_apply]
  have h1 : AssignedPorts.block fallback.matrix (1:Qubit) 1=0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [AssignedPorts.block,fallback,Density.tensor,sectorDensity,
        Matrix.kroneckerMap_apply,Matrix.diagonal_apply]
  rw [h0,h1,Controls.flip_zero]
  simp [History.output,krausMap]

/-- Explicit failed calibration at an actual reachable one-input invocation.
This is stronger than claiming that a differently typed carrier lacks a
quantum interpretation. The physical target readout is 1 versus advertised0. -/
theorem actual_flip_not_calibrated (p : Source) :
    (afterA p true (flipInstrument.operation ())).finalState.matrix≠advertisedFlipOutput := by
  intro he
  have h := congrArg (fun X => Matrix.trace (targetZero*X)) he
  change Matrix.trace (targetZero*(afterA p true (flipInstrument.operation ())).finalState.matrix)=
    Matrix.trace (targetZero*advertisedFlipOutput) at h
  rw [actual_flip_target_readout,advertised_flip_target_readout] at h
  norm_num at h

end SixBirdsQGGR.Process.CausalCompletion.DescriptorDevice
